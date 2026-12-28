"""Independently read the Lean table literals and verify the finite equations.

No imports from the generators. Arithmetic uses Python Fractions and
polynomial reduction of (h,k) monomials by h²=3 and k²=24+6h.
This audit does not substitute for the Lean checker.
"""
from fractions import Fraction
from pathlib import Path
from itertools import product
import re

src = Path(__file__).resolve().parent
V = {}
for file in ('CornerJet',):
    s = (src/(file+'.lean')).read_text()
    for field,typ,block in re.findall(r'^def (\w+) : (Q|JQ|BQ) := (⟨.*?⟩)(?=\n\S|\n\n|\Z)',s,re.S|re.M):
        data = list(map(int,re.findall(r'-?\d+',block)))
        if len(data) != 5*{'Q':1,'JQ':3,'BQ':9}[typ]:
            continue
        def decode(i):
            n=data[5*i:5*i+5]
            assert n[-1]>0
            return tuple(Fraction(x,n[-1]) for x in n[:4])
        e=[decode(i) for i in range(len(data)//5)]
        V[field]=e[0] if typ=='Q' else tuple(e) if typ=='JQ' else tuple(tuple(e[j:j+3]) for j in (0,3,6))
def c(n): return (Fraction(n),Fraction(),Fraction(),Fraction())
def plus(*xs): return tuple(map(sum,zip(*xs)))
def neg(x): return tuple(-a for a in x)
def times(x,y):
    a=[Fraction() for _ in range(4)]
    for i,j in product(range(4),repeat=2):
        f=x[i]*y[j]
        if not f: continue
        h=i%2+j%2
        k=i//2+j//2
        terms=[(h,k,f)] if k<2 else [(h,0,24*f),(h+1,0,6*f)]
        for p,q,w in terms: a[(p%2)+2*q]+=w*(3**(p//2))
    return tuple(a)
def conv(add,mul):
    def op(x,y):
        return tuple(add(*(mul(x[j],y[i-j]) for j in range(i+1))) for i in range(3))
    return op
def const(x): return (x,c(0),c(0))
def ja(*xs): return tuple(plus(*ys) for ys in zip(*xs))
jm=conv(plus,times)
def js(x,j): return tuple(times(x,n) for n in j)
def jn(x): return js(c(-1),x)
def sub(x,y): return ja(x,jn(y))
def ba(*xs): return tuple(ja(*ys) for ys in zip(*xs))
bm=conv(ja,jm)
def prod(x,y): return tuple(js(q,y) for q in x)
def table(x,y,u,v,m):
    z=prod(x,y)
    num=ba(prod(u[0],v[0]),bm(z,prod(u[1],v[1])),bm(bm(z,z),prod(u[2],v[2])))
    d=bm(z,bm(z,z))
    assert d[0][0] != c(1)
    assert m==ba(num,bm(d,m))
def dot(a,b,p,q): return bm(prod(a,b),bm(p,q))[2][2]
def weights(n,a): return tuple(V[f'm{n}_{a}{i}'] for i in range(3))
def m(n,a): return V[f'm{n}_{a}']
def t(n,a): return V[f't{n}_{a}']
one=const(c(1))
unit=(one,)*3
g=[]
b=[]
for i in range(3):
    x=m(i,'x')
    u=weights(i,'u')
    for j,w in enumerate(weights(i,'tail')):
        assert w==ja(u[j],jm(x,u[(j+1)%3]),jm(jm(x,x),u[(j+2)%3]),jm(jm(jm(x,x),x),w))
    o=V[f'O{i}']
    d=V[f'D{i}']
    table(V['iw'],x,(V['G'],)*3,u,o)
    table(V['w'],m(i,'y'),(V['F'],)*3,weights(i,'v'),d)
    z=bm(prod(V['H'],one),d)
    current=ja(sub(jm(z[1],o[2]),jm(z[2],o[1])),sub(jm(d[2],o[0]),jm(d[1],o[1])))
    r=js(V['twoC'],jm(m(i,'amp'),current))[2]
    assert r==V[f'part{i}']
    g.append(r)
for i,j in product(range(3),repeat=2):
    p,q,l,r=(V[f'{s}{i}{j}'] for s in ('p','q','L','R'))
    table(m(i,'x'),m(j,'x'),weights(i,'tail'),weights(j,'tail'),p)
    table(m(i,'y'),m(j,'y'),weights(i,'v'),weights(j,'v'),q)
    table(t(i,'x'),m(j,'x'),unit,weights(j,'u'),l)
    table(t(i,'y'),m(j,'y'),unit,weights(j,'v'),r)
    B=dot(m(i,'amp'),m(j,'amp'),p,q)
    G=dot(t(i,'amp'),m(j,'amp'),l,r)
    assert B==V[f'v{i}{j}'] and G==V[f'g{i}{j}']
    b.append(B);g.append(G)
assert plus(*b)==V['target']
assert plus(*g)==V['gTarget']

# Independently check the coefficient witnesses and all cyclic inputs.
A,L,W,I,D,G,R,C,T=(V[s] for s in ('bq','lq','w','iw','dq','G','vq','Cq','tq'))
h=(0,1,0,0)
k=(0,0,1,0)
assert times(T,c(2))==plus(h,c(-1))
assert times(A[0],c(2))==plus(c(-1),times(c(-3),h),neg(k))
assert L==(plus(c(-1),times(c(-3),h)),plus(c(-7),times(c(6),h)),plus(c(33),times(c(-21),h)))
assert W==(c(1),c(1),c(0)) and jm(W,I)==one
assert jm(A,sub(L,A))==I
assert G==ja(I,const(T),js(times(T,T),W)) and jm(G,D)==one
assert jm(A,R)==ja(one,js(T,A),js(times(T,T),jm(A,A)))
u=plus(c(1),neg(A[0]))
assert times(C,times(u,times(u,u)))==c(1)
a,b0,d=A
S=(times(c(2),a),neg(b0),neg(d))
P=(times(a,a),neg(times(a,b0)),plus(times(b0,b0),neg(times(a,d))))
N=(times(c(2),a),neg(plus(a,b0)),neg(plus(b0,d)))
cap=ja(sub(jm(W,W),jm(W,S)),P)
mid=ja(sub(I,N),P)
assert V['F']==jm(D,cap) and V['H']==sub(sub(const(c(2)),W),A)
assert V['twoC']==times(c(2),C)
assert V['uq']==js(times(C,times(D[0],times(D[0],D[0]))),jm(jm(mid,jm(G,G)),R))
assert V['rq']==js(C,jm(V['F'],R))
def boundary(x,w):
    y=jm(x,x)
    z=ja(one,x,y)
    assert tuple(jm(z,j) for j in w)==(ja(x,y),jn(y),jn(x))
assert m(0,'amp')==js(c(-2),V['uq']) and m(1,'amp')==js(c(-2),V['rq'])
assert m(0,'x')==sub(L,A) and m(0,'y')==const(T)
assert weights(0,'u')==unit and weights(1,'v')==unit
boundary(js(T,W),weights(0,'v'))
assert m(1,'y')==jm(W,m(0,'x')) and m(1,'x')==js(T,m(1,'y'))
boundary(js(T,m(0,'x')),weights(1,'u'))
assert m(2,'amp')==(c(0),c(0),c(Fraction(1,40))) and m(2,'x')==const(c(0))
assert m(2,'y')==const(T) and weights(2,'u')==unit
assert weights(2,'v')==tuple(const(c(i)) for i in (-1,1,0))
assert t(0,'amp')==m(0,'amp') and t(0,'x')==I and t(0,'y')==m(0,'x')
assert t(1,'amp')==m(1,'amp') and t(1,'x')==m(1,'y') and t(1,'y')==W
assert t(2,'amp')==jn(m(2,'amp')) and t(2,'x')==t(2,'y')==const(c(0))
print('Exact independent readback passed:',len(V),'Lean constants')
print('9 tail weights, 42 tables, 18 ordinary and 3 mixed contractions, both totals, input jets and residues.')
