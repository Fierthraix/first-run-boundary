"""Finite consistency checks. No inference about arbitrary recurrences."""
from collections import defaultdict
from fractions import Fraction as Q

def labels(d, m):
    # Single-letter recurrence with the true run constraint d,2d.
    state = {(0,0,-1,0):1}
    out = []
    for _ in range(m+1):
        out.append(sum(v for (i,j,a,k),v in state.items()
                       if i==j==0 and (a<0 or k in (d,2*d))))
        nxt=defaultdict(int)
        for (i,j,a,k),v in state.items():
            for r,(x,y) in enumerate(((1,0),(-1,1),(0,-1))):
                if i+x<0 or j+y<0:continue
                if a==r and k<2*d:nxt[i+x,j+y,r,k+1]+=v
                if a!=r and (a<0 or k in (d,2*d)):nxt[i+x,j+y,r,1]+=v
        state=nxt
    return out

def blocks(m):
    # Independent enumeration ordered by number of completed runs.
    out=[0]*(m+1)
    state={(0,0,0,-1):1}
    while state:
        nxt=defaultdict(int)
        for (n,i,j,a),v in state.items():
            if i==j==0:out[n]+=v
            for r,(x,y) in enumerate(((1,0),(-1,1),(0,-1))):
                if r==a:continue
                for k in (1,2):
                    if min(i+k*x,j+k*y)>=0 and n+k<=m:
                        nxt[n+k,i+k*x,j+k*y,r]+=v
        state=nxt
    return out

def check_endpoint(a):
    # Represent A+B*sqrt(3) as two rational numbers. The comparison
    # against zero squares opposite signs only.
    from functools import lru_cache
    def pos(v):
        b,c=v
        if c>=0:return b>=0 or b*b<=3*c*c
        return b>=0 and b*b>=3*c*c
    def add(v,w):return (v[0]+w[0],v[1]+w[1])
    def diff(v,w):return (v[0]-w[0],v[1]-w[1])
    def step(v):
        b,c=v
        return ((3*c-b)/2,(b-c)/2)
    zero=(Q(0),Q(0))
    one=(Q(1),Q(0))
    two=(Q(2),Q(0))
    @lru_cache(None)
    def bound(n,i,j,r,l):
        if n==0:return zero
        v=one if i==j==0 else zero
        for s,(x,y) in enumerate(((1,0),(-1,1),(0,-1))):
            if i+x<0 or j+y<0 or (s==r and l==2):continue
            v=add(v,step(bound(n-1,i+x,j+y,s,1 if r!=s else 2)))
        if l==2 or (r==-1 and i==j==0):assert pos(diff(two,v))
        if l==1:assert pos(diff(add(two,step(two)),v))
        return v
    take=zero
    power=one
    for n,count in enumerate(a,1):
        take=add(take,tuple(count*v for v in power))
        assert take==bound(n,0,0,-1,0)
        assert pos(diff(two,take))
        power=step(power)
    for i in range(5):
        for j in range(5):
            for r in range(3):
                for l in (1,2):bound(20,i,j,r,l)
    print('Exact endpoint comparisons through 54 labels in Q(sqrt(3)).')
    bound.cache_clear()


def check():
    a=labels(1,54)
    assert a==blocks(54)
    check_endpoint(a)
    assert not any(k for n,k in enumerate(a) if n%3)
    print('Widths 0 to 12, d=1:',a[:37:3])
    A=[1,3]
    for _ in range(len(a)-2):A.append(2*(A[-1]+A[-2]))
    assert all(k<=3*y for k,y in zip(a,A))
    for d in range(1,7):
        b=labels(d,54)
        assert b==[0 if i%d else a[i//d] for i in range(55)]
        t=Q(2,3)**(3*d)
        x=Q(2,3)**9
        q=2*(t+t*t)
        assert x**d==t**3 and 0<q<1
        for n in range(18//d):
            cutoff=3*(n+1)
            low=sum(a[i]*t**i for i in range(cutoff))
            assert low==sum(b[3*j]*x**j for j in range(d*(n+1)))
            error=3*(t+t*t)*q**n/(1-q)
            assert 0<=sum(a[i]*t**i for i in range(cutoff,len(a)))<=error
    # Finite tail checks on both sides of q=1/2 and close to q=1.
    for t in [Q(0),Q(1,10),Q(1,4),Q(1,3),Q(366,1000),Q(3660254,10**7)]:
        q=2*(t+t*t)
        assert 0<=q<1
        for n in range(26):
            tail=sum(a[m]*t**m for m in range(2*n+2,55))
            assert 0<=tail<=3*(t+t*t)*q**n/(1-q)
    print('Exact checks passed for d=1..6 through 54 labels, 156 extra finite-tail tests.')
    print('These finite tests only compare enumerations and partial sums.')
if __name__=='__main__':check()
