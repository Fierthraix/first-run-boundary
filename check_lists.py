"""Exact checks of support and growth. Requires the sibling check_support.py."""
from functools import reduce
from collections import defaultdict
from itertools import product
from math import gcd
import signal
from check_support import K, LIMIT, SIDE, supports, general, index


def lcm(a, b):
    return a*b//gcd(a,b)


def period(rows):
    return reduce(lcm, (reduce(gcd,row) for row in rows))


def support_grid():
    widths = [0] + [mask for _,mask in supports()]
    assert len(widths) == LIMIT+1
    packed = [n.to_bytes((SIDE**3)//8, 'little') for n in widths]
    subsets = [tuple(x+1 for x in range(K) if (i >> x) & 1) for i in range(SIDE)]
    feasible = certified = misses = extended = 0
    largest_extra = 0
    maxgap = (0,(),0)
    for ids in product(range(SIDE),repeat=3):
        rows = tuple(subsets[i] for i in ids)
        byte,bit = divmod(index(*ids),8)
        found = [True]+[bool((p[byte]>>bit)&1) for p in packed[1:]]
        if not all(rows) or not general(*rows):
            assert not any(found[1:]), rows
            continue
        feasible += 1
        d = period(rows)
        assert all(not present or n%d==0 for n,present in enumerate(found)), rows
        available = found[::d]
        if not any(available[1:]):
            misses += 1
        # A run of k successes starting at i covers all following
        # indices if k itself succeeds, by addition of k.
        k = next((i for i in range(1,len(available)) if available[i]), None)
        if not k or len(available) <= k or not all(available[-k:]):
            # Resolve only the uncovered triples using a second DP,
            # whose state is the reachability of each possible final row.
            extra=reachability(rows,2*LIMIT)
            assert extra[:LIMIT+1]==found, rows
            found=extra
            available=found[::d]
            k=next(i for i,v in enumerate(available) if i and v)
            assert len(available)>k and all(available[-k:]), rows
            extended += 1
            largest_extra=max(largest_extra, (len(available)-1)*d)
        certified += 1
        gaps = [i for i,ok in enumerate(available) if not ok]
        if gaps and gaps[-1]*d>maxgap[0]:
            maxgap=(gaps[-1]*d,rows,d)
        assert reduce(gcd,(i for i,v in enumerate(found) if v))==d
        hit = next((j for j in range(len(available)-1)
                    if available[j] and available[j+1]),None)
        if hit is not None:
            assert all(available[hit*(hit-1):])
    print('Support grid',SIDE**3,'triples of subsets of 1..'+str(K),'through width',LIMIT)
    print('Feasible',feasible,'infeasible',SIDE**3-feasible)
    print('Exact tail certified by observed consecutive successes',certified)
    print('Required separate reachability checks past the grid',extended,'through width',largest_extra)
    print('Feasible but no positive witness in the original grid',misses)
    print('Largest missing multiple among certified cases (width, lists, period)',maxgap)


def reachability(rows,bound):
    step = bound+1
    plane = step*step
    hits = bytearray(step**3)
    hits[0] = 7
    for x in range(bound+1):
        for y in range(x+1):
            for z in range(y+1):
                i=x*plane+y*step+z
                if not i:
                    continue
                value=0
                for t in rows[0]:
                    if t<=x-y and hits[i-t*plane]&6:
                        value |= 1
                        break
                for m in rows[1]:
                    if m<=y-z and hits[i-m*step]&5:
                        value |= 2
                        break
                for t in rows[2]:
                    if t<=z and hits[i-t]&3:
                        value |= 4
                        break
                hits[i]=value
    return [bool(hits[i*(1+plane+step)]) for i in range(step)]


def counts(rows, bound):
    # Forward run DP. A run can start only after a different row.
    layers = [defaultdict(int) for _ in range(3*bound+1)]
    layers[0][(0,0,0),3]=1
    a=[0]*(bound+1)
    for layer,states in enumerate(layers):
        for (point,last),amt in states.items():
            if point[0]==point[2]:
                a[point[0]]+=amt
            for i,choices in enumerate(rows):
                if last==i:
                    continue
                for length in choices:
                    nxt = list(point)
                    nxt[i]+=length
                    if bound>=nxt[0]>=nxt[1]>=nxt[2]:
                        layers[layer+length][tuple(nxt),i]+=amt
        states.clear()
    return a


def growth():
    sets=[tuple(j for j in range(1,4) if mask & (1<<(j-1))) for mask in range(1,8)]
    checked=0
    for rows in product(sets,repeat=3):
        a=counts(rows,18)
        for n in range(1,18):
            if not a[n]:
                continue
            for m in range(1,19-n):
                assert a[n+m]>=2*a[m],(rows,n,m)
                checked+=1
    print('Doubling comparisons through width 18 over 343 triples',checked)
    for rows,bound in [(((2,3),)*3,10),(((2,),(1,3),(2,)),18),(((4,8),(3,9),(5,10)),60)]:
        a=counts(rows,bound)
        print(rows,'period',period(rows),'positive widths and counts',[(i,x) for i,x in enumerate(a) if i and x])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization to keep assertions active')
    signal.alarm(75)
    support_grid()
    growth()
    print('These finite checks are independent of the Lean proofs.')
