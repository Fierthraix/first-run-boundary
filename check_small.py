"""Independent finite tests of the first-run transform. Python 3.8+, stdlib only.
These test finite cases and are not used in the Lean proof.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, factorial as fac, isqrt

N = 32
I = range(N + 1)


def brute(n):
    """All increasing rows with 1 at top left and 3n at bottom right."""
    counts = [0] * (n + 1)
    for suffix in combinations(range(2, 3*n), n-1):
        top = (1,) + suffix
        rest = [i for i in range(2, 3*n) if i not in top]
        for mid in combinations(rest, n):
            bot = [i for i in rest if i not in mid] + [3*n]
            if all(a < b < c for a, b, c in zip(top, mid, bot)):
                counts[mid[0]-1] += 1
    return counts


@lru_cache(None)
def paths(a, b, c):
    """Ballot paths from zero to (a,b,c), by last step."""
    if not a >= b >= c >= 0:
        return 0
    if a == 0:
        return 1
    return paths(a-1, b, c) + paths(a, b-1, c) + paths(a, b, c-1)


def T(f):
    return [f[0]] + [sum(comb(3*n-r-1, n-r)*f[r] for r in range(n+1))
                     for n in range(1, N+1)]


def inverse(g):
    # Coefficients of (1-3x)/(1-x) * g(x*(1-x)^2).
    def col(r, d):
        if d == 0:
            return 1
        if r == 0:
            return -2
        return (-1)**d * (comb(2*r-1, d) + 3*comb(2*r-1, d-1))
    return [sum(col(r, n-r)*g[r] for r in range(n+1)) for n in I]


def mix(a, f, b, g):
    return [a*f[i] + b*g[i] for i in I]


def X(f):
    return [0] + f[:-1]


def E(f):
    return [i*f[i] for i in I]


def lin(a, f):
    return mix(1, f, -a, X(f))


def diff(f):
    v = [f[0]]
    for a in f[1:]:
        v.append(a + 3*v[-1])
    return E(lin(1, v))


def check_ops(f):
    tf = T(f)
    assert inverse(tf) == T(inverse(f)) == f
    assert T(X(lin(1, lin(1, f)))) == X(tf)
    assert T(E(lin(1, f))) == E(T(lin(3, f)))
    assert T(diff(f)) == E(tf)
    for p in range(6):
        def lag(v):
            return ([0]*p + v)[:N+1]

        def step(v):
            return mix(1, v, -1, lag(v))

        def D(v):
            return step(lin(3, v))

        def C(v):
            return mix(p, lag(lin(3, v)), 3, X(step(v)))

        u, w = f, D(D(diff(f)))
        for k in range(4):
            v = lin(1, step(u))
            assert w == mix(1, E(D(v)), k+2, C(v)), (p, k)
            u, w = D(u), D(w)


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O so assertions run")
    rows = {}
    for n in range(1, N+1):
        row = [0] + [paths(n, n-1, n-r) for r in range(1, n+1)]
        assert sum(row) == paths(n, n, n), n
        if n <= 5:
            assert brute(n) == row, n
        for r in range(1, n+1):
            assert row[r]*fac(n+2)*fac(n) == (
                2*r*(r+2)*fac(2*n-1)*comb(3*n-r-1, n-r)), (n, r)
        rows[n] = row
    print("Tableaux OK: exhaustive row fillings through n=5, path counts through n=32")

    expected = [(1, 1, 0, 1), (5, 3, 2, 3), (42, 26, 16, 21),
                (462, 280, 182, 224), (6006, 3606, 2400, 2862)]
    for n, target in enumerate(expected, 1):
        row = rows[n]
        squares = sum(row[k*k] for k in range(1, isqrt(n)+1))
        assert (sum(row), sum(row[1::2]), sum(row[2::2]), squares) == target
    print("README counts OK")

    masks = [{r for r in range(1, 6) if bits & (1 << (r-1))} for bits in range(32)]
    masks += [set(I), {r for r in I if r % 3 == 1}, {r for r in I if r % 5 in (0, 2)},
              {i*i for i in range(6)}, {1 << i for i in range(6)}]
    for mask in masks:
        f = [r*(r+2) if r in mask else 0 for r in I]
        tf = T(f)
        for n, row in rows.items():
            count = sum(m for r, m in enumerate(row) if r in mask)
            assert count*fac(n+2)*fac(n) == 2*fac(2*n-1)*tf[n], (n, mask)
    print(f"Normalization OK: {len(masks)} masks, including periodic and sparse subsets")
    for r in I:
        check_ops([int(i == r) for i in I])
    print("Operators OK: two-sided inverse, T_L, T_weighted, T_diff, powD_diff")
    print("All basis vectors in degrees 0..32, clearing parameters p=0..5, k=0..3")


if __name__ == "__main__":
    main()
