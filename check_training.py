"""Exact checks of finite training and binary continuation, Python 3.8+.

Data come from the run-by-run dynamic program in check_masks.py. The
elimination is implemented on numerical coefficient vectors. Lean instead
works with functions. Neither implementation uses floating-point arithmetic.
"""
from math import gcd
import signal
from check_masks import LIMIT, counts, require


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def reduce_row(v):
    g = 0
    for x in v:
        g = gcd(g, x)
    return [x // (g or 1) for x in v]


def observe(table, mask, n, order, degree):
    out = []
    for lag in range(order+1):
        width = max(0, n-lag)
        value = table[width][mask & ((1 << width)-1)]
        out.extend(n**k * value for k in range(degree+1))
    return out


def train(table, mask, skip, end, order, degree):
    dim = (order+1)*(degree+1)
    tests = [[int(i == j) for j in range(dim)] for i in range(dim)]
    for n in range(skip+1, end+1):
        obs = observe(table, mask, n, order, degree)
        pivot = next((x for x in tests if dot(x, obs)), None)
        if pivot is None:
            continue
        tests.remove(pivot)
        a = dot(pivot, obs)
        tests = [reduce_row([a*p-dot(x, obs)*q for p, q in zip(x, pivot)])
                 for x in tests]
    return tests


def attempt(table, seed, skip, end, order, degree):
    # Future bits of seed are inaccessible after this point.
    mask = seed & ((1 << end)-1)
    tests = train(table, mask, skip, end, order, degree)
    for n in range(end+1, LIMIT+1):
        options = []
        for candidate in (mask, mask | (1 << (n-1))):
            row = observe(table, candidate, n, order, degree)
            if all(dot(x, row) == 0 for x in tests):
                options.append(candidate)
        if len(options) != 1:
            return n, mask, tests, len(options)
        mask = options[0]
    return LIMIT+1, mask, tests, 1


def word(mask, n):
    return ''.join(str((mask >> i) & 1) for i in range(n))


if __name__ == "__main__":
    signal.alarm(35)
    data = counts(3)
    print("Finite training tests through width", LIMIT)
    for q, skip, end, order in [(1, 0, 5, 1), (2, 1, 10, 2)]:
        target = sum(1 << (n-1) for n in range(q, LIMIT+1, q))
        stop, got, tests, how_many = attempt(data, target, skip, end, order, 2)
        require(stop > LIMIT and got == target, ("prediction", q, stop, got))
        print(f"Multiples of {q}, widths {skip+1}..{end}, order {order}, degree 2")
        print("  seed", word(target, end), "generated", word(got, LIMIT))
        print("  remaining tests", tests)
    short = attempt(data, sum(1 << i for i in range(1, 10, 2)), 1, 9, 2, 2)
    require(short[0] == 10, ("short training", short))
    print("Using widths 2..9 for evens leaves", short[3], "options at width 10.")
    found = False
    for seed in range(32):
        stop, mask, tests, size = attempt(data, seed, 0, 5, 1, 2)
        if 6 < stop <= LIMIT:
            print("First delayed failure, widths 1..5, order 1, degree 2")
            print("  seed", word(seed, 5), "generated", word(mask, stop-1),
                  "then", size, "options at width", stop)
            found = True
            break
    require(found, "missing delayed failure")
    print("A failure eliminates this seed only. Finite survival cannot prove validity.")
