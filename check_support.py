"""Finite support checks for row-specific run lengths, Python 3.8+, Unix.

Run python3 -B check_support.py. All arithmetic and packed bit sets are exact.
The dynamic program builds runs independently of the arithmetic criteria.
A missing witness through the cutoff alone cannot prove nonexistence.
"""

from itertools import product
import resource
import signal
import sys

K = 5
LIMIT = 60
SIDE = 1 << K
POSITIONS = SIDE**3
ALL = (1 << POSITIONS) - 1


def guard():
    units = 1 if sys.platform == "darwin" else 1024
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * units
    if rss >= 96 * 1024**2:
        raise RuntimeError("Memory guard reached")


def index(top, middle, bottom):
    return top + SIDE * (middle + SIDE * bottom)


def row_mask(lengths):
    return sum(1 << (x-1) for x in lengths)


def enabled(row, length):
    # At position index(T,M,C) the bit says whether this run is allowed.
    stride = 1 << (row*K + length-1)
    return (ALL // ((1 << stride) + 1)) << stride


def supports():
    """Yield (width, mask of rules admitting this width) for 1..LIMIT.

    A state in layer x+y+z has row lengths x>=y>=z. For each possible
    next row, store the rules admitting a path whose last row differs
    from it. Appending one whole block preserves the prefix inequalities
    exactly when the endpoint remains ordered. Layers wrap only after
    every possible successor of the old states has been computed.
    """
    allow = [[0] + [enabled(r, k) for k in range(1, K+1)] for r in range(3)]
    layers = [{} for _ in range(K+1)]
    layers[0][0, 0] = (ALL, ALL, ALL)
    for total in range(1, 3*LIMIT+1):
        guard()
        layer = layers[total % (K+1)]
        layer.clear()
        prev = [layers[(total-i) % (K+1)] for i in range(K+1)]
        for x in range((total+2)//3, min(total, LIMIT)+1):
            for y in range((total-x+1)//2, min(total-x, x)+1):
                z = total-x-y
                top = middle = bottom = 0
                for i in range(1, min(x-y, K)+1):
                    top |= prev[i][x-i, y][0] & allow[0][i]
                for i in range(1, min(y-z, K)+1):
                    middle |= prev[i][x, y-i][1] & allow[1][i]
                for i in range(1, min(z, K)+1):
                    bottom |= prev[i][x, y][2] & allow[2][i]
                layer[x, y] = (middle | bottom, top | bottom, top | middle)
                if x == y == z:
                    yield x, top | middle | bottom


def singleton(a, b, c, n):
    return (n % a == n % b == n % c == 0 and b <= a and b <= c
            and a*c < b*(a+c))


def general(T, M, C):
    a, b, c = min(T), min(M), min(C)
    return max(T) >= b and max(C) >= b and any(a*c < m*(a+c) for m in M)


def bitcount(x):
    return bin(x).count("1")


def check_example(sets, n, runs, found):
    """Check a concrete word, including every letter's ballot constraint."""
    pos = index(*(row_mask(s) for s in sets))
    if not (found[n] >> pos) & 1 or not general(*sets):
        raise RuntimeError(("missing example", sets, n))
    if any(b <= a and b <= c and a*c < b*(a+c) for a, b, c in product(*sets)):
        raise RuntimeError(("compatible singleton", sets))
    counts = [0, 0, 0]
    last = None
    for row, length in runs:
        if row == last or length not in sets[row]:
            raise RuntimeError(("bad block", sets, row, length))
        last = row
        for _ in range(length):
            counts[row] += 1
            if not counts[0] >= counts[1] >= counts[2]:
                raise RuntimeError(("bad prefix", sets, counts))
    if counts != [n]*3:
        raise RuntimeError(("bad total", sets, counts))
    print("Mixed witness with no viable singleton triple", sets, "width", n)
    print(" ", " ".join("TMB"[r]+str(k) for r, k in runs))


def main():
    dist = {}
    predicted = seen = 0
    options = [tuple(x for x in range(1, K+1) if (j >> (x-1)) & 1)
               for j in range(SIDE)]
    for t, m, c in product(range(1, SIDE), repeat=3):
        if general(options[t], options[m], options[c]):
            predicted |= 1 << index(t, m, c)
    fixed = [(a, b, c, index(1 << (a-1), 1 << (b-1), 1 << (c-1)))
             for a, b, c in product(range(1, K+1), repeat=3)]
    found = {}
    for n, actual in supports():
        found[n] = actual
        for a, b, c, pos in fixed:
            if ((actual >> pos) & 1) != singleton(a, b, c, n):
                raise RuntimeError(("singleton mismatch", a, b, c, n))
        if actual & ~predicted:
            raise RuntimeError(("unexpected positive", n, (actual & ~predicted).bit_length()-1))
        if actual & ~seen:
            dist[n] = bitcount(actual & ~seen)
            seen |= actual
    if len(found) != LIMIT:
        raise RuntimeError("missing width")
    print("Lengths 1..%d, widths 1..%d." % (K, LIMIT))
    print("Singleton tests passed", len(fixed) * LIMIT)
    print("Nonempty row-set triples", (SIDE-1)**3)
    print("Predicted positive", bitcount(predicted), "observed positive", bitcount(seen))
    print("First positive width -> number of triples", dist)
    print("Predicted negative with a witness", bitcount(seen & ~predicted))
    print("Predicted positive without a witness through cutoff", bitcount(predicted & ~seen))
    if predicted != seen:
        raise RuntimeError(("missing finite witness", (predicted & ~seen).bit_length()-1))
    check_example(((1, 4), (2,), (4,)), 12,
                  [(0, 4), (1, 2), (0, 4), (1, 2), (0, 1), (1, 2), (0, 1),
                   (1, 2), (0, 1), (2, 4), (1, 2), (0, 1), (2, 4), (1, 2), (2, 4)], found)
    check_example(((2,), (1, 3), (2,)), 6,
                  [(0, 2), (1, 1), (0, 2), (1, 3), (0, 2),
                   (2, 2), (1, 1), (2, 2), (1, 1), (2, 2)], found)
    print("Only finite cases checked. Absence through the cutoff cannot prove zero support.")
    guard()


if __name__ == "__main__":
    signal.setitimer(signal.ITIMER_PROF, 14)
    main()
