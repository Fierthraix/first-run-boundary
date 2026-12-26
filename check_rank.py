"""Finite rank checks for run restrictions on standard tableaux of shape (n,n,n).

Run with Python 3.8+ on macOS or Linux. No packages, network or files needed.
Use --json to print counts and every minor certificate. Rows are actual n,
and column labels are pairs (j,k) in increasing order of (j+k,j).
The rank of a finite window is a lower bound on the infinite-column rank.
It cannot establish an upper bound, eventual recurrence, or non-recurrence.
"""

import itertools
import json
import resource
import signal
import sys
from math import factorial, gcd, isqrt

MAX_N = 32
MAX_D = 5
ROWS = list(range(0, MAX_N - MAX_D + 1))
PRIME = 1_000_000_007
# A positive cap tests the first that many runs if present. Zero tests all.
# Indexing is global in the row word. The empty word convention is specified in paths.
RULES = (
    ("unrestricted", 0, lambda r: True),
    ("first square", 1, lambda r: isqrt(r)**2 == r),
    ("first odd", 1, lambda r: r % 2 == 1),
    ("first 2 odd", 2, lambda r: r % 2 == 1),
    ("first 3 odd", 3, lambda r: r % 2 == 1),
    ("first 4 odd", 4, lambda r: r % 2 == 1),
    ("all odd", 0, lambda r: r % 2 == 1),
    ("all even", 0, lambda r: r % 2 == 0),
    ("first >=2", 1, lambda r: r >= 2),
    ("first 2 >=2", 2, lambda r: r >= 2),
    ("all >=2", 0, lambda r: r >= 2),
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_memory():
    units = 1 if sys.platform == "darwin" else 1024
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * units
    require(rss < 240 * 1024**2, "memory guard reached")


def paths(cap, allowed):
    """Each state records row counts, open run's row and length, capped run index.

    Prefixes satisfy a >= b >= c. A failed test of the open run bars switching
    rows or terminating here, but extending the same run is still allowed.
    One traversal counts every target width through MAX_N.
    """
    # For onlyFirst, Lean tests the empty word at zero. For the other
    # rows the test applies to each existing run in the specified range.
    out = [int(allowed(0)) if cap == 1 else 1] + [0] * MAX_N
    states = {(1, 0, 0, 0, 1, 1): 1}
    for _ in range(3 * MAX_N):
        check_memory()
        require(len(states) < 100_000, "state guard reached")
        nxt = {}
        for (a, b, c, row, length, i), number in states.items():
            ok = (cap and i > cap) or allowed(length)
            if a == c and ok:
                out[a] += number
            for j, can_add in enumerate((a < MAX_N, b < a, c < b)):
                if not can_add or (j != row and not ok):
                    continue
                if j == row:
                    size, index = length + 1, i
                else:
                    size, index = 1, min(i + 1, cap + 1)
                key = (a + (j == 0), b + (j == 1), c + (j == 2), j, size, index)
                nxt[key] = nxt.get(key, 0) + number
        states = nxt
    require(not states, "incomplete traversal")
    return out


def brute(n):
    """Enumerate increasing row fillings independently, then test columns."""
    totals = {label: 0 for label, _, _ in RULES}
    interior = range(2, 3*n)
    for tail in itertools.combinations(interior, n-1):
        top = (1,) + tail
        rest = [x for x in interior if x not in top]
        for middle in itertools.combinations(rest, n):
            bottom = [x for x in rest if x not in middle] + [3*n]
            if not all(x < y < z for x, y, z in zip(top, middle, bottom)):
                continue
            word = [None] * (3*n)
            for row, cells in enumerate((top, middle, bottom)):
                for x in cells:
                    word[x-1] = row
            lengths = [len(list(g)) for _, g in itertools.groupby(word)]
            for label, cap, allowed in RULES:
                if all(allowed(r) for r in lengths[:cap or None]):
                    totals[label] += 1
    return totals


def hook(n):
    return 2 * factorial(3*n) // (factorial(n)*factorial(n+1)*factorial(n+2))


def validate(counts):
    for n in range(1, 6):
        for name, number in brute(n).items():
            require(counts[name][n] == number, ("row fillings", name, n))
    for n in range(1, MAX_N+1):
        require(counts["unrestricted"][n] == hook(n), ("hook formula", n))
        # Collapse each pair of identical letters in the even-run case.
        expected = 0 if n % 2 else hook(n//2)
        require(counts["all even"][n] == expected, ("even runs", n))
        squares = odd = 0
        for r in range(1, n+1):
            num = 2 * r * (r+2) * factorial(3*n-r-1)
            den = factorial(n+2)*factorial(n)*factorial(n-r)
            atom, remain = divmod(num, den)
            require(remain == 0, ("nonintegral atom", n, r))
            if r % 2:
                odd += atom
            if isqrt(r)**2 == r:
                squares += atom
        require(counts["first square"][n] == squares, ("first square", n))
        require(counts["first odd"][n] == odd, ("first odd", n))


def modular_pivots(matrix):
    """Record original row and column indices of a nonsingular submatrix."""
    a = [[x % PRIME for x in row] for row in matrix]
    order = list(range(len(a)))
    cols = []
    for j in range(len(a[0])):
        i = len(cols)
        pivot = next((s for s in range(i, len(a)) if a[s][j]), None)
        if pivot is None:
            continue
        order[i], order[pivot] = order[pivot], order[i]
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][j], -1, PRIME)
        for s in range(i+1, len(a)):
            factor = a[s][j] * inv % PRIME
            if factor:
                a[s] = [(x-factor*y) % PRIME for x, y in zip(a[s], a[i])]
        cols.append(j)
    return order[:len(cols)], cols


def determinant(minor):
    """Bareiss integer elimination. Selected pivots are units modulo PRIME."""
    if not minor:
        return 1
    a = [row[:] for row in minor]
    previous = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        require(pivot % PRIME != 0, "bad pivot in minor")
        for s in range(i+1, len(a)):
            for j in range(i+1, len(a)):
                x = a[s][j]*pivot - a[s][i]*a[i][j]
                a[s][j], rem = divmod(x, previous)
                require(rem == 0, "non-exact Bareiss division")
        previous = pivot
    return a[-1][-1]


def rank_over_q(matrix):
    """Independent exact finite rank by reducing integer rows over Q."""
    basis = {}
    for original in matrix:
        row = original[:]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = row
                break
            old = basis[j]
            row = [old[j]*x-row[j]*y for x, y in zip(row, old)]
            content = 0
            for x in row:
                content = gcd(content, x)
            if content > 1:
                row = [x//content for x in row]
    return len(basis)


def certificate(counts, degree):
    cols = [(j, total-j) for total in range(degree+1) for j in range(total+1)]
    matrix = [[n**k * counts[n+j] for j, k in cols] for n in ROWS]
    rr, cc = modular_pivots(matrix)
    minor = [[matrix[i][j] for j in cc] for i in rr]
    residue = determinant(minor) % PRIME
    rank = rank_over_q(matrix)
    require(residue and len(rr) == rank, ("minor did not certify finite rank", degree))
    return {"d": degree, "rank": rank, "rows": [ROWS[i] for i in rr],
            "columns": [cols[j] for j in cc], "det_mod_p": residue}


def main():
    require(sys.argv[1:] in ([], ["--json"]), "Usage: check_rank.py [--json]")
    signal.alarm(120)
    require(all(PRIME % k for k in range(2, isqrt(PRIME)+1)), "bad modulus")
    counts = {name: paths(cap, predicate) for name, cap, predicate in RULES}
    validate(counts)
    certs = {name: [certificate(seq, d) for d in range(MAX_D+1)]
             for name, seq in counts.items()}
    check_memory()
    if sys.argv[1:]:
        print(json.dumps({"p": PRIME, "row_window": ROWS, "counts_from_n0": counts,
                          "minor_certificates": certs}, separators=(",", ":")))
        return
    print("Exact finite ranks over Q for n^k a(n+j), ordered by (j+k,j).")
    print("Rows n=0..27. Widths through 32. Columns j+k <= d.")
    print("The final column gives the d=5 witness determinant modulo", PRIME)
    print("Rule            d=0 d=1 d=2 d=3 d=4 d=5    det mod p")
    print("Columns           1   3   6  10  15  21")
    for name, witnesses in certs.items():
        ranks = "".join(f"{w['rank']:4d}" for w in witnesses)
        print(f"{name:15s}{ranks}   {witnesses[-1]['det_mod_p']:10d}")
    print("New columns at each total degree on these rows")
    for name, witnesses in certs.items():
        ranks = [0]+[w["rank"] for w in witnesses]
        gains = [b-a for a,b in zip(ranks,ranks[1:])]
        require(all(0 <= gain <= d+1 for d,gain in enumerate(gains)), "bad increment")
        print(f"{name:15s}" + "".join(f"{g:4d}" for g in gains))
    print("First m tests the first m runs present, globally in the row word.")
    print("All rules matched direct row fillings through width 5.")
    print("Hook counts, first odd, first square and all even matched through width 32.")
    print("Use --json for counts and every witness in determinant order.")
    print("Finite ranks give lower bounds on infinite ranks only.")
    print("These tests alone do not establish eventual recurrence or its failure.")


if __name__ == "__main__":
    main()
