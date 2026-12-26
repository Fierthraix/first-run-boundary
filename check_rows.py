"""Exhaustive row-specific checks for widths 1 through 5 (Python 3.8+, Unix).

Run python3 -B check_rows.py. Each length uses three bits in row order,
top first (least significant). A set bit permits this row and length.
"""

from itertools import groupby
from math import factorial
import resource
import signal
import sys


def words(n, a=0, b=0, c=0, w=()):
    """Append a single letter while preserving the ballot inequalities."""
    if c == n:
        yield w
    if a < n:
        yield from words(n, a+1, b, c, w+(0,))
    if b < a:
        yield from words(n, a, b+1, c, w+(1,))
    if c < b:
        yield from words(n, a, b, c+1, w+(2,))


def check(n):
    stride = 8**(n-1)
    counts = [0] * (8*stride)
    base, left, right = ([0] * stride for _ in range(3))
    for w in words(n):
        used = 0
        for row, block in groupby(w):
            length = len(list(block))
            used |= 1 << (3*(length-1) + row)
        counts[used] += 1
        # Partition by full outer rows, ignoring the middle-row flag.
        outer = (used // stride) & 5
        if outer != 5:
            bucket = {0: base, 1: left, 4: right}[outer]
            bucket[used % stride] += 1

    # Sum exact-support frequencies over all subsets of each allowance.
    for bit in range(3*n):
        step = 1 << bit
        for mask in range(len(counts)):
            if mask & step:
                counts[mask] += counts[mask ^ step]
    if counts[-1]*factorial(n)*factorial(n+1)*factorial(n+2) != 2*factorial(3*n):
        raise RuntimeError(("hook count", n, counts[-1]))

    distribution = [0]*6
    first = None
    for prefix in range(stride):
        # Enumerate submasks directly to compute A0, L and R.
        a = l = r = 0
        sub = prefix
        while True:
            a += base[sub]
            l += left[sub]
            r += right[sub]
            if sub == 0:
                break
            sub = (sub-1) & prefix
        totals = []
        for choice in range(8):
            x, y, z = choice & 1, (choice >> 1) & 1, choice >> 2
            direct = counts[prefix + stride*choice]
            if direct != a + x*l + z*r + x*y*z:
                raise RuntimeError(("step", n, prefix, choice, a, l, r, direct))
            totals.append(direct)
        distinct = len(set(totals))
        if not 2 <= distinct <= 5:
            raise RuntimeError(("branching", n, prefix, totals))
        distribution[distinct] += 1
        if distinct == 5 and first is None:
            first = (n, prefix, a, l, r, totals)
    print(f"{n:2} {counts[-1]:9} {len(counts):11}", *distribution[2:])
    return first


if __name__ == "__main__":
    signal.alarm(10)
    print(" n  tableaux assignments   prefixes with 2, 3, 4, 5 distinct totals")
    results = [check(n) for n in range(1, 6)]
    sample = next(x for x in results if x is not None)
    print("First five-total example (width, prefix, A0, L, R, counts in choice order)")
    print(sample)
    print("Finite checks only.")
    units = 1 if sys.platform == "darwin" else 1024
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * units >= 100 * 1024**2:
        raise RuntimeError("Memory limit exceeded")
