"""Exact finite checks for one allowed-length set applied to every run.

Run python3 -B check_masks.py [TARGET] on macOS or Linux, Python 3.8+.
The target is a binary string, left to right from width 1. Its default is
the Thue–Morse sequence at positive indices 1 through 12. These tests do
not supply a proof for arbitrary widths.
"""

from collections import defaultdict
from itertools import combinations, groupby
from math import factorial
import resource
import signal
import sys

LIMIT = 12


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def check_memory():
    units = 1 if sys.platform == "darwin" else 1024
    used = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * units
    require(used < 230 * 1024**2, "resident memory guard reached")


def histogram(height):
    """Count ballot words by the exact set of lengths used.

    Each transition adds a complete positive run in a different row.
    All intermediate prefixes stay legal because the row being extended
    never exceeds the row above it. The top row is capped at LIMIT.
    Bit r-1 records use of length r. All arithmetic is integral.
    """
    hist = [[0] * (1 << n) for n in range(LIMIT+1)]
    layers = [defaultdict(int) for _ in range(height*LIMIT+1)]
    layers[0][((0,)*height, -1, 0)] = 1
    for total, layer in enumerate(layers):
        check_memory()
        require(sum(map(len, layers)) < 400_000, "state guard reached")
        for (shape, last, used), number in layer.items():
            if shape[0] == shape[-1]:
                hist[shape[0]][used] += number
            for row, old in enumerate(shape):
                if row == last:
                    continue
                ceiling = shape[row-1] if row else LIMIT
                for run in range(1, ceiling-old+1):
                    nxt = shape[:row] + (old+run,) + shape[row+1:]
                    key = (nxt, row, used | (1 << (run-1)))
                    layers[total+run][key] += number
        layer.clear()
    return hist


def brute(height, n):
    """Check widths 1..5 by assigning labels to increasing rows directly."""
    hist = [0] * (1 << n)
    labels = range(2, height*n)
    for tail in combinations(labels, n-1):
        top = (1,) + tail
        rest = [a for a in labels if a not in tail]
        for middle in combinations(rest, n if height == 3 else 0):
            bottom = [a for a in rest if a not in middle] + [height*n]
            rows = (top, middle, bottom) if height == 3 else (top, bottom)
            if any(a >= b for x, y in zip(rows, rows[1:]) for a, b in zip(x, y)):
                continue
            word = [None] * (height*n)
            for row, cells in enumerate(rows):
                for label in cells:
                    word[label-1] = row
            used = 0
            for _, group in groupby(word):
                used |= 1 << (len(list(group))-1)
            hist[used] += 1
    return hist


def zeta(hist, n):
    """After the transform, entry S counts words whose used set lies in S."""
    arr = hist[:]
    for i in range(n):
        bit = 1 << i
        for s in range(len(arr)):
            if s & bit:
                arr[s] += arr[s ^ bit]
    return arr


def counts(height):
    hist = histogram(height)
    out = []
    for n, row in enumerate(hist):
        if 1 <= n <= 5:
            require(row == brute(height, n), ("row fillings", height, n))
        accepted = zeta(row, n)
        num = factorial(height*n)
        den = 1
        for i in range(height):
            num *= factorial(i)
            den *= factorial(n+i)
        require(den * accepted[-1] == num, ("hook count", height, n))
        if n <= 5:
            for s, value in enumerate(accepted):
                direct = sum(c for used, c in enumerate(row) if used & s == used)
                require(value == direct, ("subset sum", height, n, s))
        out.append(accepted)
    return out


def signature(three, mask, width):
    return "".join(str(three[n][mask & ((1 << n)-1)] % 2)
                   for n in range(1, width+1))


def recover(three, target):
    """Fix one bit at a time. Later bits cannot affect earlier widths."""
    mask = 0
    for n, want in enumerate(target, 1):
        if three[n][mask] % 2 != int(want):
            mask |= 1 << (n-1)
    return mask


def main():
    signal.alarm(50)
    default = "".join(str(bin(n).count("1") % 2) for n in range(1, LIMIT+1))
    target = sys.argv[1] if len(sys.argv) == 2 else default
    if len(sys.argv) > 2 or not 1 <= len(target) <= LIMIT or set(target) - set("01"):
        raise SystemExit(f"Usage: check_masks.py [1 to {LIMIT} binary digits]")
    two, three = counts(2), counts(3)
    print("Exact checks for a common allowed set S in all rows and runs.")
    print("Raw histograms match independent row fillings through width 5.")
    print("Two- and three-row hook counts agree through width", LIMIT)
    print(" n   masks   distinct parity prefixes   toggles   max difference")
    for n in range(1, LIMIT+1):
        high = 1 << (n-1)
        largest = 0
        for s in range(high):
            diff = three[n][s | high] - three[n][s]
            require(diff > 0 and diff % 2 == 1, ("toggle", n, s))
            require(diff == 2*two[n][s | high] - 1, ("two-row formula", n, s))
            largest = max(largest, diff)
        seen = set()
        for s in range(2*high):
            sig = signature(three, s, n)
            require(recover(three, sig) == s, ("inverse", n, s))
            seen.add(sig)
        require(len(seen) == 2*high, ("bijection", n))
        print(f"{n:2} {2*high:7} {len(seen):26} {high:9} {largest:16}")
    print(f"All {(1 << LIMIT)-1} differences were positive, odd, and equal to")
    print("2*A2(S union {n}, n) - 1 for S a subset of {1,...,n-1}.")
    mask = recover(three, target)
    sig = signature(three, mask, len(target))
    require(sig == target, ("requested target", target))
    print("Target" if len(sys.argv) == 2 else "Positive-index Thue-Morse target", target)
    print("Allowed lengths", [i+1 for i in range(len(target)) if mask & (1 << i)])
    print("Three-row counts", [three[n][mask & ((1 << n)-1)]
                               for n in range(1, len(target)+1)])
    print("Recovered parity", sig)
    print("Finite checks only. Width zero is excluded from the signature.")
    check_memory()


if __name__ == "__main__":
    main()
