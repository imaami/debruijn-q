#!/usr/bin/env python3
"""Basic checks used by the other programs.

A sequence is a list of integers in range(k). It is read as a cyclic word.

  python3 dbcheck.py        tests the functions below
"""
import sys

if sys.flags.optimize:
    sys.exit("run without -O: the checks of these programs are assert"
             " statements")


def is_de_bruijn(seq, k, n):
    """True if every word of length n over range(k) occurs exactly once as
    a factor of the cyclic word seq."""
    total = k ** n
    if len(seq) != total or any(not 0 <= x < k for x in seq):
        return False
    seen = bytearray(total)
    w = 0
    for i in range(total + n - 1):
        w = (w * k + seq[i % total]) % total
        if i >= n - 1:
            if seen[w]:
                return False
            seen[w] = 1
    return True


def discrepancy(seq, k):
    """max |s|_a - |s|_c over all factors s of the cyclic word seq of
    length at most len(seq) and all pairs of symbols a, c.

    For one ordered pair let h be the running sum of (+1 for a, -1 for c).
    A factor that does not wrap has the value h[j] - h[i] with i < j; a
    factor that wraps has the total minus such a value.
    """
    worst = 0
    for a in range(k):
        for c in range(k):
            if a == c:
                continue
            h = 0
            lowest = highest = 0      # of h[0..j-1]
            rise = fall = 0           # max of h[j]-h[i] and of h[i]-h[j], i<j
            for x in seq:
                h += (x == a) - (x == c)
                rise = max(rise, h - lowest)
                fall = max(fall, highest - h)
                lowest = min(lowest, h)
                highest = max(highest, h)
            worst = max(worst, rise, h + fall)
    return worst


def discrepancy_slow(seq, k):
    """The same number from the definition, for tests: every start, every
    length up to len(seq)."""
    total = len(seq)
    worst = 0
    for start in range(total):
        count = [0] * k
        for length in range(1, total + 1):
            count[seq[(start + length - 1) % total]] += 1
            worst = max(worst, max(count) - min(count))
    return worst


def all_de_bruijn(k, n):
    """Every k-ary de Bruijn sequence of order n once, as the rotation that
    starts with n zeros (backtracking; only for very small k and n)."""
    total = k ** n
    seq = [0] * total
    used = bytearray(total)
    used[0] = 1

    def extend(pos, w):
        if pos == total:
            # the n - 1 windows that wrap around
            fresh = []
            ok = True
            for i in range(n - 1):
                w = (w * k + seq[i]) % total
                if used[w]:
                    ok = False
                    break
                used[w] = 1
                fresh.append(w)
            for x in fresh:
                used[x] = 0
            if ok:
                yield list(seq)
            return
        for x in range(k):
            y = (w * k + x) % total
            if not used[y]:
                used[y] = 1
                seq[pos] = x
                yield from extend(pos + 1, y)
                used[y] = 0

    yield from extend(n, 0)


if __name__ == "__main__":
    import random
    from math import factorial
    rng = random.Random(1)
    for _ in range(3000):
        k = rng.randint(2, 5)
        seq = [rng.randrange(k) for _ in range(rng.randint(1, 30))]
        assert discrepancy(seq, k) == discrepancy_slow(seq, k), seq
    print("discrepancy() equals the definition on 3000 random cyclic words")
    for k, n in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (4, 2)):
        count = 0
        for seq in all_de_bruijn(k, n):
            assert is_de_bruijn(seq, k, n)
            count += 1
        assert count == factorial(k) ** (k ** (n - 1)) // k ** n, (k, n, count)
    print("all_de_bruijn() gives (k!)^(k^(n-1)) / k^n sequences in 8 small cases")
