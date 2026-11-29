#!/usr/bin/env python3
"""Section 3 of the paper: the largest discrepancy D(k, n) of a k-ary de
Bruijn sequence of order n.

  python3 max_discrepancy.py          runs every check below, the last one
                                      for the pairs with k^n <= 300000
  python3 max_discrepancy.py LIMIT    the same with k^n <= LIMIT
  python3 max_discrepancy.py K N      prints one extremal sequence

The symbol 1 plays the role of a (it counts +1), the symbol 0 the role of
c (it counts -1). A word of length n is the number with these n digits in
base k, first symbol most significant.
"""
import random
import sys
from math import comb

from dbcheck import all_de_bruijn, discrepancy, is_de_bruijn

A, C = 1, 0


def D(k, n):
    """The formula of Theorem 1."""
    return sum(comb(n - 1, t - 1) * (k - 2) ** (n - t) * comb(t - 1, t // 2)
               for t in range(1, n + 1)) + n // 2


def scores(k, n):
    """s[w] = (number of a) - (number of c) for every word w of length n."""
    s = [0]
    for _ in range(n):
        s = [x + (d == A) - (d == C) for x in s for d in range(k)]
    return s


def circuit(k, n, inside, start):
    """The labels of an Euler circuit of the set of edges {w : inside[w]}
    of the de Bruijn graph on the words of length n - 1, from the vertex
    start (Hierholzer). The edge w goes from w // k to w % k^(n-1) and has
    the label w % k."""
    m = k ** (n - 1)
    ptr = [0] * m
    stack = [(start, None)]
    out = []
    while stack:
        v, label = stack[-1]
        d = ptr[v]
        while d < k and not inside[v * k + d]:
            d += 1
        if d < k:
            ptr[v] = d + 1
            stack.append(((v * k + d) % m, d))
        else:
            ptr[v] = k
            stack.pop()
            if label is not None:
                out.append(label)
    out.reverse()
    assert len(out) == sum(inside), "the set of edges is not connected"
    return out


def extremal(k, n):
    """The sequence of Proposition 11: an Euler circuit of the words of
    positive score from v* = c^(n-1-h) a^h, h = n // 2, followed by an
    Euler circuit of all other words from v*. Returns the two lists of
    labels."""
    h = n // 2
    start = 0
    for x in [C] * (n - 1 - h) + [A] * h:
        start = start * k + x
    s = scores(k, n)
    plus = circuit(k, n, [x > 0 for x in s], start)
    rest = circuit(k, n, [x <= 0 for x in s], start)
    return plus, rest


def difference(seq, a=A, c=C):
    return sum((x == a) - (x == c) for x in seq)


def fast_discrepancy(seq, k):
    """discrepancy() for a sequence in which all symbols are equally
    frequent: the largest range of the running sums over the pairs."""
    worst = 0
    for a in range(k):
        for c in range(a + 1, k):
            h = lo = hi = 0
            for x in seq:
                if x == a:
                    h += 1
                    if h > hi:
                        hi = h
                elif x == c:
                    h -= 1
                    if h < lo:
                        lo = h
            worst = max(worst, hi - lo)
    return worst


def check_table():
    want = {2: [1, 2, 3, 5, 8, 13, 23, 39],
            3: [1, 3, 6, 15, 37, 99, 270, 754],
            4: [1, 4, 11, 37, 128, 465, 1719, 6439],
            5: [1, 5, 18, 77, 341, 1561, 7250, 34020],
            6: [1, 6, 27, 141, 760, 4197, 23463, 132343]}
    for k, row in want.items():
        assert [D(k, n) for n in range(1, 9)] == row, k
    for n in range(1, 30):
        assert D(2, n) == comb(n - 1, n // 2) + n // 2
        assert D(4, n) == comb(2 * n - 1, n) + n // 2
    for k in range(2, 40):
        assert D(k, 1) == 1 and D(k, 2) == k
    print("table of D(k, n) and the special cases k = 2, k = 4, n = 2: ok")


def check_positive_part():
    """Lemma 7: the sum of the positive scores over all words is n times
    the sum in the formula."""
    for k in range(2, 8):
        for n in range(1, 9 if k < 5 else 7):
            p = sum(x for x in scores(k, n) if x > 0)
            assert p == n * (D(k, n) - n // 2), (k, n)
    print("Lemma 7 (sum of the positive scores) by enumeration, k = 2..7: ok")
    # P/n is the number of words of length n - 1 with the score 0 or 1,
    # and the coefficient of z^n in (1 + z)(1 + (k - 2) z + z^2)^(n - 1).
    for k in range(2, 8):
        poly = [1, 1]
        for n in range(1, 9 if k < 5 else 7):
            want = D(k, n) - n // 2
            assert sum(x in (0, 1) for x in scores(k, n - 1)) == want, (k, n)
            assert (poly[n] if n < len(poly) else 0) == want, (k, n)
            longer = [0] * (len(poly) + 2)
            for i, a in enumerate(poly):
                for j, b in enumerate((1, k - 2, 1)):
                    longer[i + j] += a * b
            poly = longer
    print("P/n as the number of words of length n - 1 with the score 0 or"
          " 1, and as a coefficient of (1 + z)(1 + (k-2)z + z^2)^(n-1),"
          " k = 2..7: ok")


def check_identity():
    """Lemma 5 on random cyclic words with random letter values. The
    length of the word may be smaller than n."""
    rng = random.Random(2)
    for _ in range(2000):
        n = rng.randint(2, 9)
        length = rng.randint(1, 40)
        y = [rng.choice((-1, 0, 1)) for _ in range(length)]
        left = (n - 1) // 2
        weight = [q + 1 if q < left else q + 1 - n for q in range(n - 1)]

        def phi(j):
            return sum(weight[q] * y[(j + q) % length] for q in range(n - 1))

        for j in range(length):
            window = sum(y[(j + i) % length] for i in range(n))
            assert n * y[(j + left) % length] - window == phi(j + 1) - phi(j)
    print("Lemma 5 (the identity) on 2000 random cyclic words: ok")


def check_all_sequences():
    """The largest discrepancy over all sequences of a few small cases."""
    for k, n in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2),
                 (4, 1), (4, 2), (3, 3)):
        hist = {}
        for seq in all_de_bruijn(k, n):
            d = fast_discrepancy(seq, k) if n > 1 else discrepancy(seq, k)
            hist[d] = hist.get(d, 0) + 1
        assert max(hist) == D(k, n), (k, n, hist)
        print(f"  all sequences, k={k} n={n}: discrepancy -> count"
              f" {dict(sorted(hist.items()))}, D = {D(k, n)}")
    print("largest discrepancy over all sequences equals D(k, n): ok")


def necklaces(n):
    """The binary necklaces of length n in lexicographic order, each with
    its period (the algorithm of Fredricksen, Kessler and Maiorana)."""
    a = [0] * (n + 1)
    out = []

    def extend(t, p):
        if t > n:
            if n % p == 0:
                out.append((a[1:], p))
            return
        a[t] = a[t - p]
        extend(t + 1, p)
        if a[t - p] == 0:
            a[t] = 1
            extend(t + 1, t)

    extend(1, 1)
    return out


def db_max(n):
    """The two parts of the sequence DB_max(n) of [GS22, Section 5], from
    the description there. D_d(n) is the concatenation of the periodic
    reductions of the necklaces of weight at least d in lexicographic
    order. The first part is the complement of D_d(n) for d = n // 2 + 1.
    The second part is D_e(n) for e = n - n // 2 with its last e - 1
    symbols, which are 1, moved to the front."""
    def d_sequence(d):
        return [x for word, p in necklaces(n) if sum(word) >= d
                for x in word[:p]]

    first = [1 - x for x in d_sequence(n // 2 + 1)]
    e = n - n // 2
    second = d_sequence(e)
    if e > 1:
        assert second[-(e - 1):] == [1] * (e - 1)
        second = second[-(e - 1):] + second[:-(e - 1)]
    return first, second


def check_db_max(top):
    """For k = 2 with a = 0 and c = 1, DB_max(n) is one of the sequences
    of Proposition 11: the windows with more symbols 0 than 1 are
    consecutive, and the word v* = 1^(n-1-h) 0^h, h = n // 2, stands
    before the first and after the last of them."""
    for n in range(2, top + 1):
        first, second = db_max(n)
        seq = first + second
        total = 2 ** n
        assert is_de_bruijn(seq, 2, n), n
        assert fast_discrepancy(seq, 2) == D(2, n), n
        positive = [2 * sum(seq[(i + j) % total] for j in range(n)) < n
                    for i in range(total)]
        count = len(first)
        assert positive == [True] * count + [False] * (total - count), n
        h = n // 2
        v = [1] * (n - 1 - h) + [0] * h
        assert seq[:n - 1] == v, n
        assert [seq[(count + i) % total] for i in range(n - 1)] == v, n
    print("DB_max(n) of [GS22] is one of the sequences of Proposition 11"
          f" (with a = 0, c = 1) and has discrepancy D(2, n): ok for"
          f" n = 2..{top}")


def least_sequence(k, n):
    """The lexicographically least de Bruijn sequence [FM78]: the Lyndon
    words over range(k) whose length divides n, in lexicographic order,
    one after the other."""
    seq = []
    a = [0] * (n + 1)

    def extend(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
            return
        a[t] = a[t - p]
        extend(t + 1, p)
        for x in range(a[t - p] + 1, k):
            a[t] = x
            extend(t + 1, t)

    extend(1, 1)
    return seq


def hsb_algorithm_1(k):
    """The sequence of Algorithm I of [HSB04] for k symbols, which are
    1, ..., k there and 0, ..., k - 1 here. place[i][j] is the place of
    the pair (i, j) in the sequence, as in that paper."""
    place = [[0] * (k + 1) for _ in range(k + 1)]
    place[1][1] = 1
    at = 2
    for i in range(1, k - 1):
        for j in range(i + 1, k):
            place[i][j], place[j][i] = at, at + 1
            at += 2
        place[i][k], place[k][i + 1], place[i + 1][i + 1] = at, at + 1, at + 2
        at += 3
    place[k - 1][k], place[k][k], place[k][1] = k * k - 2, k * k - 1, k * k
    seq = [None] * (k * k)
    for i in range(1, k + 1):
        for j in range(1, k + 1):
            assert seq[place[i][j] - 1] is None
            seq[place[i][j] - 1] = i - 1
    return seq


# The sequence for k = 3 and n = 4 as it is printed in [FM78, p. 209]:
# the necklaces are in decreasing order there.
FM78 = ("2 2221 2220 2211 2210 2201 2200 21 2120 2111 2110 2101 2100 20"
        " 2011 2010 2001 2000 1 1110 1100 10 1000 0")


def check_least():
    """The least sequence has a factor with (k-1)^(n-1) + n - 1 more
    symbols 0 than k - 1. For n = 2 and n = 3 this is D(k, n). The
    sequence of [HSB04, Algorithm I] is the least sequence of order 2.
    The printed sequence of [FM78] is the least sequence with the
    symbols x and k - 1 - x exchanged."""
    assert [2 - int(c) for c in FM78.replace(" ", "")] == least_sequence(3, 4)
    cases = [(k, n) for n in range(2, 8) for k in range(2, 9)
             if k ** n <= 40000]
    equal = []
    for k, n in cases:
        seq = least_sequence(k, n)
        assert is_de_bruijn(seq, k, n), (k, n)
        value = fast_discrepancy(seq, k)
        assert (k - 1) ** (n - 1) + n - 1 <= value <= D(k, n), (k, n)
        if n <= 3:
            assert value == (k - 1) ** (n - 1) + n - 1 == D(k, n), (k, n)
        if value == D(k, n):
            equal.append((k, n))
    assert (3, 4) not in equal
    assert fast_discrepancy(least_sequence(3, 4), 3) == 14 and D(3, 4) == 15
    print("the sequence that is printed in [FM78] for k = 3, n = 4 is the"
          " lexicographically least sequence with the symbols 0 and 2"
          " exchanged")
    print("the lexicographically least sequence [FM78] has discrepancy"
          f" D(k, n) for n = 2, 3 and k = 2..8; of the {len(cases)} pairs"
          " with k <= 8, n <= 7 and k^n <= 40000 it has D(k, n) for"
          f" (k, n) = {', '.join(str(c) for c in equal)}; for (3, 4) it"
          " has 14, and D(3, 4) = 15")
    for k in range(3, 31):
        seq = hsb_algorithm_1(k)
        assert seq == least_sequence(k, 2), k
        assert fast_discrepancy(seq, k) == k == D(k, 2), k
    print("the sequence of [HSB04, Algorithm I] is the least sequence of"
          " order 2 and has the largest discrepancy k: ok for k = 3..30")


def check_construction(limit):
    done = []
    for k in (2, 3, 4, 5, 6, 7, 8, 9, 10, 16):
        n = 1
        while k ** n <= limit:
            plus, rest = extremal(k, n)
            seq = plus + rest
            assert is_de_bruijn(seq, k, n), (k, n)
            h = n // 2
            factor = (rest[len(rest) - h:] if h else []) + plus
            assert difference(factor) == D(k, n), (k, n)
            if k ** n <= 20000:
                assert discrepancy(seq, k) == D(k, n), (k, n)
            else:
                assert fast_discrepancy(seq, k) == D(k, n), (k, n)
            done.append((k, n))
            n += 1
    by_k = {}
    for k, n in done:
        by_k.setdefault(k, []).append(n)
    print("Proposition 11: the sequence is de Bruijn and has discrepancy"
          " D(k, n) for")
    for k, ns in by_k.items():
        print(f"  k={k}: n = {ns[0]}..{ns[-1]}")
    print(f"  ({len(done)} pairs, {sum(n >= 2 for k, n in done)} of them"
          " with n >= 2)")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        k, n = int(sys.argv[1]), int(sys.argv[2])
        plus, rest = extremal(k, n)
        seq = plus + rest
        assert is_de_bruijn(seq, k, n)
        digits = "0123456789abcdefghijklmnopqrstuvwxyz"
        print("".join(digits[x] for x in seq) if k <= len(digits)
              else " ".join(str(x) for x in seq))
        print("discrepancy", discrepancy(seq, k), "D(k,n)", D(k, n))
    else:
        check_table()
        check_positive_part()
        check_identity()
        check_all_sequences()
        check_db_max(16)
        check_least()
        check_construction(int(sys.argv[1]) if len(sys.argv) == 2 else 300000)
