#!/usr/bin/env python3
"""Section 4 of the paper: de Bruijn sequences of order 2 with discrepancy 2.

A chain on k symbols is a list of k words, each a permutation of
range(k), such that
  (a) each word starts with the last symbol of the word before it
      (cyclically), and
  (b) every ordered pair of two different symbols is adjacent in exactly
      one of the words.
Read as one cyclic word, a chain is a de Bruijn sequence of order 2 with
discrepancy 2 (Proposition 15). With its last symbol written once more
in front, a chain is a type 1 serially balanced sequence of index 1
[FO56]. This program builds a chain for every k >= 6 as in the proof of
Theorem 2 and checks the claims that Section 6 of the paper lists. It
also builds the paths and the doubling of Tillson's paper [Til80], the
squares of Etzion's paper [Etz91] and the sequences of Sandved's paper
[San60], it tests the sequences that are printed in [FO56] and [Sam57],
and it checks what Section 4.1 and Remark 20 say about them.

  python3 order2_chain.py            checks k = 6..300
  python3 order2_chain.py TOP        checks k = 6..TOP; from TOP = 600 on
                                     also counts the chains for k = 7
                                     (about a minute)
  python3 order2_chain.py print K    prints the chain for K
"""
import sys
from itertools import permutations

from dbcheck import all_de_bruijn, discrepancy, discrepancy_slow, is_de_bruijn

DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"

# The chain for k = 6 is the first one in lexicographic order. It is the
# sequence of Nonyane and Theobald that [Agu07, eq. (7)] prints as
# 0012345502143304152240351132054425310.
SMALL = {
    6: "012345 502143 304152 240351 132054 425310",
    8: "01234567 70213546 60314275 50416372 20536174 43062571 15264073"
       " 32476510",
    9: "012345678 802135476 603142587 704152683 305172864 406185732"
       " 246381075 508436271 165374820",
    10: "0123456789 9021354687 7031425986 6041527938 8051624973"
        " 3061729485 5074369281 1957632084 4096537182 2647583910",
}


def arcs(path):
    return list(zip(path, path[1:]))


def is_chain(paths, k):
    if len(paths) != k:
        return False
    seen = set()
    for i, p in enumerate(paths):
        if sorted(p) != list(range(k)):
            return False
        if p[-1] != paths[(i + 1) % k][0]:
            return False
        for arc in arcs(p):
            if arc in seen:
                return False
            seen.add(arc)
    return len(seen) == k * (k - 1)


# ---- (1) Lemma 18: the cycles C_i on Z_N and infinity; infinity is N ----

def walecki(m):
    """The cycles C_i = (inf, i, i-1, i+1, i-2, i+2, ..., i+(m-1), i-m) and
    the colour (the index of the cycle) of every arc."""
    big = 2 * m
    cycles = []
    for i in range(big):
        c = [big, i]
        for r in range(1, m):
            c += [(i - r) % big, (i + r) % big]
        c.append((i - m) % big)
        assert sorted(c) == list(range(big + 1))
        cycles.append(c)
    colour = {}
    for i, c in enumerate(cycles):
        for arc in zip(c, c[1:] + c[:1]):
            assert arc not in colour
            colour[arc] = i
    assert len(colour) == (big + 1) * big       # every arc exactly once
    return cycles, colour


def check_colours(m, colour):
    """The colour formulas of Lemma 18."""
    big = 2 * m
    for x in range(big):
        assert colour[(big, x)] == x
        assert colour[(x, big)] == (x + m) % big
        for r in range(1, m):
            assert colour[(x, (x + 2 * r) % big)] == (x + r) % big
        for r in range(1, m + 1):
            assert colour[(x, (x + 1 - 2 * r) % big)] == (x - r + 1) % big
        table = {-1: 0, 2: 1, -3: -1, 1: m + 1}
        if m >= 3:
            table.update({5: m + 3, 4: 2})
        if m >= 4:
            table.update({7: m + 4, -7: -3})
        for step, shift in table.items():
            assert colour[(x, (x + step) % big)] == (x + shift) % big


# ---- (2) Lemma 16 and Lemma 17 ----

def chain_from_rainbow_path(cycles, colour, q):
    """q has one arc in each cycle. The chain is q followed by the cycles
    of its arcs, each without that arc, in the reverse order of the arcs.
    Returns the chain and the index of the path of each colour."""
    assert sorted(colour[arc] for arc in arcs(q)) == list(range(len(cycles)))
    chain = [list(q)]
    index = {}
    for x, y in reversed(arcs(q)):
        c = cycles[colour[(x, y)]]
        j = c.index(y)
        path = c[j:] + c[:j]
        assert path[0] == y and path[-1] == x
        index[colour[(x, y)]] = len(chain)
        chain.append(path)
    return chain, index


def lift(chain, i0, path, new):
    """Lemma 17: the chain on one more symbol. path ends where chain[i0]
    ends and has one arc in every other member of the chain."""
    k = len(chain)
    assert sorted(path) == sorted(chain[0]) and path[-1] == chain[i0][-1]
    where = {}
    for i, p in enumerate(chain):
        for arc in arcs(p):
            where[arc] = i
    owner = [where[arc] for arc in arcs(path)]
    assert sorted(owner) == [i for i in range(k) if i != i0]
    out = []
    for i, p in enumerate(chain):
        if i == i0:
            out.append(p + [new])
            out.append([new] + list(path))
        else:
            x, y = arcs(path)[owner.index(i)]
            j = p.index(x)
            assert p[j + 1] == y
            out.append(p[:j + 1] + [new] + p[j + 1:])
    return out


# ---- (3) Section 4.4: k = 2m + 1, m odd, m >= 3 ----

def path_q(m):
    big = 2 * m
    v = []
    for j in range(m):
        v += [(4 * j) % big, (4 * j + 5) % big]      # steps +5, -1 in turn
    assert sorted(v) == list(range(big))
    assert (v[0], v[1]) == (0, 5 % big)
    assert (v[m], v[m + 1]) == (3, 2) and v[big - 1] == 1
    return [0] + v[m + 1:] + v[1:m + 1] + [big]      # 0, 2..1, 5..3, inf


def chain_3_mod_4(m):
    assert m % 2 == 1 and m >= 3
    cycles, colour = walecki(m)
    check_colours(m, colour)
    q = path_q(m)
    chain, index = chain_from_rainbow_path(cycles, colour, q)
    return chain, index, colour


# ---- (4) Section 4.5: k = 2m + 2 and k = 2m + 3, m odd, m >= 5 ----

def chain_0_mod_4(m):
    assert m % 2 == 1 and m >= 5
    big = 2 * m
    chain, index, colour = chain_3_mod_4(m)
    q = chain[0]
    q3 = [(x + 3) % big if x != big else big for x in q]
    assert not set(arcs(q)) & set(arcs(q3))
    assert sorted(colour[arc] for arc in arcs(q3)) == list(range(big))
    lifted = lift(chain, 0, q3, big + 1)
    index = {c: i + 1 for c, i in index.items()}     # q a, a q3, then the rest
    return lifted, index, colour, q, q3


def path_r(m):
    big = 2 * m
    u = []
    for j in range(m):
        u += [(1 + 4 * j) % big, (8 + 4 * j) % big]  # steps +7, -3 in turn
    assert sorted(u) == list(range(big))
    assert (u[0], u[1], u[2]) == (1, 8 % big, 5)
    assert (u[m], u[m + 1]) == (6, 3) and u[big - 1] == 4
    return [big] + u[m + 1:] + u[2:m + 1] + [u[1], u[0]]   # inf,3..4,5..6,8,1


def chain_1_mod_4(m):
    big = 2 * m
    chain, index, colour, q, q3 = chain_0_mod_4(m)
    r = path_r(m)
    assert sorted(colour[arc] for arc in arcs(r)) == list(range(big))
    assert colour[(big, 3)] == 3 and r[:2] == [big, 3] and r[-1] == 1
    assert not set(arcs(r)) & (set(arcs(q)) | set(arcs(q3)))
    assert chain[index[3]][-1] == 1
    path = [big, big + 1] + r[1:]                    # inf -> a -> 3 ...
    return lift(chain, index[3], path, big + 2)


def check_successors(m):
    """Section 4.5, m odd, m >= 5: the successor of every symbol in Q, Q'
    and R as the text prints it, and the differences of the steps of two
    of the paths at one symbol."""
    assert m % 2 == 1 and m >= 5
    big = 2 * m
    q = path_q(m)
    q3 = [(x + 3) % big if x != big else big for x in q]
    r = path_r(m)
    # The step of every symbol as an integer, as the text prints it.
    # None: the successor is infinity. R ends in 1.
    step_q = {x: 5 if x % 2 == 0 else -1 for x in range(big)}
    step_q.update({0: 2, 1: 4, 3: None})
    step_q3 = {x: 5 if x % 2 == 1 else -1 for x in range(big)}
    step_q3.update({3: 2, 4: 4, 6: None})
    step_r = {x: 7 if x % 2 == 1 else -3 for x in range(big)}
    step_r.update({4: 1, 6: 2, 8: -7})
    del step_r[1]

    def successors(step):
        return {x: big if s is None else (x + s) % big
                for x, s in step.items()}

    assert dict(arcs(q)) == successors(step_q)
    assert dict(arcs(q3)) == successors(step_q3)
    assert dict(arcs(r)) == {big: 3, **successors(step_r)}

    def differences(s, t):
        return {abs(s[x] - t[x]) for x in s
                if x in t and s[x] is not None and t[x] is not None}

    first = differences(step_q, step_q3)
    second = differences(step_r, step_q) | differences(step_r, step_q3)
    assert first == {6, 3, 1}
    assert second == {8, 2, 5, 4, 3, 12, 6}
    assert all(d % big for d in first | second)


# ---- (5) Lemma 19: k = 2h, h odd ----

def double(chain):
    h = len(chain)
    assert h % 2 == 1
    name = {p[0]: i for i, p in enumerate(chain)}
    d = [[name[x] for x in p] for p in chain]
    for i, p in enumerate(d):
        assert p[0] == i and p[-1] == (i + 1) % h

    def a(i):
        return i % h

    def b(i):
        return h + i % h

    long_path = [[a(x) for x in d[i]] + [b(x) for x in d[(i + 3) % h]]
                 for i in range(h)]
    zigzag = []
    for j in range(h):
        p = []
        for t in range(h):
            p += [b(j + t), a(j + 2 * t)]
        zigzag.append(p)
    out = []
    for s in range(h):
        out.append(long_path[(2 * s) % h])
        out.append(zigzag[(2 * s + 4) % h])
    return out


# ---- (6) Remark 20: the paths of Tillson's paper [Til80] ----

def williams_row(n, r):
    """The row of Williams' row complete latin square of order n that
    starts with r, as in [Til80]: the first row is 0, 1, -1, 2, -2, ..."""
    first = [c // 2 if c % 2 == 0 else -((c - 1) // 2)
             for c in range(1, n + 1)]
    return [(r + x) % n for x in first]


def tillson_path(t):
    """The path of [Til80, Proposition 2] for n = 4t + 2: the arcs
    x -> x + 2t - 1 without four of them and with four others. The new
    symbol of [Til80] is the number n here, and the path starts in it."""
    n = 4 * t + 2
    succ = {x: (x + 2 * t - 1) % n for x in range(n)}
    for x in ((3 * t + 3) % n, 2, t + 3, 2 * t + 3):
        del succ[x]
    succ.update({n: 0, (3 * t + 3) % n: 3 * t + 2, 2 * t + 3: 2 * t + 1,
                 t + 3: t})
    path = [n]
    while path[-1] in succ and len(path) <= n:
        path.append(succ[path[-1]])
    return path


def chain_from_tillson(n, path):
    """The cycles of [Til80] are the rows of Williams' square with the new
    symbol in front. The reflection x -> -x maps the row that starts with
    r onto C_(-r). So the mirror image of the path must have one arc in
    each C_i, and Lemma 16 gives a chain."""
    cycles, colour = walecki(n // 2)
    for r in range(n):
        assert [n] + [-x % n for x in williams_row(n, r)] == cycles[-r % n]
    q = [x if x == n else -x % n for x in path]
    assert sorted(q) == list(range(n + 1))
    chain = chain_from_rainbow_path(cycles, colour, q)[0]
    assert is_chain(chain, n + 1)
    return chain


def tillson_double(paths):
    """The 2h - 1 Hamiltonian cycles on 2h vertices of [Til80,
    Proposition 4], from h paths that decompose the complete directed
    graph on range(h), h odd. The copy of x is h + x. First kind: a path,
    the arc to the copy of its last vertex, the copy of the path in the
    reverse direction, the arc back. Second kind: the arcs between x and
    the copy of y, x != y, in h - 1 cycles; the arcs x -> copy of x + d
    and copy of y -> y - d - 1 form one cycle, which is also read
    backwards, for d = 1, 3, ..., h - 2."""
    h = len(paths)
    first = [list(p) + [h + x for x in reversed(p)] for p in paths]
    second = []
    for d in range(1, h, 2):
        cycle = []
        for i in range(h):
            cycle += [-i % h, h + (d - i) % h]
        second += [cycle, cycle[::-1]]
    return first, second


def check_tillson_double(paths):
    """Remark 20: remove a vertex v from the cycles. A path of the second
    kind begins and ends on the other side, not in the twin of v, and no
    path of the first kind begins there. So the paths cannot be ordered
    as a chain; indeed the map from the first to the last vertex of a
    path is not one cycle."""
    h = len(paths)
    n = 2 * h
    first, second = tillson_double(paths)
    assert len(first) == h and len(second) == h - 1
    seen = set()
    for cycle in first + second:
        assert sorted(cycle) == list(range(n))
        seen.update(zip(cycle, cycle[1:] + cycle[:1]))
    assert len(seen) == n * (n - 1)         # every arc exactly once
    for v in range(n):
        def cut(cycle):
            i = cycle.index(v)
            return cycle[i + 1:] + cycle[:i]

        twin = (v + h) % n
        far = {x for x in range(n) if (x < h) != (v < h) and x != twin}
        for cycle in second:
            p = cut(cycle)
            assert p[0] in far and p[-1] in far
        for cycle in first:
            assert cut(cycle)[0] not in far
        last = {cut(c)[0]: cut(c)[-1] for c in first + second}
        assert sorted(last) == sorted(last.values())
        x, length = last[cut(first[0])[0]], 1
        while x != cut(first[0])[0]:
            x, length = last[x], length + 1
        assert length < n - 1               # a chain needs one cycle


_made = {}


def chain(k):
    if k in _made:
        return _made[k]
    if k in SMALL:
        c = [[DIGITS.index(ch) for ch in word] for word in SMALL[k].split()]
    elif k % 4 == 3 and k >= 7:
        c = chain_3_mod_4((k - 1) // 2)[0]
    elif k % 4 == 0 and k >= 12:
        c = chain_0_mod_4((k - 2) // 2)[0]
    elif k % 4 == 1 and k >= 13:
        c = chain_1_mod_4((k - 3) // 2)
    elif k % 4 == 2 and k >= 14:
        c = double(chain(k // 2))
    else:
        raise ValueError(f"the construction is for k >= 6, not for k = {k}")
    assert is_chain(c, k), k
    _made[k] = c
    return c


def count_chains(k):
    """The number of chains on k symbols whose first word is 01...(k-1)."""
    used = [[False] * k for _ in range(k)]
    for i in range(k - 1):
        used[i][i + 1] = True
    count = 0

    def word(index, path, seen):
        nonlocal count
        if len(path) == k:
            if index == k - 1:
                count += path[-1] == 0
            else:
                start = path[-1]
                fresh = [False] * k
                fresh[start] = True
                word(index + 1, [start], fresh)
            return
        u = path[-1]
        for v in range(k):
            if not seen[v] and not used[u][v]:
                used[u][v] = seen[v] = True
                path.append(v)
                word(index, path, seen)
                path.pop()
                used[u][v] = seen[v] = False

    start = [False] * k
    start[k - 1] = True
    word(1, [k - 1], start)
    return count


# ---- (7) Remark 20: the squares of Etzion's paper [Etz91] ----

# The squares of [Etz91, Example 2 and Example 4] as they are printed.
ETZION_11 = """9 10 1 2 3 4 5 * 6 7 8
4 6 8 10 * 1 3 5 7 9 2
10 2 5 8 3 6 9 1 4 * 7
5 9 * 2 6 10 3 7 4 8 1
8 2 7 1 6 5 10 4 9 3 *
1 7 2 8 * 3 9 4 10 5 6
6 2 * 9 5 1 8 4 7 3 10
2 10 7 * 4 1 9 6 3 8 5
7 5 3 1 * 10 8 6 4 2 9
3 2 1 10 9 8 7 6 * 5 4
* 8 9 7 10 6 1 5 2 4 3"""
ETZION_7 = """3 * 4 5 6 1 2
1 3 5 2 4 6 *
6 2 * 5 1 4 3
5 * 2 6 3 4 1
2 5 3 1 * 6 4
4 * 3 2 1 6 5
* 1 5 4 2 3 6"""


def etzion_cycles(p):
    """The shifted multiplication table modulo the prime p with the new
    symbol in front [Etz91, pp. 261 and 263]. Row i is i*j mod p for
    j = (p+1)/2, ..., p-1, 1, ..., (p-1)/2. The new symbol, the * of the
    paper, is 0 here. Each row is read as a cycle. Returns the rows and
    the row of every arc."""
    half = (p - 1) // 2
    cols = list(range(half + 1, p)) + list(range(1, half + 1))
    rows = [[0] + [i * j % p for j in cols] for i in range(1, p)]
    colour = {}
    for i, row in enumerate(rows):
        for arc in zip(row, row[1:] + row[:1]):
            assert arc not in colour
            colour[arc] = i
    return rows, colour


def etzion_pattern_1(p):
    """The shifts-pattern of [Etz91, Theorem 1] for a prime p = 3 (mod 4):
    Williams' zigzag plus 1 - (p+1)/4, with the residues modulo p - 1
    taken from 1 to p - 1."""
    return [((i // 2 if i % 2 == 0 else -(i // 2)) - (p + 1) // 4) % (p - 1)
            + 1 for i in range(1, p)]


def etzion_procedure_a(p):
    """Procedure A of [Etz91]: y_1 = 2, y_2, ..., with the residues
    modulo p taken from 1 to p, up to the value at which it stops."""
    stop = (p + 1) // 2 if p % 4 == 1 else (p + 3) // 2
    y = [2]
    while y[-1] != stop and len(y) < p:
        last = y[-1]
        if 2 * last < p:
            y.append(2 * last)
        else:
            y.append((2 * last + (1 if last % 2 == 0 else -3)) % p + 1)
    return y


def etzion_pattern_2(p):
    """The shifts-pattern of [Etz91, Theorem 2]: the sequence y_i - 1 of
    Procedure A, rotated so that its last and its first element have
    the sum p. Returns None if the procedure does not run through
    2, ..., p."""
    y = etzion_procedure_a(p)
    if sorted(y) != list(range(2, p + 1)):
        return None
    x = [v - 1 for v in y]
    start = [i for i in range(p - 1) if x[i - 1] + x[i] == p]
    assert len(start) == 1, (p, start)
    return x[start[0]:] + x[:start[0]]


def chain_from_etzion(p, pattern):
    """The Cutting Method of [Etz91, p. 261]: the path that consists of
    the new symbol and the pattern has one arc in each row, every row is
    cut at its arc, and the path is one more row. This is the device of
    Lemma 16, which also gives the order of a chain."""
    rows, colour = etzion_cycles(p)
    chain = chain_from_rainbow_path(rows, colour, [0] + pattern)[0]
    assert is_chain(chain, p)
    return chain


def check_etzion(top):
    """The squares of [Etz91, Construction E] with the patterns of its
    Theorems 1 and 2 can be ordered as chains. The squares for p = 11
    and p = 7 are compared with the printed ones; the pattern for p = 7
    is the one of [Etz91, Example 4]."""
    def rows(chain):
        return sorted(" ".join("*" if s == 0 else str(s) for s in row)
                      for row in chain)
    assert etzion_pattern_1(11) == [8, 9, 7, 10, 6, 1, 5, 2, 4, 3]
    # For p = 3 the path of Theorem 1 has both arcs in one row, and for
    # p = 5 no rotation of the pattern of Theorem 2 has the sum 5 at
    # its ends: [Etz91] is used for p >= 7 only.
    colour = etzion_cycles(3)[1]
    assert etzion_pattern_1(3) == [2, 1]
    assert colour[0, 2] == colour[2, 1]
    x = [y - 1 for y in etzion_procedure_a(5)]
    assert sorted(x) == [1, 2, 3, 4]
    assert all(x[i - 1] + x[i] != 5 for i in range(4))
    assert rows(chain_from_etzion(11, etzion_pattern_1(11))) == \
        sorted(ETZION_11.split("\n"))
    assert rows(chain_from_etzion(7, [1, 5, 4, 2, 3, 6])) == \
        sorted(ETZION_7.split("\n"))
    primes = [p for p in range(7, top + 1)
              if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    first = [p for p in primes if p % 4 == 3]
    for p in first:
        chain_from_etzion(p, etzion_pattern_1(p))
    second = [(p, x) for p in primes if (x := etzion_pattern_2(p))]
    for p, x in second:
        chain_from_etzion(p, x)
    print("Remark 20: the squares of [Etz91] for p = 11 and p = 7 equal"
          " the printed ones"
          + (f"; the squares of [Etz91, Theorem 1] are chains for the"
             f" {len(first)} primes p = 3 (mod 4) from {first[0]} to"
             f" {first[-1]}" if first else "")
          + ("; those of [Etz91, Theorem 2] for p = "
             + ", ".join(str(p) for p, x in second) if second else ""))


# ---- (8) Section 4.1: the sequences of [FO56], [Sam57] and [San60] ----

# The type 1 sequence for six letters that is printed in [FO56, p. 495],
# without its first letter and with 0, ..., 5 for A, ..., F.
FO56 = "012345 524031 105432 204153 350214 425130"

# The type 1 sequences of index 1 that are printed in [Sam57, Table 3],
# for 6, 7, 7, 8, 9, 10 and 11 letters, in the order of their rows.
SAM57 = (
    "AFBECD DFCEAB BACFDE EBFADC CBDAEF FEDBCA",
    "AGBDEFC CABFDGE EBACDFG GFEADCB BGCFAED DBCEGAF FBECGDA",
    "AGFEDCB BAFDGEC CAEBFGD DFACGBE EGADBCF FCDEABG GCEFBDA",
    "AHBGCFDE ECGDFHAB BACHDGEF FBEGADHC CBDAEHFG GBHEAFCD DCEBFAGH"
    " HGFEDBCA",
    "AIEDFCHGB BGFHDEIAC CIFEGHBAD DHFGIBCAE EHIGCBDAF FIHCDBEAG"
    " GDICEBFAH HEFDCGABI IDGECFBHA",
    "AJBICHDGEF FJCIDHEGAB BACJDIEHFG GDBJEIAFHC CBDAEJFIGH HJGIFBECAD"
    " DCEBFAGJHI IBCDJAHGFE EDFCGBHAIJ JIHBGCFDEA",
    "AKEGFDHCJIB BIGDJFHEKAC CKGHIEFJBAD DIHFGJKBCAE EJHGKICBDAF"
    " FIKHJCDBEAG GIJDKCEBFAH HKJEDCFBGAI IFKDECGBHAJ JGEHDFCIABK"
    " KFEIDGCHBJA",
)
# The fourteen blocks of the example in [Sam57, Section 8]: seven that
# take the letters A-G and H-N in turn, and seven that consist of a
# block on H-N and a block on A-G.
SAM57_14 = ("AHBICJDKELFMGN BJCKDLEMFNGHAI CLDMENFHGIAJBK DNEHFIGJAKBLCM"
            " EIFJGKALBMCNDH FKGLAMBNCHDIEJ GMANBHCIDJEKFL"
            " NLJIKMHEDBGACF IHLNMKJFEBCDAG KNJHMILGECBDFA MLIJKHNADEFCGB"
            " HKLMJNIBAEGFDC JLHIMNKCEABFGD LKINHJMDGCAFBE")


def check_printed():
    """The printed sequences of [FO56] and [Sam57] are chains. The blocks
    of the example for 14 letters are joined at their ends first."""
    assert is_chain([[int(c) for c in w] for w in FO56.split()], 6)
    sizes = []
    for text in SAM57:
        blocks = [[ord(c) - 65 for c in w] for w in text.split()]
        assert is_chain(blocks, len(blocks)), text
        sizes.append(len(blocks))
    first = {w[0]: [ord(c) - 65 for c in w] for w in SAM57_14.split()}
    chain = [first["A"]]
    while len(chain) < 14:
        chain.append(first[chr(65 + chain[-1][-1])])
    assert is_chain(chain, 14)
    print("Section 4.1: the sequence for six letters of [FO56, p. 495] is"
          " a chain; so are the sequences of [Sam57, Table 3] for "
          + ", ".join(str(n) for n in sizes) + " letters, and the blocks of"
          " [Sam57, Section 8] for 14 letters, joined at their ends")


def sandved(r):
    """The chain on 4r + 2 symbols of Sandved [San60, Section 2]. The
    symbols are the residues a modulo h = 2r + 1 and, for the starred
    residue a*, the numbers h + a. The square has the rows y and the
    columns x from 1 to 4r + 2. Rule (1) puts residues without a star
    on some lines of the upper half, rule (2) fills the rest of the
    upper half with starred residues, and rule (3) reflects the upper
    half with the stars exchanged. The rows are linked by their ends."""
    h = 2 * r + 1
    k = 2 * h
    plain = {}
    for y in range(1, h + 1):
        plain[y, y] = 0
        for j in range(1, r + 1):
            small, big = (j, h - j) if y % 2 else (h - j, j)
            if y - 2 * j >= 1:
                plain[y - 2 * j, y] = small     # the line x = y - 2j
            plain[y + 2 * j, y] = big           # the line x = y + 2j
            if 2 * j + 1 - y >= 1:
                plain[2 * j + 1 - y, y] = small  # the line x + y = 2j + 1
    rows = [[plain[x, y] if (x, y) in plain
             else h + (plain[k + 1 - x, y] + 1) % h
             for x in range(1, k + 1)] for y in range(1, h + 1)]
    rows += [[(s + h) % k for s in rows[k - y]] for y in range(h + 1, k + 1)]
    first = {row[0]: row for row in rows}
    chain = [first[0]]
    while len(chain) < k:
        chain.append(first[chain[-1][-1]])
    return rows, chain


def check_sandved(top):
    """The construction of [San60] gives a chain for every k = 4r + 2 up
    to top. For r = 4 five rows are compared with the square that is
    printed in the paper (p. 47)."""
    rows = sandved(4)[0]
    printed = {1: "0 1 8 2 7 3 6 4 5 6* 5* 7* 4* 8* 3* 0* 2* 1*",
               2: "8 0 7 1 6 2 5 3 5* 4 4* 6* 3* 7* 2* 8* 1* 0*",
               9: "4 6* 3 7* 2 8* 1 0* 0 1* 8 2* 7 3* 6 4* 5 5*",
               10: "4* 6 3* 7 2* 8 1* 0 0* 1 8* 2 7* 3 6* 4 5* 5",
               18: "0* 1* 8* 2* 7* 3* 6* 4* 5* 6 5 7 4 8 3 0 2 1"}
    for y, want in printed.items():
        row = " ".join(str(s) if s < 9 else f"{s - 9}*" for s in rows[y - 1])
        assert row == want, y
    sizes = []
    for r in range(1, (top - 2) // 4 + 1):
        assert is_chain(sandved(r)[1], 4 * r + 2), r
        sizes.append(4 * r + 2)
    print("Section 4.1: five rows of the square of [San60] for k = 18 equal"
          " the printed ones"
          + (f"; the construction gives a chain for the {len(sizes)} values"
             f" k = 2 (mod 4) from 6 to {sizes[-1]}" if sizes else ""))


def discrepancy_two(k):
    """Every k-ary de Bruijn sequence of order 2 with discrepancy 2, as
    the rotation that starts with 00. The search gives up a prefix as
    soon as the running difference of two symbols has a range above 2."""
    used = [[False] * k for _ in range(k)]
    used[0][0] = True
    seq = [0, 0]
    found = []

    def small(v):
        for c in range(k):
            if c != v:
                h = low = high = 0
                for x in seq:
                    h += (x == v) - (x == c)
                    low, high = min(low, h), max(high, h)
                if high - low > 2:
                    return False
        return True

    def extend():
        if len(seq) == k * k:
            if not used[seq[-1]][0] and discrepancy(seq, k) == 2:
                found.append(tuple(seq))
            return
        u = seq[-1]
        for v in range(k):
            if not used[u][v]:
                used[u][v] = True
                seq.append(v)
                if small(v):
                    extend()
                seq.pop()
                used[u][v] = False

    extend()
    return found


def from_00(seq):
    """The rotation of a de Bruijn sequence of order 2 that starts with
    00."""
    n = len(seq)
    i = next(i for i in range(n) if seq[i] == 0 == seq[(i + 1) % n])
    return tuple(seq[i:] + seq[:i])


def check_five():
    """The 240 sequences of discrepancy 2 for k = 5 are the 120 renamings
    of one sequence and the 120 renamings of its reversal."""
    five = [int(ch) for ch in "0011234402133204103142243"]
    assert is_de_bruijn(five, 5, 2) and discrepancy(five, 5) == 2
    found = set(discrepancy_two(5))
    assert len(found) == 240
    forward, backward = set(), set()
    for rename in permutations(range(5)):
        forward.add(from_00([rename[x] for x in five]))
        backward.add(from_00([rename[x] for x in reversed(five)]))
    assert len(forward) == len(backward) == 120
    assert not forward & backward and forward | backward == found
    print("k=5, n=2: 0011234402133204103142243 has discrepancy 2; a search"
          " finds 240 such sequences: its 120 renamings and the 120"
          " renamings of its reversal")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "print":
        k = int(sys.argv[2])
        for p in chain(k):
            print(" ".join(str(x) for x in p) if k > 36
                  else "".join(DIGITS[x] for x in p))
        sys.exit(0)
    top = int(sys.argv[1]) if len(sys.argv) == 2 else 300
    for k in range(6, top + 1):
        chain(k)
    print(f"k = 6..{top}: the construction gives a chain for every k")
    direct = min(top, 48)
    slow = min(top, 24)
    for k in range(6, direct + 1):
        seq = [x for p in chain(k) for x in p]
        assert is_de_bruijn(seq, k, 2), k
        assert discrepancy(seq, k) == 2, k
        if k <= slow:
            assert discrepancy_slow(seq, k) == 2, k
    print(f"k = 6..{direct}: the cyclic word is a de Bruijn sequence of"
          " order 2 with discrepancy 2 by the linear scan;"
          f" k = 6..{slow}: also from the definition")
    for m in range(2, 61):
        check_colours(m, walecki(m)[1])
    print("colour formulas of the cycles C_i: ok for m = 2..60")
    for m in range(5, 61, 2):
        check_successors(m)
    q = path_q(3)
    q3 = [(x + 3) % 6 if x != 6 else 6 for x in q]
    assert set(arcs(q)) & set(arcs(q3)) == {(2, 1), (5, 4)}
    print("successors in Q, Q' and R and the differences of the steps:"
          " ok for odd m = 5..59; for m = 3 the paths Q and Q' share"
          " two arcs")
    assert "".join(SMALL[6].split()) == \
        "0012345502143304152240351132054425310"[1:]
    wanted = [(2, 1), (3, 0), (4, 0), (5, 0), (6, 324)]
    if top >= 600:
        wanted.append((7, 175588))          # the number in [Agu07]
    for k, want in wanted:
        count = count_chains(k)
        assert count == want, (k, count)
        print(f"chains on {k} symbols with first word 01..{k - 1}:"
              f" {count}")
    for k in (3, 4):
        least = min(discrepancy(s, k) for s in all_de_bruijn(k, 2))
        assert least == 3, (k, least)
        print(f"least discrepancy over all sequences, k={k}, n=2: {least}")
    sizes = []
    for t in range(1, (top - 3) // 4 + 1):
        chain_from_tillson(4 * t + 2, tillson_path(t))
        sizes.append(4 * t + 3)
    chain_from_tillson(8, [8, 0, 3, 1, 6, 2, 4, 7, 5])
    print("Remark 20: the path of [Til80, Fig. 1] gives a chain for k = 9"
          + (", and the path of [Til80, Proposition 2] for k = 7, 11, ...,"
             f" {sizes[-1]}" if sizes else ""))
    for h in (7, 9, 11, 13, 15, 19):
        check_tillson_double(chain(h))
    for t in (1, 2, 3, 4):
        check_tillson_double(chain_from_tillson(4 * t + 2, tillson_path(t)))
    print("Remark 20: after the doubling of [Til80, Proposition 4] and the"
          " removal of any vertex the paths cannot be ordered as a chain:"
          " ok for h = 7, 11, 15, 19 from the paths of [Til80], and from"
          " the chains above for h = 7, 9, 11, 13, 15, 19")
    check_etzion(top)
    check_printed()
    check_sandved(top)
    check_five()
