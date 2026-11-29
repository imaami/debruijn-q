#!/usr/bin/env python3
"""Section 5 of the paper: uniformly random spanning in-trees of the de
Bruijn graph.

G_j has the words of length j over range(k) as vertices (numbers below
k^j, first symbol most significant) and the words of length j + 1 as
edges: the edge e goes from e // k to e % k^j. G_j is the line graph of
G_(j-1). A spanning in-tree of G_j with the root r is a list out with
out[v] = the last symbol of the tree edge that leaves v (out[r] is None).

  python3 uniform_tree.py            runs every check below
"""
import random
import sys
from fractions import Fraction
from itertools import permutations, product
from math import factorial

from dbcheck import all_de_bruijn, is_de_bruijn

OMEGA = -1


# ---- the map sigma of Bidkhori and Kishore ----

def sigma_plain(k, nv, lists):
    """The definition, step by step. lists[v] has k entries: a symbol x
    stands for the edge v * k + x of G_(j-1); the list of the root of the
    tree ends with OMEGA. Returns the tree of the line graph and its
    root."""
    ne = nv * k
    lists = [list(entries) for entries in lists]
    copies = [0] * ne
    for v, entries in enumerate(lists):
        for x in entries:
            if x != OMEGA:
                copies[v * k + x] += 1
    taken = [False] * ne
    out = [None] * ne
    while True:
        f = min(e for e in range(ne) if not taken[e] and not copies[e])
        taken[f] = True
        v = f % nv                          # the target of f
        x = lists[v].pop(0)
        if x == OMEGA:
            return out, f
        out[f] = x
        copies[v * k + x] -= 1


def sigma(k, nv, lists, sink=None):
    """The same map in O(nv * k) operations (Lemma 23): a pointer that
    never moves down and one pending edge. If sink is an edge, the end
    of this edge is moved to a new vertex whose list is (OMEGA), as in
    Lemma 22; then no list has an OMEGA, and the edge sink is the root."""
    ne = nv * k
    state = [0] * ne                        # copies left; -1 once taken
    for v, entries in enumerate(lists):
        for x in entries:
            if x != OMEGA:
                state[v * k + x] += 1
    head = [0] * nv
    out = [None] * ne
    p = 0
    pending = None
    while True:
        if pending is not None:
            f, pending = pending, None
        else:
            while state[p]:
                p += 1
            f = p
            p += 1
        state[f] = -1
        if f == sink:
            return out, f
        v = f % nv
        x = lists[v][head[v]]
        head[v] += 1
        if x == OMEGA:
            return out, f
        out[f] = x
        g = v * k + x
        state[g] -= 1
        if state[g] == 0 and g < p:
            pending = g


def sigma_graph_plain(edges, lists):
    """The definition of sigma for any directed graph: edges[e] is the
    pair (start, end) of the edge e, and the edges are ordered by their
    numbers. lists[v] has the numbers of edges out of v and, at the end
    of the list of the root, OMEGA."""
    lists = [list(entries) for entries in lists]
    copies = [0] * len(edges)
    for entries in lists:
        for g in entries:
            if g != OMEGA:
                copies[g] += 1
    taken = [False] * len(edges)
    out = [None] * len(edges)
    while True:
        f = min(e for e in range(len(edges))
                if not taken[e] and not copies[e])
        taken[f] = True
        g = lists[edges[f][1]].pop(0)
        if g == OMEGA:
            return out, f
        out[f] = g
        copies[g] -= 1


def sigma_graph(edges, lists):
    """The same map as in the proof of Lemma 23. The computation uses
    the numbers of copies, the positions in the lists, the pointer p and
    the entry removed by the step before. The list taken is used only to
    test the statements (i) and (ii) of the proof before every step."""
    copies = [0] * len(edges)
    for entries in lists:
        for g in entries:
            if g != OMEGA:
                copies[g] += 1
    head = [0] * len(lists)
    out = [None] * len(edges)
    taken = [False] * len(edges)
    p = 0
    removed = None
    while True:
        assert not any(taken[p:])                                   # (i)
        assert all(taken[e] or copies[e] or e == removed
                   for e in range(p))                               # (ii)
        if removed is not None and removed < p and not copies[removed]:
            f = removed
        else:
            while copies[p]:
                p += 1
            f = p
            p += 1
        taken[f] = True
        v = edges[f][1]
        g = lists[v][head[v]]
        head[v] += 1
        if g == OMEGA:
            return out, f
        out[f] = g
        copies[g] -= 1
        removed = g


def is_in_tree(k, out, root):
    nv = len(out)
    if out[root] is not None:
        return False
    for start in range(nv):
        v = start
        for _ in range(nv):
            if v == root:
                break
            v = (v * k + out[v]) % nv
        if v != root:
            return False
    return True


# ---- the tower with a given root (Lemma 22, Theorem 3) ----

def free_symbols(k, m):
    return k ** m - m - 1


def tower_root(k, word, symbols):
    """The tree of G_m with the root word, a list of m symbols, from
    k^m - m - 1 symbols (Theorem 3). The root of the tree of G_j is the
    prefix of length j of word. It is an edge of G_(j-1) from the old
    root to target; its end is moved to a new vertex, so target has one
    free entry less, and the list of the old root ends with this edge."""
    it = iter(symbols)
    out = [None]                            # the tree of the one vertex G_0
    nv = 1
    edge = 0
    for x in word:
        edge = edge * k + x
        source, target = edge // k, edge % nv
        lists = []
        for v in range(nv):
            free = [next(it) for _ in range(k - 1 - (v == target))]
            lists.append(free + [x if v == source else out[v]])
        out, root = sigma(k, nv, lists, sink=edge)
        assert root == edge
        nv *= k
    assert next(it, None) is None
    return out


def tower(k, m, symbols):
    """The tree of G_m with the root 0 from k^m - m - 1 symbols, as in
    the first two versions of the paper: the last free entry of the list
    of the root is the loop. It is tower_root for the word 0^m."""
    it = iter(symbols)
    out = [None]                            # the tree of the one vertex G_0
    nv = 1
    for _ in range(m):
        lists = []
        for v in range(nv):
            if v:
                lists.append([next(it) for _ in range(k - 1)] + [out[v]])
            else:
                lists.append([next(it) for _ in range(k - 2)] + [0, OMEGA])
        out, root = sigma(k, nv, lists)
        assert root == 0
        nv *= k
    assert next(it, None) is None
    return out


def tower_any_root(k, m, symbols):
    """The tree of G_m and its root from k^m - 1 symbols: the map sigma
    of Theorem 21 itself, with k - 1 free entries at every vertex."""
    it = iter(symbols)
    out = [None]
    root = 0
    nv = 1
    for _ in range(m):
        lists = [[next(it) for _ in range(k - 1)]
                 + [OMEGA if v == root else out[v]] for v in range(nv)]
        out, root = sigma(k, nv, lists)
        nv *= k
    assert next(it, None) is None
    return out, root


# ---- the inverse of the tower (after the proof of Theorem 3) ----

def sigma_inverse(k, nv, out, root):
    """The lists from which sigma, with the end of the edge root moved
    to a new vertex, makes the tree out of the line graph. The smallest
    edge to which no other edge points any more is removed, and the entry
    that it had taken goes to the end of the list of the vertex where it
    ends. The pointer is the one of Lemma 23, so the cost is linear."""
    ne = nv * k
    children = [0] * ne
    for f, x in enumerate(out):
        if f != root:
            children[(f % nv) * k + x] += 1
    lists = [[] for _ in range(nv)]
    p = 0
    pending = None
    for _ in range(ne - 1):
        if pending is not None:
            f, pending = pending, None
        else:
            while children[p]:
                p += 1
            f = p
            p += 1
        assert f != root
        v = f % nv
        lists[v].append(out[f])
        g = v * k + out[f]
        children[g] -= 1
        if children[g] == 0 and g < p:
            pending = g
    return lists


def tower_root_inverse(k, out):
    """The root word and the symbols from which tower_root makes the
    tree out."""
    nv = len(out)
    root = out.index(None)
    word = []
    blocks = []
    while nv > 1:
        nv //= k
        lists = sigma_inverse(k, nv, out, root)
        source = root // k
        assert lists[source][-1] == root % k
        assert all(len(entries) == k - (v == root % nv)
                   for v, entries in enumerate(lists))
        word.append(root % k)
        blocks.append([x for entries in lists for x in entries[:-1]])
        out = [None if v == source else entries[-1]
               for v, entries in enumerate(lists)]
        root = source
    return word[::-1], [x for block in reversed(blocks) for x in block]


# ---- the map in Orlin's proof of the count (Section 5.1) ----

def orlin_lift(k, nv, out, e, symbols):
    """[Orl78, Proposition 3 and Section 4, Case 3] read as a map. The
    vertices of the line graph that are edges of G_(j-1) with the same
    end are merged, except the edge e, and the tree out with the edge e
    is a tree of the merged graph. Then one edge after the other is
    split off its group, and each split takes one symbol q: if the exit
    q leads to the rest a of the group, a keeps the old exit p and the
    edge b that is split off gets q; otherwise a gets q and b gets p."""
    ne = nv * k
    root = ne                               # the group of the edge e
    group = [f % nv for f in range(ne)]
    group[e] = root
    head = list(range(nv)) + [None] * (ne + 1 - nv)
    exit_ = list(out) + [None] * (ne + 1 - nv)
    exit_[e // k] = e % k                   # the old root leaves by e
    fresh = nv
    it = iter(symbols)
    for v in range(nv):
        a = v
        for f in [f for f in range(v, ne, nv) if f != e][:-1]:
            b, fresh = fresh, fresh + 1
            head[b] = v
            group[f] = b
            p = exit_[a]
            q = next(it)
            g = group[v * k + q]
            while g != a and g != b and g != root:
                g = group[head[g] * k + exit_[g]]
            exit_[a], exit_[b] = (p, q) if g == a else (q, p)
    return [None if f == e else exit_[group[f]] for f in range(ne)]


def orlin_tower(k, word, symbols):
    """orlin_lift along the graphs G_j, with the same input as
    tower_root."""
    it = iter(symbols)
    out = [None]
    nv = 1
    edge = 0
    for x in word:
        edge = edge * k + x
        count = (k - 1) * nv - 1
        out = orlin_lift(k, nv, out, edge, [next(it) for _ in range(count)])
        nv *= k
    assert next(it, None) is None
    return out


def sequence(k, m, out, orders):
    """The de Bruijn sequence of order m + 1 of the tree out of G_m with
    the root 0. The walk starts at the root and leaves each vertex by its
    unused edges in a fixed order: the root by the loop first, every other
    vertex by its tree edge last; orders[v] is a permutation of range(k - 1)
    that orders the other k - 1 symbols of v. Returned as the rotation
    that starts with m + 1 zeros."""
    nv = k ** m
    order = []
    for v in range(nv):
        fixed = 0 if v == 0 else out[v]
        others = [x for x in range(k) if x != fixed]
        chosen = [others[i] for i in orders[v]]
        order.append([fixed] + chosen if v == 0 else chosen + [fixed])
    used = [0] * nv
    labels = []
    v = 0
    for _ in range(nv * k):
        x = order[v][used[v]]
        used[v] += 1
        labels.append(x)
        v = (v * k + x) % nv
    assert v == 0
    cut = len(labels) - m
    return labels[cut:] + labels[:cut]


# ---- Wilson's algorithm ----

def wilson(k, m, root, rng):
    """A uniformly random in-tree of G_m with the given root, and the
    number of random steps."""
    nv = k ** m
    out = [None] * nv
    done = [False] * nv
    done[root] = True
    steps = 0
    for start in range(nv):
        v = start
        while not done[v]:
            out[v] = rng.randrange(k)
            steps += 1
            v = (v * k + out[v]) % nv
        v = start
        while not done[v]:
            done[v] = True
            v = (v * k + out[v]) % nv
    return out, steps


def periods(k, m, r):
    """The t in 0..m-1 with r[i] = r[i + t] for all i."""
    word = [(r // k ** (m - 1 - i)) % k for i in range(m)]
    return [t for t in range(m) if word[t:] == word[:m - t]]


def wilson_mean(k, m, r):
    """The formula of Proposition 25."""
    return k ** m - 1 - m + sum(k ** (m - t) for t in periods(k, m, r))


def solve(rows):
    """Gauss-Jordan elimination with fractions; rows are [a | b]."""
    size = len(rows)
    for col in range(size):
        piv = next(i for i in range(col, size) if rows[i][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        inv = 1 / rows[col][col]
        rows[col] = [x * inv for x in rows[col]]
        for i in range(size):
            if i != col and rows[i][col] != 0:
                factor = rows[i][col]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[col])]
    return [row[size] for row in rows]


def successors(k, m, u, loops):
    """The ends of the edges out of u; without the loop if loops is
    false."""
    nv = k ** m
    return [w for w in ((u * k + x) % nv for x in range(k))
            if loops or w != u]


def hitting_times(k, m, target, loops=True):
    """E_u T_target for every u, exactly, from the linear equations
    h(u) = 1 + mean of h over the successors of u, h(target) = 0."""
    nv = k ** m
    idx = [u for u in range(nv) if u != target]
    pos = {u: i for i, u in enumerate(idx)}
    rows = []
    for u in idx:
        row = [Fraction(0)] * (len(idx) + 1)
        row[pos[u]] += 1
        succ = successors(k, m, u, loops)
        for w in succ:
            if w != target:
                row[pos[w]] -= Fraction(1, len(succ))
        row[len(idx)] = Fraction(1)
        rows.append(row)
    h = [Fraction(0)] * nv
    for u, x in zip(idx, solve(rows)):
        h[u] = x
    return h


def stationary(k, m, loops):
    """The stationary distribution of the walk, from its equations."""
    nv = k ** m
    rows = [[Fraction(0)] * (nv + 1) for _ in range(nv)]
    for u in range(nv):
        succ = successors(k, m, u, loops)
        for w in succ:
            rows[w][u] += Fraction(1, len(succ))
        rows[u][u] -= 1
    rows[nv - 1] = [Fraction(1)] * (nv + 1)     # the sum is 1
    return solve(rows)


# ---- checks ----

def random_tree_array(k, nv, rng, root=None):
    """A tree array of G_(j-1) with a random root, or with the given
    root, for tests of sigma."""
    m = 0
    while k ** m < nv:
        m += 1
    if root is None:
        root = rng.randrange(nv)
    out, _ = wilson(k, m, root, rng)
    lists = []
    for v in range(nv):
        free = [rng.randrange(k) for _ in range(k - 1)]
        lists.append(free + [OMEGA if v == root else out[v]])
    return lists, root


def check_sigma():
    rng = random.Random(3)
    graphs = ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2),
              (3, 3), (4, 1), (4, 2), (5, 1), (5, 2))
    trials = zero_root = 0
    for k, m in graphs:
        nv = k ** m
        for _ in range(300):
            lists, root = random_tree_array(k, nv, rng)
            plain = sigma_plain(k, nv, lists)
            fast = sigma(k, nv, lists)
            assert plain == fast
            out, new_root = fast
            assert is_in_tree(k, out, new_root)
            assert new_root % nv == root    # the new root is an edge into root
            if root == 0:                   # the root 0 by the loop
                assert (new_root == 0) == (lists[0][k - 2] == 0)
                zero_root += 1
            trials += 1
    print(f"sigma: the linear-time version equals the definition on {trials}"
          " random tree arrays with random roots; the result is an in-tree"
          " whose root ends in the old root")
    # The same again, on arrays whose tree has the root 0; G_0 included.
    with_loop = without_loop = 0
    for k, m in ((2, 0), (3, 0), (4, 0), (5, 0), (6, 0)) + graphs:
        nv = k ** m
        for _ in range(100):
            lists, root = random_tree_array(k, nv, rng, root=0)
            out, new_root = sigma(k, nv, lists)
            assert (out, new_root) == sigma_plain(k, nv, lists)
            assert is_in_tree(k, out, new_root)
            loop = lists[0][k - 2] == 0
            assert (new_root == 0) == loop
            with_loop += loop
            without_loop += not loop
    print("the root 0 by the loop (the form of Lemma 22 in the first two"
          f" versions): holds on the {zero_root} of these arrays whose tree"
          f" has the root 0, and on {with_loop + without_loop} more arrays"
          f" with this root ({with_loop} with the loop in the last free"
          f" entry, {without_loop} without)")


def random_graph_array(rng):
    """A random directed graph in which every vertex has an edge coming
    in, with loops and parallel edges, in a random order of its edges,
    and a random tree array of it."""
    nv = rng.randint(1, 7)
    order = rng.sample(range(nv), nv)
    root = order[0]
    edges = [(order[i], order[rng.randrange(i)]) for i in range(1, nv)]
    tree = set(edges)
    edges += [(rng.randrange(nv), rng.randrange(nv))
              for _ in range(rng.randint(0, 2 * nv))]
    for v in range(nv):
        if all(end != v for _, end in edges):
            edges.append((rng.randrange(nv), v))
    if all(start != root for start, _ in edges):
        edges.append((root, rng.randrange(nv)))  # for the entries of its list
    rng.shuffle(edges)
    lists = []
    for v in range(nv):
        leaving = [e for e, (start, _) in enumerate(edges) if start == v]
        degree = sum(end == v for _, end in edges)
        if v == root:
            last = OMEGA
        else:
            last = next(e for e in leaving if edges[e] in tree)
        lists.append([rng.choice(leaving) for _ in range(degree - 1)] + [last])
    return edges, lists, root


def check_sigma_graph():
    rng = random.Random(5)
    trials = 4000
    for _ in range(trials):
        edges, lists, root = random_graph_array(rng)
        out, new_root = sigma_graph(edges, lists)
        assert (out, new_root) == sigma_graph_plain(edges, lists)
        assert edges[new_root][1] == root
        for f in range(len(edges)):         # an in-tree of the line graph
            steps = 0
            while f != new_root:
                assert edges[out[f]][0] == edges[f][1]
                f = out[f]
                steps += 1
                assert steps < len(edges)
    print(f"Lemma 23: on {trials} random tree arrays of random graphs with"
          " loops and parallel edges, the statements (i) and (ii) of the"
          " proof hold before every step, and the result equals the"
          " definition and is an in-tree of the line graph")


def all_in_trees(k, nv, root):
    """Every spanning in-tree of the graph with the given root, by trying
    every choice of one edge out of each other vertex."""
    others = [v for v in range(nv) if v != root]
    for choice in product(range(k), repeat=nv - 1):
        out = [None] * nv
        for v, x in zip(others, choice):
            out[v] = x
        if is_in_tree(k, out, root):
            yield tuple(out)


def check_bijection():
    total = same = 0
    for k, m in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (4, 1),
                 (5, 1), (6, 1)):
        nv = k ** m
        count = free_symbols(k, m)
        for word in product(range(k), repeat=m):
            root = 0
            for x in word:
                root = root * k + x
            trees = set(all_in_trees(k, nv, root))
            assert len(trees) == k ** count
            every = frozenset(trees)
            orlin = set()
            for symbols in product(range(k), repeat=count):
                out = tuple(tower_root(k, word, symbols))
                assert out in trees         # an in-tree with this root,
                trees.remove(out)           # and not made before
                if root == 0:
                    assert list(out) == tower(k, m, symbols)
                assert tower_root_inverse(k, list(out)) == \
                    (list(word), list(symbols))
                other = tuple(orlin_tower(k, word, symbols))
                assert other in every
                orlin.add(other)
                same += other == out
            assert not trees
            assert orlin == every
            total += k ** count
        print(f"  k={k} G_{m}: for each of the {nv} roots the {k ** count}"
              " inputs give every in-tree with this root exactly once")
    print(f"Theorem 3: the tower is a bijection for every root in these"
          f" cases ({total} trees, each compared with a list of all"
          " in-trees); for the root 0 it is the map of the first two"
          " versions")
    print("the inverse of the tower gives the root and the symbols back"
          " for each of these trees")
    print("the map from Orlin's proof is a bijection for every root in the"
          f" same cases; it gives the tree of Theorem 3 for {same} of the"
          f" {total} inputs")
    rng = random.Random(4)
    codes = walks = largest = 0
    for k, m in ((2, 10), (2, 14), (3, 7), (4, 5), (7, 3), (17, 2), (97, 1)):
        nv = k ** m
        largest = max(largest, nv)
        for _ in range(3):
            word = [rng.randrange(k) for _ in range(m)]
            symbols = [rng.randrange(k) for _ in range(free_symbols(k, m))]
            out = tower_root(k, word, symbols)
            assert tower_root_inverse(k, out) == (word, symbols)
            codes += 1
            root = 0
            for x in word:
                root = root * k + x
            out = wilson(k, m, root, rng)[0]
            back, symbols = tower_root_inverse(k, out)
            assert back == word and tower_root(k, word, symbols) == out
            walks += 1
    print(f"the inverse also gives the input back on {codes} random inputs,"
          f" and the tower gives back {walks} trees of Wilson's algorithm"
          f" from their codes, for graphs with up to {largest} vertices")
    for k, m in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (4, 1),
                 (5, 1), (6, 1)):
        nv = k ** m
        trees = {}
        for symbols in product(range(k), repeat=nv - 1):
            out, root = tower_any_root(k, m, symbols)
            assert is_in_tree(k, out, root)
            trees.setdefault(root, set()).add(tuple(out))
        assert len(trees) == nv
        assert all(len(t) == k ** (nv - 1 - m) for t in trees.values())
        print(f"  k={k} G_{m}: {k ** (nv - 1)} inputs give"
              f" {k ** (nv - 1 - m)} different in-trees for each of the"
              f" {nv} roots")
    print("with k - 1 free entries at every vertex the tower is a"
          " bijection onto the in-trees with all roots in these cases")


def check_sequences():
    for k, m in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2)):
        n = m + 1
        nv = k ** m
        perms = list(permutations(range(k - 1)))
        made = set()
        for symbols in product(range(k), repeat=free_symbols(k, m)):
            out = tower(k, m, symbols)
            for orders in product(perms, repeat=nv):
                seq = tuple(sequence(k, m, out, orders))
                assert seq[:n] == (0,) * n
                assert seq not in made      # no sequence twice
                made.add(seq)
        every = {tuple(s) for s in all_de_bruijn(k, n)}
        assert made == every
        assert len(every) == factorial(k) ** nv // k ** n
        print(f"  k={k} n={n}: the {len(made)} inputs give every de Bruijn"
              " sequence exactly once")
    print("Corollary 24: trees and orders to sequences is a bijection in"
          " these cases")


def check_wilson():
    for k, m in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2),
                 (3, 3), (4, 1), (4, 2), (5, 2)):
        nv = k ** m
        to = [hitting_times(k, m, v) for v in range(nv)]   # to[v][u] = E_u T_v
        worst = max(max(row) for row in to)
        assert worst == Fraction(k * (nv - 1), k - 1)
        for r in range(nv):
            mean = sum(to[r][u] + to[u][r] for u in range(nv)) / nv
            assert mean == wilson_mean(k, m, r), (k, m, r)
        assert wilson_mean(k, m, 0) == Fraction((nv - 1) * (2 * k - 1), k - 1) - m
        print(f"  k={k} G_{m}: mean commute time to a random vertex equals"
              f" the formula for all {nv} roots; root 0: {wilson_mean(k, m, 0)};"
              f" largest hitting time {worst}")
    rng = random.Random(4)
    largest = 0
    for k, m, runs in ((2, 4, 200000), (2, 8, 20000), (3, 3, 100000),
                       (4, 3, 30000), (10, 2, 30000)):
        for root in (0, 1):
            total = square = 0
            for _ in range(runs):
                out, steps = wilson(k, m, root, rng)
                total += steps
                square += steps * steps
            mean = total / runs
            err = ((square / runs - mean * mean) / runs) ** 0.5
            want = wilson_mean(k, m, root)
            assert abs(mean - want) < 4 * err, (k, m, root, mean, want)
            largest = max(largest, abs(mean - want) / err)
            print(f"  k={k} G_{m} root {root}: {runs} runs of Wilson's"
                  f" algorithm, mean steps {mean:.3f} +- {err:.3f},"
                  f" formula {want}")
    print("Proposition 25: ok (the simulated means differ from the formula"
          f" by at most {largest:.2f} of their standard errors)")


def check_loops():
    """Wilson's algorithm with a walk that never takes a loop. The tree
    is still uniformly random: its probability is proportional to the
    product of the probabilities of its edges, which is the same for all
    trees with one root. By the Markov chain tree theorem the stationary
    probability of a vertex is then proportional to the number of edges
    that the walk may take out of it. The mean number of steps is again
    the mean commute time to a vertex drawn from this distribution."""
    least = largest = None
    for k, m in ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2),
                 (3, 3), (4, 1), (4, 2), (5, 2)):
        nv = k ** m
        pi = stationary(k, m, False)
        for v in range(nv):
            degree = len(successors(k, m, v, False))
            assert pi[v] == Fraction(degree, k * nv - k)
        to = [hitting_times(k, m, v, False) for v in range(nv)]
        with_loops = [hitting_times(k, m, v) for v in range(nv)]
        constant = [b * (nv - 1) // (k - 1) for b in range(k)]   # b^m
        for r in range(nv):
            mean = sum(pi[u] * (to[r][u] + to[u][r]) for u in range(nv))
            saved = wilson_mean(k, m, r) - mean
            # the formula of the paper, from the walk with the loops
            assert saved == sum(with_loops[r][c] + with_loops[c][r]
                                for c in constant) / Fraction(k * nv)
            assert saved < 4
            if r in constant:
                assert saved == 2 - Fraction(2, nv)
            least = saved if least is None else min(least, saved)
            largest = saved if largest is None else max(largest, saved)
    print("Wilson's algorithm without the loops: in the same eleven graphs"
          " the mean number of steps is smaller by the sum of the commute"
          " times between the root and the k constant words, divided by"
          f" kV, for every root; this is {float(least):.3f} to"
          f" {float(largest):.3f} steps, and 2 - 2/V for a constant root")


if __name__ == "__main__":
    check_sigma()
    check_sigma_graph()
    check_bijection()
    check_sequences()
    check_wilson()
    check_loops()
