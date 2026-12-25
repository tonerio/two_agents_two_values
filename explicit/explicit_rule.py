#!/usr/bin/env python3
# Copyright (c) 2026 Tonerio Research. Released under Apache 2.0 license (see LICENSE).
# Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
"""An explicit truthful, EF1 and Pareto optimal rule for two agents and seven or eight goods.

Goods: s, a0 a1 a2, b0 b1 b2 (and r for eight goods). Agent 0 receives 3 of 7 (4 of 8) goods.
Let A and B be the sets of goods that agents 0 and 1 value at p. The rule is given by a table
`replaced(held, x, y)`: when agent 0 holds `held` and one more good is to be chosen, a good x that
both agents want is given up for a good y that nobody wants. The outcome is any bundle S of the
right size with A\\B in S and S disjoint from B\\A (if the sizes allow it) such that

  * no x in S wanted by both is replaced by a y outside S wanted by nobody, at held = S - x, and
  * every x outside S wanted by both is replaced by every y in S wanted by nobody, at held = S - y.

The script checks all 4^7 and 4^8 profiles: such a bundle always exists, all such bundles contain
equally many goods that agent 0 wants, and the resulting rule is truthful, EF1 and Pareto optimal
for every price pair 0 < q < p. With --lean it also compares the rule with the numbers in the Lean
file. Standard library only; the exit status is 1 if a check fails.

usage: python3 explicit/explicit_rule.py [--lean BivaluedImpossibility/SmallCases.lean] [7] [8]
"""
import itertools
import re
import sys


def cyc(x, y):
    """y is the successor of x in its triangle."""
    return x[0] == y[0] and len(x) == 2 and (int(x[1]) + 1) % 3 == int(y[1])


def replaced7(held, x, y):
    if x == "s" or y == "s":
        return False                       # a disputed s is always kept, an unwanted s never taken
    h = "".join(sorted(g[0] for g in held))
    if h in ("as", "aa"):                  # b is the leading triangle
        if x[0] == "b":
            return cyc(x, y)
        if y[0] == "b":
            return True
        return h == "as" and cyc(x, y)
    if h == "bs":                          # a is the leading triangle
        if x[0] == "a":
            return cyc(x, y)
        return y[0] == "a"
    if h == "ab":                          # two goods a remain
        if x[0] == "a":
            return cyc(x, y)
        return y[0] == "a"
    return x[0] == "b" and y[0] == "a"     # h == "bb"


def replaced8(held, x, y):
    if "r" in held:                        # r is used up: the rule for seven goods
        return replaced7([g for g in held if g != "r"], x, y)
    h = "".join(sorted(g[0] for g in held))
    if x == "s":
        return False
    if x == "r":                           # a disputed r is given up first
        return y != "s" and not (h == "bbs" and y[0] == "b") or (y == "s" and h != "aab")
    if y == "s":
        return h == "abb" and x[0] == "b"
    if y == "r":                           # an unwanted r is taken early
        lead = {"aas": "b", "aaa": "b", "bbb": "a"}.get(h)
        return x[0] != lead
    if h in ("aas", "aaa"):
        return cyc(x, y) if x[0] == "b" else y[0] == "b"
    if h == "aab":
        if x[0] == "a":
            return y[0] == "b"
        return y[0] == "b" and cyc(x, y)
    if h in ("abs", "abb", "bbs"):
        if x[0] == "a":
            return cyc(x, y)
        return y[0] == "a"
    return False                           # h == "bbb"


def popcounts(m):
    return [bin(i).count("1") for i in range(1 << m)]


def outcomes(m):
    """The bundle of agent 0 at every pair of reports, as bit masks, or None if some profile has no
    such bundle, and the number of profiles at which these bundles disagree about how many wanted
    goods agent 0 gets."""
    goods = ["s", "a0", "a1", "a2", "b0", "b1", "b2"] + (["r"] if m == 8 else [])
    replaced = replaced7 if m == 7 else replaced8
    k, l, n, full, pop = m // 2, m - m // 2, 1 << m, (1 << m) - 1, popcounts(m)
    bundles = [s for s in range(n) if pop[s] == k]
    table = {}
    for u in range(n):
        if pop[u] == k - 1:
            held = [goods[i] for i in range(m) if u >> i & 1]
            for i, j in itertools.permutations([i for i in range(m) if not u >> i & 1], 2):
                table[u, i, j] = replaced(held, goods[i], goods[j])

    def stable(s, both, none):
        for i in range(m):
            for j in range(m):
                if both >> i & 1 and none >> j & 1:
                    if s >> i & 1 and not s >> j & 1 and table[s & ~(1 << i), i, j]:
                        return False
                    if s >> j & 1 and not s >> i & 1 and not table[s & ~(1 << j), i, j]:
                        return False
        return True

    rule, ambiguous = {}, 0
    for a in range(n):
        for b in range(n):
            only0, only1, both, none = a & ~b, b & ~a, a & b, full & ~(a | b)
            fits = pop[only0] <= k and pop[only1] <= l
            found = []
            for s in bundles:
                if pop[only0] <= k and only0 & ~s or pop[only0] > k and s & ~only0:
                    continue
                if pop[only1] <= l and only1 & s or pop[only1] > l and (full & ~s) & ~only1:
                    continue
                if not fits or stable(s, both, none):
                    found.append(s)
            if not found:
                return None, ambiguous
            ambiguous += len({pop[s & a] for s in found}) > 1
            rule[a, b] = found[0]
    return rule, ambiguous


def violations(m, rule):
    """The number of violations of each property. All bundles of an agent have the same size, so an
    agent compares bundles by the number of wanted goods, at every price pair 0 < q < p."""
    k, n, full, pop = m // 2, 1 << m, (1 << m) - 1, popcounts(m)
    bundles = [s for s in range(n) if pop[s] == k]
    bad = dict(ef1=0, po=0, truthful0=0, truthful1=0)
    for (a, b), s in rule.items():
        t = full & ~s
        bad["po"] += pop[s & a] + pop[t & b] != max(pop[x & a] + pop[b & ~x] for x in bundles)
        bad["ef1"] += pop[t & a] > pop[s & a] + 1 or pop[s & b] > pop[t & b] + 1
    for b in range(n):
        menu = {rule[a, b] for a in range(n)}
        bad["truthful0"] += sum(any(pop[s & a] > pop[rule[a, b] & a] for s in menu)
                                for a in range(n))
    for a in range(n):
        menu = {full & ~rule[a, b] for b in range(n)}
        bad["truthful1"] += sum(any(pop[t & b] > pop[b & ~rule[a, b]] for t in menu)
                                for b in range(n))
    return bad


def same_as_lean(path, m, rule):
    """Byte a * 2^m + b of the number for m goods is the bundle at the reports (a, b)."""
    with open(path, encoding="utf-8") as f:
        number = re.search(r"^  \| %d => 0x([0-9a-f]+)$" % m, f.read(), re.M)
    n = 1 << m
    ours = bytes(rule[a, b] for a in range(n) for b in range(n))
    return number is not None and int(number.group(1), 16) == int.from_bytes(ours, "little")


def main(args):
    lean = None
    if args[:1] == ["--lean"]:
        lean, args = args[1], args[2:]
    good = True
    for m in [int(x) for x in args] or [7, 8]:
        rule, ambiguous = outcomes(m)
        if rule is None:
            print(m, "goods: some profile has no such bundle")
            good = False
            continue
        bad = dict(violations(m, rule), ambiguous=ambiguous)
        good = good and not any(bad.values())
        print(m, "goods,", 4 ** m, "profiles, violations:", bad, flush=True)
        if lean is not None:
            same = same_as_lean(lean, m, rule)
            good = good and same
            print(m, "goods, same outcomes as the Lean table:", same, flush=True)
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
