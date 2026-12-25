# The proof in words

Two agents, a set `G` of `m` goods, two public values `0 < q < p`. Each agent reports the set of
goods it values at `p`. We show that no deterministic mechanism is truthful, EF1 and Pareto optimal
(PO) when `m` is large. File names refer to `BivaluedImpossibility/`.

## 1. Rules with fixed bundle sizes (`Mechanism.lean`, `Rule.lean`)

For `q > 0`, truthfulness and PO alone force each agent to receive the same number of goods at all
profiles, and EF1 makes the two numbers differ by at most one (both facts are proved in
`BivaluedMatroidRigidity`). Let agent 0 be the one with the smaller bundle, of size `k = ⌊m/2⌋`, and
let `S(A,B)` be its bundle when it wants `A` and the other agent wants `B`. With sizes fixed, only
the numbers of wanted goods matter. For PO this is a variant of Lemma 5 of Aziz, Biró, Lang, Lesca
and Monnot, *Efficient Reallocation under Additive and Responsive Preferences*
([arXiv:1604.01091](https://arxiv.org/abs/1604.01091)); see `BivaluedMatroidRigidity/Efficiency.lean`.

* **PO.** If `|A\B| ≤ k` and `|B\A| ≤ m-k`, then `A\B ⊆ S(A,B)` and `S(A,B) ∩ (B\A) = ∅`.
* **Truthfulness.** `|S(A',B) ∩ A| ≤ |S(A,B) ∩ A|` and `|B \ S(A,B')| ≤ |B \ S(A,B)|`.

For a set `U` of `k-1` goods and `x ≠ y` outside `U` write `x >_U y` if `S(U+x, G\(U+y)) = U+x`:
agent 0 holds `U`, the good `x` is wanted by both, `y` by nobody, and agent 0 keeps `x`. The only
other possible outcome is `U+y`. Call a good wanted by both *disputed* and a good wanted by nobody
*free*.

**Stability.** Let `S = S(A,B)`. If `x ∈ S` is disputed and `y ∉ S` is free then `x >_{S-x} y`. If
`x ∉ S` is disputed and `y ∈ S` is free then not `x >_{S-y} y`. (Otherwise one agent gains by
reporting the bundle after the exchange.) Conversely, a bundle `C` that satisfies the first
condition gives agent 0 at most as many wanted goods as `S(A,B)`, and the second condition gives the
same for agent 1. So all stable bundles at a profile contain the same number of disputed goods
(`level`).

## 2. One free slot (`OneSlot.lean`)

Fix `U` with `|U| = k-1`. Suppose

* no good is *secured*: every `x` has some `y` with not `x >_U y`, and
* no good is *forced*: every `y` has some `x` with `x >_U y`.

Then there are three goods `a, b, c` outside `U`, the **top** `C(U)`, such that `a` loses to `b`,
`b` to `c`, `c` to `a`, each of them beats every other good, and no other good beats them.

*Proof.* Stability for two disputed and two free goods excludes `x > y`, `x ≯ y'`, `x' ≯ y`, `x' >
y'`. Let `a` beat as many goods as possible, let `a ≯ b`, and let `c > b`. The exclusion shows that
`c` beats everything that `a` beats, except possibly itself. By maximality `c` beats exactly these
goods and `b`, so `c ≯ a`. The same step applied to a good that beats `a` shows that this good must
be `b`. Hence `a` loses only to `b`, and symmetrically `b` only to `c` and `c` only to `a`. ∎

## 3. Two free slots (`Slots.lean`, `Theory.lean`, `Local.lean`)

Fix `W` with `|W| = k-2` such that no good is secured or forced at `W+u` for any `u`, and write
`C(u)` for `C(W+u)`. Three facts are needed.

* **Step.** If `x ∈ C(u)`, `t ∈ C(x)` and `u ∉ C(x)`, then `x ∈ C(t)`.
* **Disjointness.** If `x ∈ C(x')` and `x' ∈ C(x)`, then `C(x) ∩ C(x') = ∅`.
* **Replacement.** If `y ∈ C(x)`, `x, t ∈ C(y)` and `t ≠ x`, then `y ∈ C(t)`.

All follow from stability at profiles with two free slots and four disputed or free goods, and from
the one-slot orders. The case analyses were found by computer. They branch on the top of a base
(which may introduce new goods) and on single comparisons; the disjointness proof has 257 leaves and
the step proof 2349. In Lean they are data for a small checker that is proved sound, and the kernel
evaluates the checker (`Checker.lean`, `Sound.lean`, `Certificates.lean`). No solver output is
trusted. Section 6 uses variants of these facts.

## 4. Critical bundles and the count (`Critical.lean`)

Let `P` be a set such that no good is secured or forced at any `U ⊇ P` with `|U| = k-1`. Then

> `3 (k - |P|) + |P| ≤ m`.

*Proof.* Call `x ∈ K \ P` critical in a `k`-set `K ⊇ P` if `x ∈ C(K-x)`. Choose `K` with as many
critical goods as possible. If `g ∈ K \ P` is not critical, take `b ∈ C(K-g)` and `K' = K-g+b`. Then
`b` is critical in `K'`, and by the step lemma with `W = K-g-x`, `u = g`, `t = b` every critical `x`
stays critical. This contradicts the choice of `K`. So all goods of `K \ P` are critical. By the
disjointness lemma with `W = K-x-x'`, the triples `C(K-x)` for `x ∈ K \ P` are pairwise disjoint,
and they do not meet `P`. ∎

## 5. Fairness removes secured goods (`Thinning.lean`)

Let `Q(P)` be the set of goods `y ∉ P` with `y ∈ S(P+y, {y})`. If `U ⊇ P`, a good secured at `U`
lies in `Q(P)`, and `Q` is decreasing. Suppose agent 0 never gets all of `d+1` goods when both
agents want exactly these goods. Then for every `H` with `|H| = d+1` disjoint from `P`, some `y ∈ H`
is not in `Q(P ∪ (H-y))`. (Otherwise agent 0, wanting `P ∪ H`, gets all of `H` against every report
`{y}`, hence against `H`, hence also when it wants only `H`.) Counting pairs `(D, y)` with `D ⊆
Q(P)`, `|D| = d`, gives a `D` with

> `(d+1) |Q(P ∪ D)| ≤ d (|Q(P)| - d)`.

So after `O(d log m)` rounds `Q` is empty, for some `P` with `|P| = O(d² log m)`. For `d = 1` each
good added to `P` replaces `|Q|` by at most `(|Q|-1)/2`.

Forced goods are treated in the same way: `S*(A,B) = S(G\B, G\A)` is again a rule, and a good is
forced for `S` exactly if it is secured for `S*`.

**What EF1 gives** (`Impossible.lean`). If agent 0 gets all of `d+1` goods that both agents want,
the other agent has only goods of value `q`, and EF1 fails as soon as `d (p-q) > 2q`. If agent 0
gets all of `d+1` goods that nobody wants, EF1 fails for agent 0 under the same condition; when `m`
is odd it fails already for a single such good, at every price.

## 6. When only one good is left (`UniqueSink.lean`, `Sharper.lean`)

Halving `|Q|` down to one good takes one round less than halving it to zero. Suppose that no good is
forced above `P` and that `Q(P) = {s}`: every good secured at some `U ⊇ P` is `s`. Call `x ∉ P`
*open* if nothing is secured above `P+x`. The good `s` is open, because it cannot be secured at a
`U` that contains it. So section 4 gives `3(k-|P|-1) + |P| + 1 ≤ m`.

> **Lemma.** If `m` exceeds this bound by `σ ≤ 1`, then at most `2 + σ` goods are open.

*Proof.* In a window `W` that contains an open good, all bases have tops and section 3 applies. In
the other windows only `s` can be secured, and the same kind of computer-found case analysis shows:
(i) disjointness holds for two bases different from `s`; (ii) the step fact holds for `u = s`; (iii)
if `h ∈ C(s)` and `t ∈ C(s) ∩ C(h)`, then `t` has no top; (iv) if `s ∈ C(h)` and `h ∈ C(s)`, then
`C(s)` and `C(h)` do not share exactly one good.

Suppose that at least `3 + σ` goods are open. There is a `k`-set `K ⊇ P` that contains `s` and
another open good `h` and is critical at all goods of `K \ P` except possibly `s`: start with a `K`
that is critical outside `s` and `h`; if `h` is not critical, exchange it for a good of `C(K-h)`; if
the result contains no open good except `s`, its tops at the goods other than `s` are disjoint and
miss at most `σ` goods, so one of them contains an open good, which can be brought in by
replacement.

The good `s` is critical too. Otherwise exchange it for some `b ∈ C(K-s)`. By (ii) the new bundle is
critical at all goods outside `P`; it does not contain `s`, so by (i) its tops are disjoint, and
there is no room for them.

If `K` contains a third open good, then every pair of its goods leaves an open good in the window,
all tops are disjoint, and again there is no room. So `s` and `h` are the only open goods of `K`,
and only the tops `C(K-s)` and `C(K-h)` can meet. They do meet, for lack of room. By (iv) they share
two goods. So all tops together miss at most `σ` goods, and some third open good `t` lies in a top
`C(K-x)`. If `x ≠ s, h`, replace `x` by `t` to get a critical bundle with three open goods.
Otherwise `t` lies in both `C(K-s)` and `C(K-h)`, which contradicts (iii). ∎

**Consequence.** Let `P₀ ⊆ P` be such that no good is forced above `P₀`. If `t` is secured above
`P₀+s`, then `t` is open: otherwise `s` is secured above `P₀+t`, and EF1 forbids that two goods are
secured above each other. So at most `1 + σ ≤ 2` goods are secured above `P₀+s`, and one more good
removes them. Hence some set of at most `|P₀|+2` goods has nothing secured or forced above it, and
section 4 applies to it.

## 7. Conclusion

With a set `P` of size `j` above which nothing is secured or forced we need `3(k-j) + j ≤ m`, that
is, `k ≤ 2j + (m-2k)`.

* **Any `0 < q < p`.** Take `d > 2q/(p-q)`. Then `j = O(d² log m)`, and `k ≈ m/2` exceeds `2j+1` for
  all large `m`.
* **`m` odd, `3q < p`.** Here `d = 1` and there are no forced goods. For `m = 17` the sizes of `Q`
  go `17, 8, 3, 1`. If `Q` becomes empty with three goods, `3·5 + 3 = 18 > 17`. Otherwise section 6
  (with `σ = 1`) gives `j = 2`, and `3·6 + 2 = 20 > 17`. The same works for all odd `m ≥ 17`.
* **`m` even, `2q < p`.** Now both agents get `k = m/2` goods, and the argument applies to either of
  them. Let `a` and `b` be the numbers of goods in `Q(∅)` for `S` and for `S*`. A good lies in the
  first set for exactly one of the two agents, and the same holds for the second set, so for one of
  the agents `a + b ≤ m`. First remove all goods of one kind, then use section 6 for the other kind.
  Counting rounds excludes every even `m ≥ 26`. ∎

## 8. Up to eight goods (`Table.lean`, `TableSound.lean`, `FromTable.lean`, `SmallCases.lean`)

For `m ≤ 8` a mechanism exists that works at all prices at once. The rule for eight goods uses a
single good `s`, two triples `a₀a₁a₂` and `b₀b₁b₂` whose members beat each other cyclically, and a
single good `r`. `explicit/explicit_rule.py` states it as a short table, checks it at all profiles
and compares it with the Lean data. In Lean the outcomes are given as data. To verify truthfulness
it is enough to check, for each fixed report of the opponent, that an agent's number of wanted
goods grows by 0 or 1 when it wants one more good, and that an agent who wants exactly a bundle that
it can get receives that bundle.
