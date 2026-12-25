/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Certificates
public import BivaluedImpossibility.Sound
public import Mathlib.Data.List.Nodup

/-!
# The local lemmas

Consequences of the axioms `TwoSlot` for the tops of a few bases. The first three hold if every base
has a top, the others if one exceptional good `s` may beat all others at some bases.
-/

@[expose] public section

namespace BivaluedImpossibility

variable {H : Type*}

/-- Names for the goods of a list. -/
private def start (l : List H) (d : H) (i : ℕ) : H := l[i]?.getD d

private theorem start_names {l : List H} (d : H) (nd : l.Nodup) : Names (start l d) l.length := by
  intro i hi j hj e
  simp only [start, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at e
  exact (nd.getElem_inj_iff).mp e

private theorem refuted {σ : Option H} (T : TwoSlot H σ) (ex : Bool) (l : List H) (d : H) {n : ℕ}
    (len : l.length = n) (nd : l.Nodup) (mem : List Member) (tri : List ℕ) (c : Cert)
    (ok : check ex mem c ⟨n, [], [], [], tri⟩ none = true)
    (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧
      (InTop T.β (start l d e.1) (start l d e.2.1) ↔ e.2.2 = true))
    (ht : ∀ v ∈ tri, v < n ∧ ∃ a b c, IsTop T.β (start l d v) a b c)
    (he : Exceptional σ ex (start l d) n) : False :=
  check_sound T ex mem c _ none ok (start l d)
    ⟨len ▸ start_names d nd, by simp, by simp, by simp, ht⟩ hm he

theorem InTop.ne {β : H → H → H → Prop} {u x : H} (h : InTop β u x) : x ≠ u := by
  obtain ⟨_, _, h⟩ := h
  exact h.ua

theorem InTop.exists_isTop {β : H → H → H → Prop} {u x : H} (h : InTop β u x) :
    ∃ a b c, IsTop β u a b c := by
  obtain ⟨b, c, h⟩ := h
  exact ⟨x, b, c, h⟩

/-! ## Every base has a top -/

/-- If `a` and `b` lie in the tops of each other, these tops are disjoint. -/
theorem TwoSlot.tops_disjoint (T : TwoSlot H none) {a b p : H} (ab : InTop T.β a b)
    (ba : InTop T.β b a) (ap : InTop T.β a p) (bp : InTop T.β b p) : False := by
  refine refuted T false [a, b, p] a (n := 3) rfl (by simp [ba.ne, ap.ne.symm, bp.ne.symm])
    [(0, 1, true), (0, 2, true), (1, 0, true), (1, 2, true)] [] Data.disjoint (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]

/-- If `x` lies in the top of `u` and `t` in the top of `x`, then `u` lies in the top of `x` or
`x` lies in the top of `t`. -/
theorem TwoSlot.top_step (T : TwoSlot H none) {u x t : H} (ux : InTop T.β u x)
    (xt : InTop T.β x t) (xu : ¬ InTop T.β x u) : InTop T.β t x := by
  by_contra tx
  have ut : u ≠ t := by rintro rfl; exact xu xt
  refine refuted T false [u, x, t] u (n := 3) rfl (by simp [ux.ne.symm, xt.ne.symm, ut])
    [(0, 1, true), (1, 2, true), (1, 0, false), (2, 1, false)] [] Data.step (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, ux, xt, xu, tx]

/-- If `x` and `y` lie in the tops of each other, `x` can be replaced by any `o` in the top of
`y`. -/
theorem TwoSlot.top_replace (T : TwoSlot H none) {x y o : H} (xy : InTop T.β x y)
    (yx : InTop T.β y x) (yo : InTop T.β y o) (ox : o ≠ x) : InTop T.β o y := by
  by_contra oy
  refine refuted T false [x, y, o] x (n := 3) rfl (by simp [xy.ne.symm, yo.ne.symm, ox.symm])
    [(0, 1, true), (1, 0, true), (1, 2, true), (2, 1, false)] [] Data.replace (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, xy, yx, yo, oy]

/-! ## One exceptional good -/

section

variable {s : H} (T : TwoSlot H (some s))

/-- `tops_disjoint` holds for two bases that differ from the exceptional good. -/
theorem TwoSlot.tops_disjoint_of_ne {a b p : H} (as : a ≠ s) (bs : b ≠ s) (ab : InTop T.β a b)
    (ba : InTop T.β b a) (ap : InTop T.β a p) (bp : InTop T.β b p) : False := by
  by_cases ps : p = s
  · subst ps
    refine refuted T true [p, a, b] p (n := 3) rfl (by simp [as.symm, bs.symm, ba.ne])
      [(1, 2, true), (2, 1, true), (1, 0, true), (2, 0, true)] [] Data.disjointA (by decide +kernel)
      ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]
  · refine refuted T true [s, a, b, p] s (n := 4) rfl
      (by simp [as.symm, bs.symm, ba.ne, Ne.symm ps, ap.ne.symm, bp.ne.symm])
      [(1, 2, true), (2, 1, true), (1, 3, true), (2, 3, true)] [] Data.disjointB (by decide +kernel)
      ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]

/-- `top_step` holds if `u` is the exceptional good. -/
theorem TwoSlot.top_step_exceptional {x t : H} (sx : InTop T.β s x) (xt : InTop T.β x t)
    (xs : ¬ InTop T.β x s) : InTop T.β t x := by
  by_contra tx
  have st : s ≠ t := by rintro rfl; exact xs xt
  refine refuted T true [s, x, t] s (n := 3) rfl (by simp [sx.ne.symm, xt.ne.symm, st])
    [(0, 1, true), (1, 2, true), (1, 0, false), (2, 1, false)] [] Data.stepS (by decide +kernel)
    ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, sx, xt, xs, tx]

/-- The tops of the exceptional good `s` and of a good `h` in it do not share a good that has a
top. -/
theorem TwoSlot.no_shared {h o : H} (sh : InTop T.β s h) (so : InTop T.β s o)
    (ho : InTop T.β h o) (top : ∃ a b c, IsTop T.β o a b c) : False := by
  refine refuted T true [s, h, o] s (n := 3) rfl (by simp [sh.ne.symm, so.ne.symm, ho.ne.symm])
    [(0, 1, true), (0, 2, true), (1, 2, true)] [1, 2] Data.shared (by decide +kernel)
    ?_ ?_ ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [start, sh, so, ho]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by simp, by simpa [start] using ho.exists_isTop⟩
    · exact ⟨by simp, by simpa [start] using top⟩

/-- If `s` and `h` lie in the tops of each other, these tops do not share exactly one good. -/
theorem TwoSlot.no_single {h y z w : H} (hs : InTop T.β h s) (hy : InTop T.β h y)
    (hz : InTop T.β h z) (sh : InTop T.β s h) (sy : InTop T.β s y) (sw : InTop T.β s w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) (zs : z ≠ s) (wh : w ≠ h) : False := by
  refine refuted T true [s, h, y, z, w] s (n := 5) rfl
    (by simp [sh.ne.symm, sy.ne.symm, zs.symm, sw.ne.symm, hy.ne.symm, hz.ne.symm, wh.symm, yz, yw,
      zw])
    [(1, 0, true), (1, 2, true), (1, 3, true), (0, 1, true), (0, 2, true), (0, 4, true)] [1]
    Data.single (by decide +kernel) ?_ ?_ ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [start, hs, hy, hz, sh, sy, sw]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    exact ⟨by simp, by simpa [start] using hs.exists_isTop⟩

end

end BivaluedImpossibility
