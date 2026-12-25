/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Tauto

/-!
# One free slot: three goods beat all others in a cycle

A relation `w` on a finite set `D` records which goods beat which. Suppose that no two pairs form
a crossing (`x` beats `y` but not `y'`, and `x'` beats `y'` but not `y`), that nobody beats
everybody, and that nobody is beaten by nobody. Then three elements beat each other cyclically,
beat all other elements, and lose to none of them.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

section

variable {N : Type*} {D : Finset N} {w : N → N → Prop}

/-- The elements of `D` beaten by `x`. -/
private noncomputable def beats (D : Finset N) (w : N → N → Prop) (x : N) : Finset N :=
  open Classical in D.filter fun y => y ≠ x ∧ w x y

private theorem mem_beats {x y : N} : y ∈ beats D w x ↔ y ∈ D ∧ y ≠ x ∧ w x y := by
  simp [beats]

/-- No crossing among four different elements. -/
def NoCrossing (D : Finset N) (w : N → N → Prop) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ D, ∀ y' ∈ D, x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
    w x y → ¬ w x y' → ¬ w x' y → w x' y' → False

private def Best (D : Finset N) (w : N → N → Prop) (a : N) : Prop :=
  a ∈ D ∧ ∀ x ∈ D, (beats D w x).card ≤ (beats D w a).card

private theorem exchange (nc : NoCrossing D w) {a b p : N} (ha : Best D w a) (hb : b ∈ D)
    (ab : b ≠ a) (lab : ¬ w a b) (hp : p ∈ D) (pb : p ≠ b) (wpb : w p b) :
    Best D w p ∧ p ∈ beats D w a ∧ ∀ y, y ∈ beats D w p ↔ y = b ∨ (y ∈ beats D w a ∧ y ≠ p) := by
  classical
  have pa : p ≠ a := by rintro rfl; exact lab wpb
  have nb : b ∉ beats D w a := fun h => lab (mem_beats.mp h).2.2
  have sub : insert b ((beats D w a).erase p) ⊆ beats D w p := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_beats.mpr ⟨hb, pb.symm, wpb⟩
    · obtain ⟨yp, hy⟩ := mem_erase.mp hy
      obtain ⟨yD, ya, way⟩ := mem_beats.mp hy
      refine mem_beats.mpr ⟨yD, yp, ?_⟩
      by_contra l
      have yb : y ≠ b := by rintro rfl; exact lab way
      exact nc a ha.1 p hp y yD b hb pa.symm ya.symm ab.symm yp.symm pb yb way lab l wpb
  have c₁ := card_le_card sub
  have c₂ := ha.2 p hp
  have nb' : b ∉ (beats D w a).erase p := fun h => nb (mem_of_mem_erase h)
  rw [card_insert_of_notMem nb'] at c₁
  have hpa : p ∈ beats D w a := by
    by_contra h
    rw [erase_eq_of_notMem h] at c₁
    omega
  have ce := card_erase_add_one hpa
  have eq : insert b ((beats D w a).erase p) = beats D w p := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_insert_of_notMem nb']
    omega
  refine ⟨⟨hp, fun x hx => (ha.2 x hx).trans ?_⟩, hpa, fun y => ?_⟩
  · rw [← eq, card_insert_of_notMem nb']
    omega
  · rw [← eq, mem_insert, mem_erase]
    tauto

private theorem beater (nc : NoCrossing D w) {a b p q : N} (ha : Best D w a) (hb : b ∈ D)
    (ab : b ≠ a) (lab : ¬ w a b) (hp : p ∈ D) (pb : p ≠ b) (wpb : w p b) (hq : q ∈ D)
    (qa : q ≠ a) (wqa : w q a) : q = b := by
  obtain ⟨bp, hpa, ep⟩ := exchange nc ha hb ab lab hp pb wpb
  have pa : p ≠ a := (mem_beats.mp hpa).2.1
  have na : a ∉ beats D w p := by
    rw [ep]
    rintro (h | h)
    · exact ab h.symm
    · exact (mem_beats.mp h.1).2.1 rfl
  have lpa : ¬ w p a := fun h => na (mem_beats.mpr ⟨ha.1, pa.symm, h⟩)
  obtain ⟨_, hqp, eq⟩ := exchange nc bp ha.1 pa.symm lpa hq qa wqa
  by_contra qb
  have hbq : b ∈ beats D w q := (eq b).mpr (Or.inr ⟨(ep b).mpr (Or.inl rfl), Ne.symm qb⟩)
  obtain ⟨_, _, eq'⟩ := exchange nc ha hb ab lab hq qb (mem_beats.mp hbq).2.2
  rcases (eq' a).mp (mem_beats.mpr ⟨ha.1, qa.symm, wqa⟩) with h | h
  · exact ab h.symm
  · exact (mem_beats.mp h.1).2.1 rfl

/-- The dominating 3-cycle. -/
theorem exists_cycle (hD : D.Nonempty) (nc : NoCrossing D w)
    (row : ∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ ¬ w x y) (col : ∀ y ∈ D, ∃ x ∈ D, x ≠ y ∧ w x y) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ¬ w a b ∧ ¬ w b c ∧ ¬ w c a ∧
      w b a ∧ w c b ∧ w a c ∧ ∀ y ∈ D, y ≠ a → y ≠ b → y ≠ c →
        (w a y ∧ w b y ∧ w c y) ∧ ¬ w y a ∧ ¬ w y b ∧ ¬ w y c := by
  obtain ⟨a, haD, hmax⟩ := exists_max_image D (fun x => (beats D w x).card) hD
  have ha : Best D w a := ⟨haD, hmax⟩
  obtain ⟨b, hb, ba, lab⟩ := row a haD
  obtain ⟨p, hp, pb, wpb⟩ := col b hb
  obtain ⟨q, hq, qa, wqa⟩ := col a haD
  obtain rfl := beater nc ha hb ba lab hp pb wpb hq qa wqa
  -- now `q` is the good that `a` loses to
  obtain ⟨bp, hpa, ep⟩ := exchange nc ha hb ba lab hp pb wpb
  obtain ⟨_, pa, wap⟩ := mem_beats.mp hpa
  have lpa : ¬ w p a := by
    intro h
    rcases (ep a).mp (mem_beats.mpr ⟨haD, pa.symm, h⟩) with h | h
    · exact ba h.symm
    · exact (mem_beats.mp h.1).2.1 rfl
  obtain ⟨bq, _, eq⟩ := exchange nc bp haD pa.symm lpa hb ba wqa
  have lqp : ¬ w q p := by
    intro h
    rcases (eq p).mp (mem_beats.mpr ⟨hp, pb, h⟩) with h | h
    · exact pa h
    · exact (mem_beats.mp h.1).2.1 rfl
  -- `a` loses to nobody else
  have only : ∀ y ∈ D, y ≠ a → ¬ w a y → y = q := by
    intro y hy ya l
    obtain ⟨p', hp', py, wpy⟩ := col y hy
    exact (beater nc ha hy ya l hp' py wpy hb ba wqa).symm
  -- each of the three goods is beaten by only one good
  have unique : ∀ {x y z t : N}, Best D w x → y ∈ D → y ≠ x → ¬ w x y → z ∈ D → z ≠ y → w z y →
      w y x → (∀ s ∈ D, s ≠ y → s ≠ z → w y s) → t ∈ D → t ≠ y → w t y → t = z := by
    intro x y z t bx hy yx l hz zy wzy wyx all ht ty wty
    by_contra tz
    obtain ⟨bt, htx, et⟩ := exchange nc bx hy yx l ht ty wty
    have tx : t ≠ x := (mem_beats.mp htx).2.1
    have ltx : ¬ w t x := by
      intro h
      rcases (et x).mp (mem_beats.mpr ⟨bx.1, tx.symm, h⟩) with h | h
      · exact yx h.symm
      · exact (mem_beats.mp h.1).2.1 rfl
    obtain ⟨_, _, ey⟩ := exchange nc bt bx.1 tx.symm ltx hy yx wyx
    rcases (ey t).mp (mem_beats.mpr ⟨ht, ty, all t ht ty tz⟩) with h | h
    · exact tx h
    · exact (mem_beats.mp h.1).2.1 rfl
  have wa : ∀ y ∈ D, y ≠ a → y ≠ q → w a y := fun y hy ya yq => by
    by_contra l
    exact yq (only y hy ya l)
  have wp : ∀ y ∈ D, y ≠ p → y ≠ a → w p y := fun y hy yp ya => by
    by_cases yq : y = q
    · exact yq ▸ wpb
    · exact (mem_beats.mp ((ep y).mpr (Or.inr ⟨mem_beats.mpr ⟨hy, ya, wa y hy ya yq⟩, yp⟩))).2.2
  have wq : ∀ y ∈ D, y ≠ q → y ≠ p → w q y := fun y hy yq yp => by
    by_cases ya : y = a
    · exact ya ▸ wqa
    · exact (mem_beats.mp ((eq y).mpr (Or.inr ⟨mem_beats.mpr ⟨hy, yp, wp y hy yp ya⟩, yq⟩))).2.2
  refine ⟨a, haD, q, hb, p, hp, ba.symm, pb.symm, pa, lab, lqp, lpa, wqa, wpb, wap, ?_⟩
  intro y hy ya yq yp
  refine ⟨⟨wa y hy ya yq, wq y hy yq yp, wp y hy yp ya⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact yq (beater nc ha hb ba lab hp pb wpb hy ya h)
  · exact yp (unique ha hb ba lab hp pb wpb wqa wq hy yq h)
  · exact ya (unique bq hp pb lqp haD pa.symm wap wpb wp hy yp h)

end

end BivaluedImpossibility
