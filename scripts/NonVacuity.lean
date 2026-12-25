/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
import BivaluedImpossibility.Solution
import BivaluedMatroidRigidity.SmallSurplus.Alternating

/-!
Sanity checks on the statements, not part of the library. The impossibility needs many goods, a
positive low value and EF1: with few goods, at low value zero, or without EF1, mechanisms exist.
Run with `lake env lean -DwarningAsError=true scripts/NonVacuity.lean`.
-/

open BivaluedMatroidRigidity

/-- An instance of the impossibility: two agents, seventeen goods, values `1` and `4`. -/
example : ¬ ∃ M : Profile 2 17 → Alloc 2 17, Admissible (1 : ℚ) 4 M :=
  BivaluedImpossibility.no_mechanism_of_large_odd (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- With eight goods an admissible mechanism exists at the same prices, so the definitions of
truthfulness, EF1 and Pareto optimality do not contradict each other. -/
example : ∃ M : Profile 2 8 → Alloc 2 8, Admissible (1 : ℚ) 4 M := by
  obtain ⟨M, h⟩ := BivaluedImpossibility.exists_mechanism_of_le_eight (K := ℚ) (m := 8) le_rfl
  exact ⟨M, h 1 4 (by norm_num) (by norm_num)⟩

/-- At low value zero an admissible mechanism exists for seventeen goods, so the hypothesis `0 < q`
is needed. -/
example : ∃ M : Profile 2 17 → Alloc 2 17, Admissible (0 : ℚ) 4 M :=
  ⟨alternatingRule, alternatingRule_admissible 17 4 (by norm_num)⟩

/-- Without EF1 a truthful and Pareto optimal mechanism exists for every number of goods:
agent `0` receives everything. -/
example (m : ℕ) : ∃ M : Profile 2 m → Alloc 2 m,
    Truthful (1 : ℚ) 4 M ∧ ∀ P, ParetoOptimal (1 : ℚ) 4 P (M P) := by
  refine ⟨fun _ _ => 0, fun P i r => le_rfl, fun P => ?_⟩
  rw [pareto_iff_highMax (by norm_num) (by norm_num)]
  intro B same
  have h : B = fun _ => 0 := by
    have e : share B 0 = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [same 0]
      simp [share]
    funext g
    have : g ∈ share B 0 := e ▸ Finset.mem_univ g
    simpa [share] using this
  rw [h]
