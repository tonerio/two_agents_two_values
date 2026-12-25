/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Mechanism
public import BivaluedImpossibility.Sharper
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Log

/-!
# Two agents: no truthful, EF1 and Pareto optimal mechanism

* `no_mechanism_of_large_odd`: `3 q < p` and an odd number `m ≥ 17` of goods.
* `no_mechanism_of_large_even`: `2 q < p` and an even number `m ≥ 26` of goods.
* `no_mechanism_of_large`: all prices `0 < q < p` in an archimedean field and all sufficiently
  large `m`.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset BivaluedMatroidRigidity

variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

/-- The bounds that EF1 at profiles of two equal reports gives for the rule of an agent whose bundle
has `⌊m / 2⌋` goods. -/
theorem bounds_of_admissible (hq : 0 < q) (hp : q < p) {M : Profile 2 m → Alloc 2 m}
    (ok : Admissible q p M) (s : Fin 2) (size : ∀ P, (share (M P) s).card = m / 2) :
    (∀ d : ℕ, p + q * (m - 2 * (m / 2) : ℕ) < (p - q) * (d + 1) →
      (toRule hq hp M ok.1 ok.2.2 s _ size).Bounded d) ∧
    ∀ (hk : m / 2 ≤ Fintype.card (Fin m)) (e : ℕ),
      p < (p - q) * (e + 1) + p * (m - 2 * (m / 2) : ℕ) →
        ((toRule hq hp M ok.1 ok.2.2 s _ size).dual hk).Bounded e := by
  obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
  have size' : ∀ P, (share (M P) t).card = m / 2 + (m - 2 * (m / 2)) := by
    intro P
    have := total_two (M P) s t ts.symm
    have := size P
    omega
  refine ⟨fun d hd H cH sub => ?_, fun hk e he H cH sub => ?_⟩
  · -- the other agent has no good of `H`
    let P := pairReport s H H
    have sub : H ⊆ share (M P) s := sub
    obtain ⟨X, hX, small, ef⟩ := ok.2.1 P t s
    have u := utility_le_of_small hq.le hp.le (P t) hX small
    have h₁ : highCount (P t) (share (M P) s) = d + 1 := by
      rw [highCount, highSet_other ts, inter_eq_left.mpr sub, cH]
    have h₂ : highCount (P t) (share (M P) t) = 0 := by
      rw [share_other ts, highCount_other ts, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact sub
    rw [utility_eq q p (P t) (share (M P) s), h₁, size] at u
    rw [utility_eq q p (P t) (share (M P) t), h₂, size'] at ef
    push_cast at u ef
    linarith
  · -- agent `s` holds `e + 1` goods that nobody wants
    let P := pairReport s Hᶜ Hᶜ
    have sub : H ⊆ share (M P) s := sub
    obtain ⟨X, hX, small, ef⟩ := ok.2.1 P s t
    have u := utility_le_of_small hq.le hp.le (P s) hX small
    have h₁ : highCount (P s) (share (M P) t) = m / 2 + (m - 2 * (m / 2)) := by
      rw [← size' P, highCount, highSet_self, inter_eq_right.mpr]
      rw [share_other ts]
      exact compl_subset_compl.mpr sub
    have h₂ : highCount (P s) (share (M P) s) + (e + 1) = m / 2 := by
      rw [← size P, highCount, highSet_self, ← cH, inter_comm, ← sdiff_eq_inter_compl]
      exact card_sdiff_add_card_eq_card sub
    have h₃ : (highCount (P s) (share (M P) s) : K) = (m / 2 : ℕ) - (e + 1) := by
      rw [← h₂]
      push_cast
      ring
    rw [utility_eq q p (P s) (share (M P) t), h₁, size'] at u
    rw [utility_eq q p (P s) (share (M P) s), h₃, size] at ef
    push_cast at u ef
    linarith

/-- An admissible two-agent mechanism yields a rule for the agent with the smaller bundle, with
bounds from EF1 at profiles of two equal reports. -/
theorem exists_rule (hq : 0 < q) (hp : q < p) {M : Profile 2 m → Alloc 2 m}
    (ok : Admissible q p M) : ∃ R : QuotaRule (Fin m) (m / 2),
      (∀ d : ℕ, p + q * (m - 2 * (m / 2) : ℕ) < (p - q) * (d + 1) → R.Bounded d) ∧
      ∀ (hk : m / 2 ≤ Fintype.card (Fin m)) (e : ℕ),
        p < (p - q) * (e + 1) + p * (m - 2 * (m / 2) : ℕ) → (R.dual hk).Bounded e := by
  have rigid := quota_rigidity hq hp ok.1 ok.2.2
  have bal := forced_balance hq hp ok
  let O : Profile 2 m := pairReport 0 ∅ ∅
  obtain ⟨s, hs⟩ : ∃ s, (share (M O) s).card = m / 2 := by
    have a := bal O 0 1
    have b := bal O 1 0
    have c := total_two (M O) 0 1 (by decide)
    by_cases h : (share (M O) 0).card = m / 2
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  exact ⟨_, bounds_of_admissible hq hp ok s fun P => (rigid P O s).trans hs⟩

/-- The common bound. -/
theorem no_mechanism (hq : 0 < q) (hp : q < p) {d e r s a c : ℕ} (hm : 0 < m)
    (hd : p + q * (m - 2 * (m / 2) : ℕ) < (p - q) * (d + 1))
    (he : p < (p - q) * (e + 1) + p * (m - 2 * (m / 2) : ℕ))
    (hr : d ^ r * (m + d ^ 2) < (d + 1) ^ r * (a + d ^ 2 + 1))
    (hs : e ^ s * (m + e ^ 2) < (e + 1) ^ s * (c + e ^ 2 + 1))
    (big : m + 2 * (d * r + a + (e * s + c)) < 3 * (m / 2)) :
    ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  rintro ⟨M, ok⟩
  obtain ⟨R, h₁, h₂⟩ := exists_rule hq hp ok
  have hk : m / 2 < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  have := R.le_of_bounded hk (h₁ d hd) (h₂ hk.le e he) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at this
  omega

/-- Enough rounds for the odd case. -/
private theorem odd_rounds (k : ℕ) (hk : 8 ≤ k) : ∃ r, 2 * k + 3 ≤ 3 * 2 ^ r ∧ 2 * r + 2 ≤ k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨r, h₁, h₂⟩ := ih
    by_cases h : 2 * (k + 1) + 3 ≤ 3 * 2 ^ r
    · exact ⟨r, h, by omega⟩
    · have e : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have grow : ∀ i : ℕ, 3 ≤ i → 4 * i + 12 ≤ 3 * 2 ^ i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => norm_num
        | succ i _ ih =>
          have : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
          omega
      have r₃ : 3 ≤ r := by
        by_contra! lt
        have : 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := grow r r₃
      exact ⟨r + 1, by omega, by omega⟩

/-- For two agents, `0 < 3 q < p` and an odd number `m ≥ 17` of goods there is no deterministic
mechanism that is truthful, EF1 and Pareto optimal. -/
theorem no_mechanism_of_large_odd (hq : 0 < q) (low : 3 * q < p) (hm : 17 ≤ m) (odd : m % 2 = 1) :
    ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  rintro ⟨M, ok⟩
  have hp : q < p := by linarith
  have o : m - 2 * (m / 2) = 1 := by omega
  obtain ⟨R, h₁, h₂⟩ := exists_rule hq hp ok
  have c : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hk : m / 2 < Fintype.card (Fin m) := by omega
  have b₁ : R.Bounded 1 := h₁ 1 (by rw [o]; push_cast; linarith)
  have b₂ : (R.dual hk.le).Bounded 0 := h₂ hk.le 0 (by rw [o]; push_cast; linarith)
  have c₀ : ((R.dual hk.le).secured ∅) = ∅ := by
    refine subset_empty.mp fun y hy => ?_
    obtain ⟨z, hz, h⟩ := b₂.exists_not_secured hk.le (P := ∅) (H := {y}) (by simp) (by simp)
    rw [mem_singleton] at hz
    subst hz
    simp [hy] at h
  obtain ⟨r, r₁, r₂⟩ := odd_rounds (m / 2) (by omega)
  have few := card_le_univ (R.secured ∅)
  exact b₁.false_of_few hk (by omega) (P₀ := ∅) c₀ (r := r) (by omega)
    (by rw [card_empty]; omega) (by rw [card_empty]; omega)

private theorem pow_four_lt (k : ℕ) (hk : 17 ≤ k) : (k + 1) ^ 4 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : 2 ^ (17 + n + 1) = 2 * 2 ^ (17 + n) := by ring
    have h : (17 + n + 1 + 1) ^ 4 ≤ 2 * (17 + n + 1) ^ 4 := by
      have h₁ : (17 + n + 1 + 1) ^ 4 = n ^ 4 + 76 * n ^ 3 + 2166 * n ^ 2 + 27436 * n + 130321 := by
        ring
      have h₂ : 2 * (17 + n + 1) ^ 4 =
          2 * n ^ 4 + 144 * n ^ 3 + 3888 * n ^ 2 + 46656 * n + 209952 := by ring
      rw [h₁, h₂]
      omega
    omega

/-- Enough rounds for the even case with many goods: `j` rounds for `b` goods, `r` for `a`. -/
private theorem even_rounds {a b k : ℕ} (hk : 17 ≤ k) (h : a + b ≤ 2 * k) :
    ∃ j r, b + 2 ≤ 2 ^ (j + 1) ∧ a + 2 ≤ 3 * 2 ^ r ∧ 2 * (j + r) + 1 ≤ k ∧ 2 * j + 4 < k := by
  have up : ∀ x, x + 2 ≤ 2 ^ (Nat.log 2 (x + 1) + 1) := fun x =>
    Nat.lt_pow_succ_log_self (by norm_num) (x + 1)
  have lo : ∀ x, 2 ^ Nat.log 2 (x + 1) ≤ x + 1 := fun x => Nat.pow_log_le_self 2 (by omega)
  have e : ∀ i : ℕ, 2 ^ (i + 1) = 2 * 2 ^ i := fun i => by ring
  refine ⟨Nat.log 2 (b + 1), Nat.log 2 (a + 1), up b, ?_, ?_, ?_⟩
  · have := up a
    have := e (Nat.log 2 (a + 1))
    omega
  · by_contra! big
    have h₁ : 2 ^ k ≤ ((a + 1) * (b + 1)) ^ 2 := by
      calc 2 ^ k ≤ 2 ^ (2 * (Nat.log 2 (a + 1) + Nat.log 2 (b + 1))) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ Nat.log 2 (a + 1) * 2 ^ Nat.log 2 (b + 1)) ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul (lo a) (lo b)) 2
    have h₂ : (a + 1) * (b + 1) ≤ (k + 1) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - b), h]
    have h₃ : ((a + 1) * (b + 1)) ^ 2 ≤ (k + 1) ^ 4 := by
      calc _ ≤ ((k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h₂ 2
        _ = _ := by ring
    exact absurd (h₁.trans h₃) (Nat.not_le.mpr (pow_four_lt k hk))
  · have grow : ∀ i : ℕ, 5 ≤ i → 4 * i + 10 ≤ 2 ^ i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => norm_num
      | succ i _ ih =>
        have := e i
        omega
    have := lo b
    by_cases h₅ : 5 ≤ Nat.log 2 (b + 1)
    · have := grow _ h₅
      omega
    · omega

/-- The remaining values of `k`; the two agents' roles for secured and forced goods may have to be
exchanged. -/
private theorem few_rounds {k a b : ℕ} (h₁ : 13 ≤ k) (h₂ : k < 17) (h : a + b ≤ 2 * k) :
    ∃ j r, 2 * (j + r) + 1 ≤ k ∧ 2 * j + 4 < k ∧
      ((b + 2 ≤ 2 ^ (j + 1) ∧ a + 2 ≤ 3 * 2 ^ r) ∨ (a + 2 ≤ 2 ^ (j + 1) ∧ b + 2 ≤ 3 * 2 ^ r)) := by
  have table : ∀ k : Fin 17, 13 ≤ k.val → ∀ a b : Fin 33, a.val + b.val ≤ 2 * k.val →
      ∃ j r : Fin 5, 2 * (j.val + r.val) + 1 ≤ k.val ∧ 2 * j.val + 4 < k.val ∧
        ((b.val + 2 ≤ 2 ^ (j.val + 1) ∧ a.val + 2 ≤ 3 * 2 ^ r.val) ∨
          (a.val + 2 ≤ 2 ^ (j.val + 1) ∧ b.val + 2 ≤ 3 * 2 ^ r.val)) := by
    decide +kernel
  obtain ⟨j, r, h⟩ := table ⟨k, h₂⟩ h₁ ⟨a, by omega⟩ ⟨b, by omega⟩ h
  exact ⟨j, r, h⟩

/-- First remove the goods secured by the dual rule, then those secured by the rule. -/
private theorem two_phases {k : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {R : QuotaRule G k}
    (hk : k < Fintype.card G) (hG : Fintype.card G = 2 * k) (b₁ : R.Bounded 1)
    (b₂ : (R.dual hk.le).Bounded 1) {j r : ℕ}
    (hj : ((R.dual hk.le).secured ∅).card + 2 ≤ 2 ^ (j + 1))
    (hr : (R.secured ∅).card + 2 ≤ 3 * 2 ^ r) (h₁ : 2 * (j + r) + 1 ≤ k) (h₂ : 2 * j + 4 < k) :
    False := by
  have e : 2 ^ (j + 1) = 2 ^ j * 2 := by ring
  obtain ⟨P, _, cP, hP⟩ := b₂.exists_unsecured hk.le 0 j ∅ (by rw [card_empty]; omega)
    (by norm_num; omega)
  rw [card_empty] at cP
  have few : (R.secured P).card ≤ (R.secured ∅).card :=
    card_le_card ((R.secured_anti (empty_subset P) (by omega) hk.le).trans sdiff_subset)
  exact b₁.false_of_few hk hG.ge hP (r := r) (by omega) (by omega) (by omega)

/-- For two agents, `0 < 2 q < p` and an even number `m ≥ 26` of goods there is no deterministic
mechanism that is truthful, EF1 and Pareto optimal. -/
theorem no_mechanism_of_large_even (hq : 0 < q) (low : 2 * q < p) (hm : 26 ≤ m)
    (even : m % 2 = 0) : ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  rintro ⟨M, ok⟩
  have hp : q < p := by linarith
  have o : m - 2 * (m / 2) = 0 := by omega
  have bal := forced_balance hq hp ok
  have size : ∀ s P, (share (M P) s).card = m / 2 := by
    intro s P
    have a := bal P 0 1
    have b := bal P 1 0
    have c := total_two (M P) 0 1 (by decide)
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> omega
  let R : Fin 2 → QuotaRule (Fin m) (m / 2) := fun s => toRule hq hp M ok.1 ok.2.2 s _ (size s)
  have hk : m / 2 < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  -- a good is secured, or forced, for exactly one of the two agents
  have other : ∀ A : Finset (Fin m), (R 1).S A A = ((R 0).S A A)ᶜ := by
    intro A
    have e : pairReport (1 : Fin 2) A A = pairReport 0 A A := by
      funext i g
      simp [pairReport]
    change share (M (pairReport 1 A A)) 1 = (share (M (pairReport 0 A A)) 0)ᶜ
    rw [e, share_other (s := 0) (t := 1) (by decide)]
  have split : ∀ T : Fin 2 → QuotaRule (Fin m) (m / 2),
      (∀ y : Fin m, y ∈ (T 1).S {y} {y} ↔ y ∉ (T 0).S {y} {y}) →
        ((T 0).secured ∅).card + ((T 1).secured ∅).card = m := by
    intro T h
    have e : (T 1).secured ∅ = ((T 0).secured ∅)ᶜ := by
      ext y
      rw [mem_compl, QuotaRule.mem_secured, QuotaRule.mem_secured]
      simp only [insert_empty_eq, notMem_empty, not_false_eq_true, true_and]
      exact h y
    have := card_le_univ ((T 0).secured ∅)
    rw [Fintype.card_fin] at this
    rw [e, card_compl, Fintype.card_fin]
    omega
  have s₁ := split R fun y => by rw [other, mem_compl]
  have s₂ := split (fun s => (R s).dual hk.le) fun y => by
    change y ∈ (R 1).S {y}ᶜ {y}ᶜ ↔ y ∉ (R 0).S {y}ᶜ {y}ᶜ
    rw [other, mem_compl]
  obtain ⟨s, hs⟩ : ∃ s, ((R s).secured ∅).card + (((R s).dual hk.le).secured ∅).card ≤
      2 * (m / 2) := by
    by_contra! h
    have := h 0
    have := h 1
    omega
  obtain ⟨b₁, b₂⟩ := bounds_of_admissible hq hp ok s (size s)
  have b₁ : (R s).Bounded 1 := b₁ 1 (by rw [o]; push_cast; linarith)
  have b₂ : ((R s).dual hk.le).Bounded 1 := b₂ hk.le 1 (by rw [o]; push_cast; linarith)
  have hG : Fintype.card (Fin m) = 2 * (m / 2) := by rw [Fintype.card_fin]; omega
  by_cases big : 17 ≤ m / 2
  · obtain ⟨j, r, h₁, h₂, h₃, h₄⟩ := even_rounds big hs
    exact two_phases hk hG b₁ b₂ h₁ h₂ h₃ h₄
  · obtain ⟨j, r, h₁, h₂, h⟩ := few_rounds (by omega) (by omega) hs
    rcases h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact two_phases hk hG b₁ b₂ h₃ h₄ h₁ h₂
    · refine two_phases (R := (R s).dual hk.le) hk hG b₂ ?_ ?_ h₄ h₁ h₂
      · rwa [QuotaRule.dual_dual]
      · rwa [QuotaRule.dual_dual]

/-- A logarithm is eventually smaller than a linear function. -/
private theorem eventually_big (C : ℕ) : ∃ m₀, ∀ m ≥ m₀, C * (Nat.log 2 m + 2) + 3 < m := by
  have key : ∀ L, 2 * (2 * C + 3) ≤ L → C * (L + 2) + 3 < 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base =>
      have h : 2 * C + 3 + 1 ≤ 2 ^ (2 * C + 3) := Nat.lt_two_pow_self
      have h' := Nat.mul_le_mul h h
      rw [← pow_add, ← two_mul] at h'
      refine lt_of_lt_of_le ?_ h'
      have e₁ : C * (2 * (2 * C + 3) + 2) + 3 = 4 * (C * C) + 8 * C + 3 := by ring
      have e₂ : (2 * C + 3 + 1) * (2 * C + 3 + 1) = 4 * (C * C) + 16 * C + 16 := by ring
      omega
    | succ L _ ih =>
      have e₁ : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      have e₂ : C * (L + 1 + 2) = C * (L + 2) + C := by ring
      have e₃ : C * (L + 2) = C * L + 2 * C := by ring
      omega
  refine ⟨2 ^ (2 * (2 * C + 3)), fun m hm => ?_⟩
  have pos : m ≠ 0 := by
    have := Nat.one_le_two_pow (n := 2 * (2 * C + 3))
    omega
  exact (key _ (Nat.le_log_of_pow_le (by norm_num) hm)).trans_le (Nat.pow_log_le_self 2 pos)

/-- **Main theorem.** For two agents and any two positive prices `q < p` there is no
deterministic mechanism that is truthful, EF1 and Pareto optimal once the number of goods is
large enough. -/
theorem no_mechanism_of_large [Archimedean K] (hq : 0 < q) (hp : q < p) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * q / (p - q))
  have pq : 0 < p - q := sub_pos.mpr hp
  rw [div_lt_iff₀ pq] at hd
  have d₀ : d ≠ 0 := by
    rintro rfl
    push_cast at hd
    linarith
  have d₁ : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr d₀
  obtain ⟨m₀, hm₀⟩ := eventually_big (8 * (d * (d + 1)))
  refine ⟨max m₀ (d ^ 2 + 1), fun m hm => ?_⟩
  have big := hm₀ m ((le_max_left _ _).trans hm)
  have md : d ^ 2 + 1 ≤ m := (le_max_right _ _).trans hm
  -- `i` halvings, each of which takes `d + 1` rounds
  set i := Nat.log 2 m + 2 with hi
  have two : m + d ^ 2 ≤ 2 ^ i := by
    have h : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have e : 2 ^ i = 2 * 2 ^ (Nat.log 2 m + 1) := by rw [hi]; ring
    omega
  have bern : 2 * d ^ (d + 1) ≤ (d + 1) ^ (d + 1) := by
    have h : ∀ n : ℕ, d ^ (n + 1) + (n + 1) * d ^ n ≤ (d + 1) ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc d ^ (n + 1 + 1) + (n + 1 + 1) * d ^ (n + 1)
            ≤ (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) := by
              have e : (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) =
                  d ^ (n + 1 + 1) + (n + 1 + 1) * d ^ (n + 1) + (n + 1) * d ^ n := by ring
              omega
          _ ≤ (d + 1) ^ (n + 1) * (d + 1) := Nat.mul_le_mul_right _ ih
          _ = (d + 1) ^ (n + 1 + 1) := by ring
    have := h d
    have e : d ^ (d + 1) = d * d ^ d := by ring
    have : d * d ^ d ≤ (d + 1) * d ^ d := Nat.mul_le_mul_right _ (Nat.le_succ d)
    omega
  have rounds : d ^ ((d + 1) * i) * (m + d ^ 2) < (d + 1) ^ ((d + 1) * i) * (0 + d ^ 2 + 1) := by
    calc d ^ ((d + 1) * i) * (m + d ^ 2) ≤ d ^ ((d + 1) * i) * 2 ^ i := Nat.mul_le_mul_left _ two
      _ = (2 * d ^ (d + 1)) ^ i := by rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ ((d + 1) ^ (d + 1)) ^ i := Nat.pow_le_pow_left bern i
      _ = (d + 1) ^ ((d + 1) * i) * 1 := by rw [← pow_mul, Nat.mul_one]
      _ < (d + 1) ^ ((d + 1) * i) * (0 + d ^ 2 + 1) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (Nat.succ_pos d))
        have := Nat.pow_pos (n := 2) d₁
        omega
  have parity : ((m - 2 * (m / 2) : ℕ) : K) ≤ 1 := by
    exact_mod_cast (show m - 2 * (m / 2) ≤ 1 by omega)
  have parity' : (0 : K) ≤ ((m - 2 * (m / 2) : ℕ) : K) := Nat.cast_nonneg _
  refine no_mechanism (d := d) (e := d) (r := (d + 1) * i) (s := (d + 1) * i) (a := 0) (c := 0)
    hq hp (by omega) ?_ ?_ rounds rounds ?_
  · have := mul_le_mul_of_nonneg_left parity hq.le
    linarith
  · have := mul_nonneg (hq.trans hp).le parity'
    linarith
  · have e : d * ((d + 1) * i) = d * (d + 1) * i := by ring
    have e' : 8 * (d * (d + 1)) * i = 8 * (d * (d + 1) * i) := by ring
    rw [e]
    rw [e'] at big
    omega

end BivaluedImpossibility
