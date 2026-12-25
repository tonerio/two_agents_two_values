/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Prices
public import BivaluedImpossibility.Mechanism
public import Mathlib.Data.Nat.Bitwise

/-!
# Two-agent mechanisms given by a table

For at most eight goods a set of goods is a number below `2 ^ m`, and a rule is a number `T` whose
byte `a * 2 ^ m + b` is the bundle of agent `0` when the agents want the goods `a` and `b`.
`check m k T` verifies finitely many local conditions:

* bundles have `k` goods, as many wishes as possible are satisfied, and for each agent the other
  bundle contains at most one wanted good more than its own;
* if an agent wants one more good, its number of wanted goods grows by `0` or `1`;
* an agent who wants exactly its bundle gets the same bundle again.

The last two conditions imply truthfulness: an agent who wants `a` gets at least `|a ∩ s|` wanted
goods for every bundle `s` that it could get by another report.
-/

@[expose] public section

namespace BivaluedImpossibility

namespace Table

open Finset BivaluedMatroidRigidity

/-- Byte `i` of `T`. -/
def byte (T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 8 i)) 256

/-- The number of ones among the lowest fourteen binary digits. -/
def pop (x : ℕ) : ℕ := Nat.mod (Nat.land (Nat.mul x 35185445863425) 76861433640456465) 15

/-- `f i` holds for all `i < n`. -/
def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && all f n

theorem all_iff (f : ℕ → Bool) (n : ℕ) : all f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h' i hi
      · exact h
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (hi.trans (Nat.lt_succ_self n))⟩

/-- The outcomes at the report `a` of agent `0`. -/
def row (m T a : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mul 8 (Nat.pow 2 m)) a))
    (Nat.pow 2 (Nat.mul 8 (Nat.pow 2 m)))

/-- The bundle of agent `0`. -/
def bundle (m T a b : ℕ) : ℕ := byte (row m T a) b

/-- The number of wanted goods that agent `0` gets. -/
def count₀ (m T a b : ℕ) : ℕ := pop (Nat.land (bundle m T a b) a)

/-- The number of wanted goods that agent `1` gets. -/
def count₁ (m T a b : ℕ) : ℕ := Nat.sub (pop b) (pop (Nat.land (bundle m T a b) b))

/-- `y` is `x` or `x + 1`. -/
def step (x y : ℕ) : Bool := Nat.beq x y || Nat.beq (Nat.succ x) y

/-- The conditions at one pair of reports. -/
def checkAt (m k T a b : ℕ) : Bool :=
  Nat.ble (Nat.succ (bundle m T a b)) (Nat.pow 2 m) && Nat.beq (pop (bundle m T a b)) k &&
  Nat.beq (Nat.add (count₀ m T a b) (count₁ m T a b))
    (min (pop (Nat.lor a b)) (min (Nat.add k (pop b)) (Nat.add (Nat.sub m k) (pop a)))) &&
  Nat.ble (pop a) (Nat.succ (Nat.mul 2 (count₀ m T a b))) &&
  Nat.ble (pop b) (Nat.succ (Nat.mul 2 (count₁ m T a b))) &&
  Nat.beq (bundle m T (bundle m T a b) b) (bundle m T a b) &&
  Nat.beq (bundle m T a (Nat.sub (Nat.pred (Nat.pow 2 m)) (bundle m T a b))) (bundle m T a b) &&
  all (fun x =>
    (Nat.testBit a x || step (count₀ m T a b) (count₀ m T (Nat.add a (Nat.pow 2 x)) b)) &&
    (Nat.testBit b x || step (count₁ m T a b) (count₁ m T a (Nat.add b (Nat.pow 2 x))))) m

/-- The conditions at all pairs of reports. -/
def check (m k T : ℕ) : Bool :=
  all (fun a => all (fun b => checkAt m k T a b) (Nat.pow 2 m)) (Nat.pow 2 m)

end Table

end BivaluedImpossibility
