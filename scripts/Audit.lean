/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
import BivaluedImpossibility.Solution

/-!
The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. Any other list
of axioms makes this file fail. Run with
`lake env lean -DwarningAsError=true scripts/Audit.lean`.
-/

/-- info: 'BivaluedImpossibility.exists_mechanism_of_le_eight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BivaluedImpossibility.exists_mechanism_of_le_eight

/-- info: 'BivaluedImpossibility.no_mechanism_of_large_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BivaluedImpossibility.no_mechanism_of_large_odd

/-- info: 'BivaluedImpossibility.no_mechanism_of_large_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BivaluedImpossibility.no_mechanism_of_large_even

/-- info: 'BivaluedImpossibility.no_mechanism_of_large' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BivaluedImpossibility.no_mechanism_of_large
