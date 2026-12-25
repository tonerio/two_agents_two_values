/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Checker

/-!
# Certificates for the local lemmas

These case analyses were found by a computer search. They are data: `check` verifies them by
evaluation in the kernel, and `check_sound` turns an accepted certificate into a proof.
-/

@[expose] public section

namespace BivaluedImpossibility

/-- A list of certificates as a certificate. -/
def seq : List Cert → Cert
  | [] => .nil
  | c :: r => .cons c (seq r)

namespace Data

/-! ### `TwoSlot.tops_disjoint` -/

def disjoint_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjoint_2 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjoint_3 : Cert := .top 2 (seq [
    disjoint_1,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    disjoint_2,
    .un1 3 0 1 2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def disjoint_4 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjoint_5 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    disjoint_4,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_6 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .e22 0 1 2 3,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 4 1 2 (.e22 1 4 0 2) (.e22 0 1 2 4),
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def disjoint_7 : Cert := .top 1 (seq [
    disjoint_3,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    disjoint_5,
    disjoint_6])

def disjoint_8 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjoint_9 : Cert := .top 2 (seq [
    disjoint_8,
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .e22 0 1 2 4,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_10 : Cert := .top 2 (seq [
    .split 3 0 2 (.e22 0 3 1 2) (.e22 0 1 2 3),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 0 3 (.e22 0 2 3 4) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 0))),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def disjoint_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjoint_12 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjoint_13 : Cert := .top 2 (seq [
    disjoint_11,
    .e22 0 3 1 2,
    disjoint_12,
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_14 : Cert := .top 1 (seq [
    disjoint_9,
    disjoint_10,
    disjoint_13,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1))])

def disjoint_15 : Cert := .top 0 (seq [
    disjoint_7,
    disjoint_14])

/-- The certificate for `TwoSlot.tops_disjoint`. -/
def disjoint : Cert := disjoint_15

/-! ### `TwoSlot.top_step` -/

def step_1 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def step_2 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def step_3 : Cert := .top 2 (seq [
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    step_1,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    step_2,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def step_4 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def step_5 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def step_6 : Cert := .top 1 (seq [
    step_3,
    step_4,
    step_5])

def step_7 : Cert := .top 2 (seq [
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def step_8 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def step_9 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_10 : Cert := .top 1 (seq [
    step_7,
    step_8,
    step_9])

def step_11 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 2 3 0,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 0 5 (.e22 0 4 3 5) (.split
    4 2 5 (.un3 5 2 4 3) (.split 4 5 2 (.split 5 0 4 (.e22 0 5 2 4) (.split 5 2 4 (.e22 0 2 4 5)
    (.un1 2 4 5 1))) (.un1 5 2 4 3))))),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_12 : Cert := .top 3 (seq [
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def step_13 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    step_11,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    step_12,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0))])

def step_14 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 2 1 4 (.e22 1 2 0 4) (.split 4 0 2 (.un3 2 0 4 1) (.split 4 1 2 (.split 1 0 4 (.e22 0
    1 2 4) (.e31 4 0 1 2)) (.un1 1 2 4 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split
    5 4 1 (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5 1)) (.e22 2 4 1 5)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 2 (.split 5 2 4 (.un3 4 2 5 0) (.split 5 4 2 (.split 4 2 5 (.split 4 5 2 (.un3 2 4
    5 1) (.split 2 1 4 (.e22 1 2 4 5) (.e22 1 5 2 4))) (.un1 2 4 5 1)) (.un1 4 2 5 0))) (.un1 1 2
    5 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_15 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 3) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.un1 5
    0 1 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_16 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_17 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 2 6 (.e22 2 4 3 6) (.split 4 6 1 (.split 6 1 4 (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))
    (.un1 1 4 6 0)) (.un1 6 1 4 3))))),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4
    3 5 0) (.e31 4 1 3 5)) (.un1 1 4 5 0))),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_18 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_19 : Cert := .top 2 (seq [
    step_15,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.e22 2
    5 0 1),
    step_16,
    .split 1 0 5 (.e22 0 1 2 5) (.split 1 5 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0
    3 2 5) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 2 0 (.split 3 5 0
    (.split 5 0 3 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 3 (.e22 1 5 0 3) (.e22 0 1 3 5)))
    (.un1 0 3 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1)))))) (.e22 2 5 0 1)),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 5 (.un3 5 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 5 (.sad 3 0 2 1 5) (.split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    step_17,
    step_18,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1
    4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 2 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0)
    (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split 5 3 2 (.split 3 2 5 (.split
    4 2 5 (.split 4 3 1 (.split 4 3 5 (.split 5 3 1 (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 5
    (.un3 5 3 4 2) (.sad 3 2 4 1 5))) (.e13 3 1 2 5)) (.sad 4 2 3 1 5)) (.e13 3 1 2 4)) (.e22 1 2
    4 5)) (.un1 2 3 5 1)) (.un1 3 2 5 0))))) (.un1 1 4 5 0)) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 4 1 3 2))) (.un1 3 1 2 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def step_20 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5
    (.split 4 2 5 (.sad 4 2 3 1 5) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.un1 1 2 5 0))) (.un3 1 2
    3 4)) (.e22 1 2 3 4)))) (.un1 1 2 4 0),
    .e13 5 1 2 3,
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .e22 1 5 2 3,
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e22 1 5 2 3,
    .split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 4 1 5 (.split 4 2 5
    (.e22 2 4 1 5) (.split 4 1 3 (.un1 1 3 5 4) (.split 4 2 3 (.sad 4 1 2 3 5) (.e22 1 2 3 4))))
    (.un1 1 4 5 0)) (.e22 2 4 1 5))))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.e22 3
    6 1 2),
    .e22 1 5 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 4 3 (.split 4 1 5 (.e22 1 4 3 5) (.un1 1 4 5 0)) (.un1 4 3 5
    0)))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 4 2 5 (.sad 4
    2 3 1 5) (.un3 5 2 3 4))) (.un3 1 2 3 4)),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.un1 6
    1 2 3),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 6 (.e22 1 5 2 6) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.split 5 6 1 (.split 5 6 3
    (.split 6 1 5 (.e22 1 6 3 5) (.un1 1 5 6 0)) (.sad 5 2 6 1 3)) (.e22 2 6 1 5)) (.un1 2 3 5
    1))))) (.un1 1 2 5 0)) (.un1 6 1 2 3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_21 : Cert := .top 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split
    3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2) (.split 4 0 3
    (.e22 0 4 2 3) (.split 1 3 0 (.split 3 0 4 (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 4 (.sad 3
    1 2 0 4) (.sad 3 0 1 2 4))) (.un1 0 3 4 2)) (.e22 2 3 0 1)))) (.un1 0 1 4 2)) (.un1 4 2 3
    0)))) (.un1 2 0 3 1)) (.e22 0 1 2 3)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.un3 5
    0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split 5 2 3 (.un3 3 2 5 0)
    (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 2 5 (.sad 3 0 2 1 5) (.un1 2 3 5 1))
    (.un1 0 1 3 2))))) (.un1 2 0 3 1)) (.e22 0 1 2 3)))) (.un1 3 1 2 0)),
    .split 1 6 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 6 0 (.split
    6 1 0 (.un3 0 1 6 2) (.split 6 1 4 (.e22 1 6 0 4) (.un1 1 4 6 0))) (.e22 1 6 0 4)))) (.e22 2
    6 0 1),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    step_20,
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split 3 2 5 (.e22 2
    3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 4 6 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 2 1 4
    (.e22 1 2 4 6) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2
    4 1 5) (.split 4 2 6 (.split 4 5 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5 (.sad 4 1 2 5
    6) (.un1 1 4 5 0))) (.e22 1 5 2 4)) (.e22 1 2 4 6)))) (.un1 1 2 4 0)) (.e22 4 6 1 2))) (.un1
    4 2 6 0)))) (.un1 1 4 6 0))) (.un1 1 2 5 0)) (.un1 6 1 4 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_22 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5
    1 2) (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 0 4)
    (.sad 5 0 1 2 4)) (.un1 1 2 5 0))) (.un1 0 4 5 2))) (.un1 0 1 5 2)) (.un1 5 0 4 1))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 6 0 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 0 2 6 (.e22 0
    2 1 6) (.e31 6 0 1 2))) (.un1 0 1 6 2)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 6 (.un3 6 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 6 (.sad 3 0 2 1 6) (.split 6 2 3 (.un3 3 2 6 0) (.un1 2 3 6 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4
    (.un3 4 2 5 0) (.split 3 2 4 (.split 3 4 2 (.un3 2 3 4 1) (.split 4 1 3 (.e31 3 1 2 4)
    (.split 4 3 1 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.e22 2 3 1 4) (.split
    3 4 5 (.sad 3 1 4 2 5) (.split 3 5 1 (.split 3 5 4 (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 4
    (.un3 4 3 5 0) (.split 5 4 3 (.split 3 2 5 (.sad 3 2 4 1 5) (.split 4 2 5 (.e22 2 4 3 5)
    (.split 4 3 5 (.e22 2 3 4 5) (.un1 3 4 5 1)))) (.un1 4 3 5 0)))) (.sad 3 2 5 1 4)) (.e22 2 5
    1 3))))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3 4 1)))) (.un1 1 2 5 0)) (.e22 1 3 2
    4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 1 2 (.split 4 2 3 (.split 4 2 5 (.un3 5 2
    4 1) (.split 4 3 2 (.un3 2 3 4 1) (.split 5 1 4 (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4)
    (.split 4 1 3 (.un1 1 2 3 4) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0))))))) (.un1 2 3 4
    1)) (.un1 1 2 4 0)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1
    (.split 3 2 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.split 4 3 1 (.split
    4 3 6 (.split 1 4 6 (.split 4 1 6 (.un3 6 1 4 2) (.sad 4 1 3 2 6)) (.e22 2 4 1 6)) (.sad 4 2
    3 1 6)) (.un3 1 2 3 4)) (.un1 2 4 6 1))) (.un1 1 2 4 0)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))))
    (.un1 2 3 4 1)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 6 2 1 (.un3 1
    2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 1 (.split 3 2 6 (.e22 2 3 1 6) (.un1 2 3 6
    1)) (.e22 2 4 1 3)))) (.un1 2 3 4 1))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 6 (.un3 6
    1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3)
    (.split 4 3 2 (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 4 (.split 3 2 6 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 3 1 2 (.split 3 2 1 (.e22 2 3 1 4)
    (.split 3 4 6 (.sad 3 1 4 2 6) (.sad 3 2 4 1 6))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3
    6 1)) (.un1 2 3 4 1))) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))) (.un1 3 1 2 0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split
    3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2
    (.split 4 5 2 (.split 5 1 2 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 4 1 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 3 (.e31 3 1 2 5)
    (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 3 (.sad 5 1 4 2 3) (.split 3 1 2 (.split 3 4 5 (.sad
    3 1 4 2 5) (.un1 4 3 5 0)) (.e22 1 4 2 3)))))))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 5 2 4
    1)) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 2 3 1 (.split 3 5 1 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 3 2 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 5
    (.un3 5 2 6 1) (.split 6 3 2 (.split 3 2 6 (.split 5 2 6 (.split 5 3 1 (.split 5 3 6 (.split
    6 3 1 (.split 3 2 1 (.e22 2 3 1 6) (.split 3 5 6 (.un3 6 3 5 2) (.sad 3 2 5 1 6))) (.e13 3 1
    2 6)) (.sad 5 2 3 1 6)) (.e13 3 1 2 5)) (.e22 1 2 5 6)) (.un1 2 3 6 1)) (.un1 3 2 6 0)))))
    (.un1 1 5 6 0)) (.un1 3 2 5 0)))) (.un1 5 1 3 2)) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 1 7 (.un3 7 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 7 1 5 (.split 7 2 5
    (.un3 5 2 7 1) (.split 2 1 5 (.e22 1 2 5 6) (.split 2 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 7 (.split 5 6 2 (.e22 5 6 1 2) (.split 5 6 7 (.sad 5 1 6 2 7) (.sad 5 2 6
    1 7))) (.e22 1 2 5 7))) (.un1 1 2 5 0)) (.e22 5 6 1 2)))) (.un1 1 5 7 0)) (.un1 5 2 6 1))))
    (.un1 1 5 6 0)) (.un1 6 1 5 2)))])

def step_23 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 1 3 (.un3 3 1 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 6 1 (.split 4 6 3
    (.split 6 1 4 (.e22 1 6 3 4) (.un1 1 4 6 0)) (.sad 4 2 6 1 3)) (.e22 2 6 1 4)) (.un1 2 3 4
    1))))) (.un1 1 2 4 0)) (.un1 6 1 2 3)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def step_24 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    step_23,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 3 4 2 (.split 4 1 2 (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 1) (.split 4 3 6 (.sad 4 1 3 2 6) (.split 4 6 1 (.split 6 2 1
    (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.split 4 2 6 (.sad 4 2 3 1 6) (.un1 2 4 6 1))))
    (.e22 2 6 1 4)))) (.un1 3 1 4 2)))) (.un1 1 2 4 0)) (.un1 4 2 3 0),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 3 (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    5))) (.un1 1 4 5 0)) (.un1 2 3 4 1)))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split
    4 2 3 (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    6))) (.un1 1 4 6 0)) (.un1 2 3 4 1)))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.e31 4 1 2 6))) (.un1 1 4 6 0))])

def step_25 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split
    6 4 1 (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6 1)) (.e22 2 4 1 6)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))])

def step_26 : Cert := .top 1 (seq [
    step_13,
    step_14,
    step_19,
    step_21,
    step_22,
    step_24,
    step_25])

def step_27 : Cert := .top 0 (seq [
    step_6,
    step_10,
    step_26])

/-- The certificate for `TwoSlot.top_step`. -/
def step : Cert := step_27

/-! ### `TwoSlot.top_replace` -/

def replace_1 : Cert := .top 2 (seq [
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def replace_2 : Cert := .top 2 (seq [
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_3 : Cert := .top 2 (seq [
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def replace_4 : Cert := .top 1 (seq [
    replace_1,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    replace_2,
    replace_3])

def replace_5 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_6 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def replace_7 : Cert := .top 2 (seq [
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_8 : Cert := .top 1 (seq [
    replace_5,
    replace_6,
    replace_7,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1))])

def replace_9 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def replace_10 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .e22 0 1 2 6,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 6 0 1 2,
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 6 0 1 2])

def replace_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 3 1 (.split 2 4 1 (.split
    2 4 3 (.split 4 1 2 (.split 4 1 3 (.e22 1 4 2 3) (.e22 0 1 3 4)) (.un1 1 2 4 0)) (.e13 4 1 2
    3)) (.e22 3 4 1 2)) (.un1 3 1 2 0))),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 3 (.split 4 1 2 (.e22 1 4 2 3) (.split 2 0 4 (.e22 0
    1 2 4) (.split 2 1 4 (.e22 0 1 2 4) (.un1 1 2 4 0)))) (.un1 4 2 3 0)),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 3 5,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .e22 0 1 2 3,
    .e22 0 1 3 5,
    .e22 0 1 2 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3])

def replace_12 : Cert := .top 2 (seq [
    .split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split
    5 1 4 (.e22 1 5 0 4) (.e22 0 1 4 5))) (.un1 0 4 5 2)) (.un1 5 0 4 1)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split
    5 1 4 (.e22 1 5 0 4) (.e22 0 1 4 5))) (.un1 0 4 5 2)) (.un1 5 0 4 1)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4
    2 5 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 6 0 5 (.e22 0 1 5 6) (.split 6 1 5 (.e22 0 1 5 6) (.un1 1
    5 6 0))),
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2])

def replace_13 : Cert := .top 1 (seq [
    replace_9,
    .split 2 1 4 (.split 4 1 0 (.split 4 1 3 (.e22 1 4 0 3) (.split 3 4 0 (.split 3 4 1 (.un1 4 0
    1 3) (.e22 3 4 0 1)) (.e22 1 4 0 3))) (.e22 1 2 0 4)) (.split 2 0 4 (.e22 0 1 2 4) (.un3 4 0
    1 2)),
    replace_10,
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 3 0 (.split
    3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 2 4 0
    (.un1 4 0 1 2) (.split 3 4 0 (.e22 3 4 0 2) (.split 3 2 0 (.split 3 2 1 (.un1 2 0 1 3)
    (.split 3 4 1 (.sad 3 2 4 0 1) (.e22 2 4 1 3))) (.split 3 1 0 (.e22 1 2 0 3) (.split 3 1 4
    (.e22 1 3 0 4) (.split 4 1 0 (.e22 1 4 0 3) (.split 4 1 2 (.sad 4 1 3 0 2) (.split 4 2 0
    (.e22 2 4 0 3) (.split 2 1 4 (.split 3 2 4 (.e22 2 3 0 4) (.un3 4 1 2 3)) (.un1 1 2 4
    0))))))))))) (.e22 3 4 1 2))) (.split 2 4 3 (.split 4 0 2 (.e22 0 4 2 3) (.split 4 1 2
    (.split 2 0 4 (.split 3 1 2 (.split 3 1 4 (.split 2 1 4 (.split 3 1 0 (.split 3 2 0 (.split 3
    2 4 (.split 4 2 0 (.split 2 1 0 (.split 2 4 0 (.un3 0 2 4 1) (.sad 2 1 4 0 3)) (.e22 1 3 0
    2)) (.un1 2 0 4 3)) (.e22 1 2 3 4)) (.e22 1 2 0 3)) (.e22 1 3 0 4)) (.e22 1 3 2 4)) (.split 3
    0 4 (.split 2 3 4 (.split 3 0 2 (.e22 0 3 2 4) (.sad 3 0 1 2 4)) (.e22 0 3 2 4)) (.un3 4 0 1
    3))) (.e22 1 4 2 3)) (.un1 0 2 4 1)) (.un3 2 0 1 4))) (.un1 4 2 3 0))) (.un1 3 0 4 1))) (.un1
    3 1 2 0)),
    replace_11,
    replace_12])

def replace_14 : Cert := .top 0 (seq [
    replace_4,
    replace_8,
    replace_13])

/-- The certificate for `TwoSlot.top_replace`. -/
def replace : Cert := replace_14

/-! ### `TwoSlot.tops_disjoint_of_ne`, if the tops share the exceptional good -/

def disjointA_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointA_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointA_1

def disjointA_3 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointA_4 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointA_3

def disjointA_5 : Cert := .top 0 (seq [
    disjointA_2,
    .e22 0 2 1 3,
    disjointA_4,
    .split 3 0 2 (.split 3 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split
    4 3 2 (.split 3 0 4 (.e22 0 3 2 4) (.un1 0 3 4 1)) (.un3 2 0 3 4)))) (.un1 4 2 3 0)) (.e22 0
    1 2 3),
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 3 0 1 (.split 3 4 1 (.split 4 0 1 (.un3 1 0 4 2) (.split 4 0 3 (.e22 0 4 1 3) (.split
    4 3 1 (.split 3 0 4 (.e22 0 3 1 4) (.un1 0 3 4 1)) (.un3 1 0 3 4)))) (.un1 4 1 3 0)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_6 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointA_7 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointA_6

def disjointA_8 : Cert := .top 0 (seq [
    disjointA_7,
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .e22 0 4 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_9 : Cert := .top 0 (seq [
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointA_10 : Cert := .top 2 (seq [
    disjointA_5,
    .split 3 0 1 (.split 0 3 1 (.un3 1 0 3 2) (.e22 0 3 1 2)) (.split 0 2 1 (.e22 0 2 1 3)
    (.split 0 4 1 (.split 4 2 0 (.e22 2 4 0 1) (.split 0 1 4 (.e22 1 2 0 4) (.split 0 2 4 (.e22 1
    2 0 4) (.un1 2 0 4 1)))) (.e22 2 4 0 1))),
    disjointA_8,
    disjointA_9])

def disjointA_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointA_12 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointA_11

def disjointA_13 : Cert := .top 0 (seq [
    .e13 3 0 1 2,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    disjointA_12,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_14 : Cert := .top 0 (seq [
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 3 1 2,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .split 4 0 2 (.e22 0 4 1 2) (.e22 0 1 2 4),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2
    3 4 1))),
    .split 4 2 5 (.un3 5 2 4 0) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 0 5 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .e22 0 3 1 2,
    .e22 0 5 1 2,
    .e22 0 3 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0])

def disjointA_15 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointA_16 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) disjointA_15

def disjointA_17 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointA_18 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) disjointA_17

def disjointA_19 : Cert := .top 0 (seq [
    disjointA_16,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    disjointA_18,
    .un1 3 1 2 0,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0])

def disjointA_20 : Cert := .top 2 (seq [
    disjointA_13,
    disjointA_14,
    disjointA_19,
    .split 3 0 1 (.split 3 1 0 (.un3 0 1 3 2) (.split 4 0 2 (.split 4 2 0 (.un3 0 2 4 1) (.split
    0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 3 4 1 (.split 3 4 2 (.un1 4 1 2 3) (.split 4 3 1
    (.un3 1 3 4 2) (.split 0 4 2 (.e22 0 4 2 3) (.split 0 3 2 (.split 0 3 1 (.un1 3 1 2 0)
    (.split 0 4 1 (.sad 0 3 4 1 2) (.e22 3 4 0 1))) (.split 0 1 2 (.e22 1 3 0 2) (.split 0 1 4
    (.e22 0 1 2 4) (.split 4 1 2 (.e22 1 4 0 2) (.split 4 1 3 (.sad 4 0 1 2 3) (.split 4 3 2
    (.e22 3 4 0 2) (.split 0 3 4 (.e22 0 3 2 4) (.split 3 1 4 (.un3 4 1 3 0) (.un1 1 3 4
    2)))))))))))) (.e22 0 4 1 3))) (.split 3 4 0 (.split 4 2 3 (.e22 2 4 0 3) (.split 3 2 4
    (.split 4 1 3 (.split 0 1 3 (.split 0 1 4 (.split 0 1 2 (.split 0 3 2 (.split 3 1 2 (.split 3
    1 4 (.split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 0 3 4 (.un1 3 2 4 0) (.e22 1 3 0 4)))
    (.sad 3 1 4 0 2)) (.e22 0 1 3 4)) (.e22 0 1 2 3)) (.e22 1 3 0 2)) (.e22 0 1 2 4)) (.split 0 2
    4 (.split 3 0 4 (.split 0 2 3 (.e22 0 2 3 4) (.sad 0 1 2 3 4)) (.e22 0 2 3 4)) (.un3 4 1 2
    0))) (.e22 1 4 0 3)) (.un3 3 1 2 4)) (.un1 2 3 4 1))) (.un1 4 0 3 2)))) (.un1 0 2 4 1)))
    (.un1 0 1 3 2)])

def disjointA_21 : Cert := .top 1 (seq [
    disjointA_10,
    disjointA_20])

/-- The certificate for `TwoSlot.tops_disjoint_of_ne`, if the tops share the exceptional good. -/
def disjointA : Cert := disjointA_21

/-! ### `TwoSlot.tops_disjoint_of_ne`, if the tops share another good -/

def disjointB_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointB_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_1

def disjointB_3 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointB_4 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_3

def disjointB_5 : Cert := .top 0 (seq [
    disjointB_2,
    .e22 0 2 1 3,
    disjointB_4,
    .split 3 0 2 (.split 3 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split
    4 3 2 (.split 3 0 4 (.e22 0 3 2 4) (.un1 0 3 4 1)) (.un3 2 0 3 4)))) (.un1 4 2 3 0)) (.e22 0
    1 2 3),
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 3 0 1 (.split 3 4 1 (.split 4 0 1 (.un3 1 0 4 2) (.split 4 0 3 (.e22 0 4 1 3) (.split
    4 3 1 (.split 3 0 4 (.e22 0 3 1 4) (.un1 0 3 4 1)) (.un3 1 0 3 4)))) (.un1 4 1 3 0)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_6 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointB_7 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointB_6

def disjointB_8 : Cert := .top 0 (seq [
    disjointB_7,
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .e22 0 4 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_9 : Cert := .top 3 (seq [
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 0 1 4 (.un3 4 0 1 2) (.split 4 2 0 (.un3 0 2 4 3) (.split 0 2 4 (.e22 1 2 0 4) (.un1 2
    0 4 1))),
    .un1 5 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 4 2 3 (.e22 2 4 1 3) (.e22 1 2 3 4),
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_10 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_9

def disjointB_11 : Cert := .top 2 (seq [
    disjointB_5,
    disjointB_8,
    .split 0 1 3 (.un3 3 0 1 2) (.split 0 3 1 (.split 4 2 3 (.un3 3 2 4 1) (.split 4 3 2 (.split
    3 4 0 (.split 4 3 0 (.un3 0 3 4 1) (.split 0 4 1 (.split 0 4 2 (.un1 4 1 2 0) (.split 3 4 2
    (.e22 3 4 0 2) (.split 4 0 1 (.un3 1 0 4 2) (.split 3 0 2 (.split 3 0 1 (.un1 0 1 2 3)
    (.split 3 4 1 (.sad 3 0 4 1 2) (.e22 0 4 1 3))) (.split 3 1 2 (.e22 0 1 2 3) (.split 3 1 4
    (.e22 1 3 2 4) (.split 4 0 2 (.e22 0 4 2 3) (.split 4 1 2 (.e22 1 4 2 3) (.split 3 0 4 (.e22
    0 3 2 4) (.split 4 1 0 (.sad 4 1 3 0 2) (.split 0 1 4 (.un3 4 0 1 3) (.un1 1 0 4
    2)))))))))))) (.e22 3 4 0 1))) (.split 0 4 3 (.split 4 2 0 (.e22 2 4 0 3) (.split 0 2 4
    (.split 4 1 0 (.split 3 1 0 (.split 3 1 4 (.split 0 1 4 (.split 3 0 4 (.split 3 1 2 (.split 0
    1 2 (.split 0 4 2 (.split 3 0 2 (.split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3)) (.e22 0 1 2 3))
    (.sad 0 1 4 2 3)) (.e22 1 3 0 2)) (.e22 1 3 2 4)) (.e22 0 1 3 4)) (.e22 1 3 0 4)) (.split 3 2
    4 (.split 0 3 4 (.split 3 2 0 (.e22 2 3 0 4) (.sad 3 1 2 0 4)) (.e22 2 3 0 4)) (.un3 4 1 2
    3))) (.e22 1 4 0 3)) (.un3 0 1 2 4)) (.un1 2 0 4 1))) (.un1 4 0 3 2))) (.un1 3 2 4 1))) (.un1
    3 0 1 2)),
    disjointB_10])

def disjointB_12 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointB_13 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointB_12

def disjointB_14 : Cert := .top 0 (seq [
    .e13 3 0 1 2,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    disjointB_13,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_15 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointB_16 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) disjointB_15

def disjointB_17 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointB_18 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) disjointB_17

def disjointB_19 : Cert := .top 0 (seq [
    disjointB_16,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    disjointB_18,
    .un1 3 1 2 0,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0])

def disjointB_20 : Cert := .top 0 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 4,
    .e22 0 1 2 4,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .split 4 2 0 (.un3 0 2 4 1) (.split 4 3 0 (.split 3 2 4 (.e22 2 3 0 4) (.split 4 1 3 (.e22 1
    2 3 4) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 1)))) (.un1 3 0 4 1)),
    .split 3 2 5 (.un3 5 2 3 0) (.split 5 1 3 (.e22 1 2 3 5) (.split 5 2 3 (.e22 1 2 3 5) (.un1 2
    3 5 1))),
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .e22 0 5 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointB_21 : Cert := .top 2 (seq [
    disjointB_14,
    disjointB_19,
    disjointB_20,
    .split 4 2 3 (.split 3 2 1 (.split 0 3 1 (.split 0 3 2 (.un1 3 1 2 0) (.e22 0 3 1 2)) (.e22 2
    3 0 1)) (.e22 2 4 1 3)) (.split 3 1 4 (.e22 1 2 3 4) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4
    1)))])

def disjointB_22 : Cert := .top 0 (seq [
    .split 3 1 0 (.split 3 4 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 3 (.e22 1 4 0 3) (.split
    4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.un3 0 1 3 4)))) (.un1 4 0 3 1)) (.e22 1
    2 0 3),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .e22 0 2 1 4,
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .e22 0 2 1 4,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .e22 0 2 1 4,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .split 4 1 0 (.un3 0 1 4 2) (.split 4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.split 3 2 4 (.e22 1
    2 3 4) (.un3 4 1 2 3))) (.un1 3 0 4 2)),
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointB_23 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e13 2 1 3 4,
    .un1 5 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def disjointB_24 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_23

def disjointB_25 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 1 2 3 4,
    .e13 1 2 3 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def disjointB_26 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_25

def disjointB_27 : Cert := .top 3 (seq [
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_24,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    disjointB_26,
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def disjointB_28 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_27

def disjointB_29 : Cert := .top 4 (seq [
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .e13 3 1 2 4,
    .e22 1 2 3 4,
    .un1 5 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4])

def disjointB_30 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_29

def disjointB_31 : Cert := .top 3 (seq [
    .split 0 4 3 (.split 4 0 2 (.split 4 0 3 (.un3 3 0 4 2) (.e22 0 4 2 3)) (.un1 0 2 4 3)) (.un1
    4 0 3 1),
    .split 4 2 0 (.un3 0 2 4 3) (.split 0 1 4 (.e22 1 2 0 4) (.split 0 2 4 (.e22 1 2 0 4) (.un1 2
    0 4 1))),
    .un1 5 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    disjointB_30,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_32 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_31

def disjointB_33 : Cert := .top 3 (seq [
    .split 0 4 3 (.split 4 0 2 (.split 4 0 3 (.un3 3 0 4 2) (.e22 0 4 2 3)) (.e22 0 4 2 3)) (.un1
    4 0 3 1),
    .un1 4 1 2 3,
    .split 5 2 0 (.un3 0 2 5 3) (.split 0 1 5 (.e22 1 2 0 5) (.split 0 2 5 (.e22 1 2 0 5) (.un1 2
    0 5 1))),
    .un1 6 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .e22 1 2 3 4,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 2 4 (.un3 4 2 5 3) (.split 4 2 5 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .split 5 2 6 (.un3 6 2 5 3) (.split 6 1 5 (.e22 1 2 5 6) (.split 6 2 5 (.e22 1 2 5 6) (.un1 2
    5 6 1))),
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .e22 1 2 3 4,
    .e22 1 2 3 6,
    .e22 1 2 3 4,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3])

def disjointB_34 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_33

def disjointB_35 : Cert := .top 2 (seq [
    .split 0 2 3 (.un3 3 0 2 1) (.split 0 3 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    3 4 0 (.split 4 3 0 (.un3 0 3 4 2) (.split 0 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 0 4 1
    (.un1 4 1 2 0) (.split 3 4 1 (.e22 3 4 0 1) (.split 3 0 1 (.split 3 0 2 (.un1 0 1 2 3)
    (.split 3 4 2 (.sad 3 0 4 1 2) (.e22 0 4 2 3))) (.split 3 2 1 (.e22 0 2 1 3) (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 0 1 (.e22 0 4 1 3) (.split 4 2 1 (.e22 2 4 1 3) (.split 3 0 4 (.e22
    0 3 1 4) (.split 4 2 0 (.sad 4 2 3 0 1) (.split 0 2 4 (.un3 4 0 2 3) (.un1 2 0 4
    1)))))))))))) (.e22 3 4 0 2))) (.split 0 4 3 (.split 4 1 0 (.e22 1 4 0 3) (.split 4 2 0
    (.split 0 1 4 (.split 3 2 0 (.split 3 2 4 (.split 0 2 4 (.split 3 0 4 (.split 3 2 1 (.split 0
    2 1 (.split 0 4 1 (.split 3 0 1 (.split 4 0 1 (.un3 1 0 4 2) (.un1 0 1 4 3)) (.e22 0 2 1 3))
    (.sad 0 2 4 1 3)) (.e22 2 3 0 1)) (.e22 2 3 1 4)) (.e22 0 2 3 4)) (.e22 2 3 0 4)) (.split 3 1
    4 (.split 0 3 4 (.split 3 1 0 (.e22 1 3 0 4) (.sad 3 1 2 0 4)) (.e22 1 3 0 4)) (.un3 4 1 2
    3))) (.e22 2 4 0 3)) (.un1 1 0 4 2)) (.un3 0 1 2 4))) (.un1 4 0 3 1))) (.un1 3 1 4 2))) (.un1
    3 0 2 1)),
    disjointB_22,
    disjointB_28,
    .split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split 5 2 3 (.un3 3 2 5 1) (.split 5 3 2 (.split
    3 5 4 (.split 5 3 4 (.un3 4 3 5 1) (.split 4 5 1 (.split 4 5 2 (.un1 5 1 2 4) (.split 5 4 1
    (.un3 1 4 5 2) (.split 3 5 2 (.e22 3 5 2 4) (.split 3 4 2 (.split 3 4 1 (.un1 4 1 2 3)
    (.split 3 5 1 (.sad 3 4 5 1 2) (.e22 4 5 1 3))) (.split 3 1 2 (.e22 1 4 2 3) (.split 3 1 5
    (.e22 1 3 2 5) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.sad 5 1 3 2 4) (.split 5 4 2
    (.e22 4 5 2 3) (.split 3 4 5 (.e22 3 4 2 5) (.split 4 1 5 (.un3 5 1 4 3) (.un1 1 4 5
    2)))))))))))) (.e22 3 5 1 4))) (.split 4 5 3 (.split 5 2 4 (.e22 2 5 3 4) (.split 4 2 5
    (.split 5 1 4 (.split 3 1 4 (.split 3 1 5 (.split 3 1 2 (.split 3 4 2 (.split 4 1 2 (.split 4
    1 5 (.split 4 5 2 (.split 5 4 2 (.un3 2 4 5 1) (.split 3 4 5 (.un1 4 2 5 3) (.e22 1 4 3 5)))
    (.sad 4 1 5 2 3)) (.e22 1 3 4 5)) (.e22 1 3 2 4)) (.e22 1 4 2 3)) (.e22 1 3 2 5)) (.split 3 2
    5 (.split 4 3 5 (.split 3 2 4 (.e22 2 3 4 5) (.sad 3 1 2 4 5)) (.e22 2 3 4 5)) (.un3 5 1 2
    3))) (.e22 1 5 3 4)) (.un3 4 1 2 5)) (.un1 2 4 5 1))) (.un1 5 3 4 2))) (.un1 3 2 5 1))) (.un1
    3 1 4 2)),
    disjointB_32,
    disjointB_34])

def disjointB_36 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .split 0 4 2 (.split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3)) (.un1
    4 0 2 1),
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .e22 1 2 3 5,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_37 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_36

def disjointB_38 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 3 1 2 4,
    .un1 5 2 3 4,
    .e22 1 2 3 4,
    .e22 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 2 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4])

def disjointB_39 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_38

def disjointB_40 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_39,
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_41 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_40

def disjointB_42 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 3 5 (.un3 5 3 4 2) (.split 5 1 4 (.e22 1 3 4 5) (.split 5 3 4 (.e22 1 3 4 5) (.un1 3
    4 5 1))),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def disjointB_43 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_42

def disjointB_44 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e13 1 2 3 4,
    .e13 1 2 3 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 3 1 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def disjointB_45 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_44

def disjointB_46 : Cert := .top 4 (seq [
    .e22 0 4 1 3,
    .e22 0 4 1 3,
    .e22 0 4 1 3,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 2 1 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .e13 2 1 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def disjointB_47 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_46

def disjointB_48 : Cert := .top 3 (seq [
    .e22 1 4 2 3,
    .split 0 2 3 (.split 0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 2 4 1 3) (.e22 0
    2 3 4))) (.e22 2 4 0 3)) (.un1 2 0 3 1),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 0 1 3 (.split 0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 1 4 2 3) (.e22 0
    1 3 4))) (.e22 1 4 0 3)) (.un1 1 0 3 2),
    .e22 1 4 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_45,
    .e22 1 4 2 3,
    disjointB_47,
    .split 4 3 2 (.split 4 5 2 (.split 5 3 2 (.un3 2 3 5 1) (.split 5 3 4 (.e22 3 5 2 4) (.split
    5 4 2 (.split 4 3 5 (.e22 3 4 2 5) (.un1 3 4 5 1)) (.un3 2 3 4 5)))) (.un1 5 2 4 3)) (.e22 1
    3 2 4),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 5 1 (.split 4 5 2 (.un1 5 1 2 4) (.split 4 5 3 (.e22 4
    5 2 3) (.split 5 1 3 (.e22 1 5 3 4) (.un1 1 3 5 2)))) (.un1 5 1 4 3)),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_49 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_48

def disjointB_50 : Cert := .top 2 (seq [
    disjointB_37,
    .split 0 2 3 (.split 3 2 1 (.split 3 2 4 (.e22 2 3 1 4) (.split 4 3 1 (.split 4 3 2 (.un1 3 1
    2 4) (.e22 3 4 1 2)) (.e22 2 3 1 4))) (.e22 0 2 1 3)) (.split 0 1 3 (.e22 1 2 0 3) (.un3 3 1
    2 0)),
    disjointB_41,
    disjointB_43,
    disjointB_49,
    .split 4 1 3 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 5 3 2 (.split 3 5 1 (.split 3
    5 2 (.un3 2 3 5 1) (.e22 3 5 1 2)) (.e22 3 5 1 2)) (.e22 1 3 2 5))) (.e22 1 4 2 3)) (.split 3
    1 4 (.e22 1 2 3 4) (.un1 1 3 4 2))])

def disjointB_51 : Cert := .top 1 (seq [
    disjointB_11,
    disjointB_21,
    disjointB_35,
    disjointB_50])

/-- The certificate for `TwoSlot.tops_disjoint_of_ne`, if the tops share another good. -/
def disjointB : Cert := disjointB_51

/-! ### `TwoSlot.top_step_exceptional` -/

def stepS_1 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def stepS_2 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) stepS_1

def stepS_3 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def stepS_4 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) stepS_3

def stepS_5 : Cert := .top 2 (seq [
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    stepS_2,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    stepS_4,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def stepS_6 : Cert := .sink 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3))]) stepS_5

def stepS_7 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def stepS_8 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_7

def stepS_9 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def stepS_10 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_9

def stepS_11 : Cert := .top 1 (seq [
    stepS_6,
    stepS_8,
    stepS_10])

def stepS_12 : Cert := .top 2 (seq [
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def stepS_13 : Cert := .sink 2 (seq [
    .un3 3 0 2 1,
    .un3 3 0 2 1,
    .un3 3 0 2 1,
    .un3 3 0 2 1]) stepS_12

def stepS_14 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def stepS_15 : Cert := .sink 2 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3]) stepS_14

def stepS_16 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_17 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_16

def stepS_18 : Cert := .top 1 (seq [
    stepS_13,
    stepS_15,
    stepS_17])

def stepS_19 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_20 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_19

def stepS_21 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_22 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_21

def stepS_23 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_24 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_23

def stepS_25 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.e22 0 2 3 5) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 3 (.split 2 1 5 (.e22 1
    2 3 5) (.e31 5 0 1 2)) (.e22 0 1 2 3))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2)))])

def stepS_26 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_25

def stepS_27 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 2 3 0,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 0 5 (.e22 0 4 3 5) (.split
    4 2 5 (.un3 5 2 4 3) (.split 4 5 2 (.split 5 0 4 (.e22 0 5 2 4) (.split 5 2 4 (.e22 0 2 4 5)
    (.un1 2 4 5 1))) (.un1 5 2 4 3))))),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_28 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3)]) stepS_27

def stepS_29 : Cert := .top 3 (seq [
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def stepS_30 : Cert := .sink 3 (seq [
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2]) stepS_29

def stepS_31 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    stepS_28,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    stepS_30,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0))])

def stepS_32 : Cert := .sink 2 (seq [
    stepS_20,
    stepS_22,
    stepS_24,
    stepS_26]) stepS_31

def stepS_33 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 2 1 4 (.e22 1 2 0 4) (.split 4 0 2 (.un3 2 0 4 1) (.split 4 1 2 (.split 1 0 4 (.e22 0
    1 2 4) (.e31 4 0 1 2)) (.un1 1 2 4 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split
    5 4 1 (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5 1)) (.e22 2 4 1 5)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 2 (.split 5 2 4 (.un3 4 2 5 0) (.split 5 4 2 (.split 4 2 5 (.split 4 5 2 (.un3 2 4
    5 1) (.split 2 1 4 (.e22 1 2 4 5) (.e22 1 5 2 4))) (.un1 2 4 5 1)) (.un1 4 2 5 0))) (.un1 1 2
    5 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_34 : Cert := .sink 2 (seq [
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2)]) stepS_33

def stepS_35 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_36 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_35

def stepS_37 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_38 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_37

def stepS_39 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_40 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_39

def stepS_41 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2)))])

def stepS_42 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_41

def stepS_43 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 3) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.un1 5
    0 1 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_44 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_43

def stepS_45 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_46 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_45

def stepS_47 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 2 6 (.e22 2 4 3 6) (.split 4 6 1 (.split 6 1 4 (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))
    (.un1 1 4 6 0)) (.un1 6 1 4 3))))),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4
    3 5 0) (.e31 4 1 3 5)) (.un1 1 4 5 0))),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_48 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_47

def stepS_49 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_50 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_49

def stepS_51 : Cert := .top 2 (seq [
    stepS_44,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.e22 2
    5 0 1),
    stepS_46,
    .split 1 0 5 (.e22 0 1 2 5) (.split 1 5 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0
    3 2 5) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 2 0 (.split 3 5 0
    (.split 5 0 3 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 3 (.e22 1 5 0 3) (.e22 0 1 3 5)))
    (.un1 0 3 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1)))))) (.e22 2 5 0 1)),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 5 (.un3 5 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 5 (.sad 3 0 2 1 5) (.split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    stepS_48,
    stepS_50,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1
    4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 2 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0)
    (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split 5 3 2 (.split 3 2 5 (.split
    4 2 5 (.split 4 3 1 (.split 4 3 5 (.split 5 3 1 (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 5
    (.un3 5 3 4 2) (.sad 3 2 4 1 5))) (.e13 3 1 2 5)) (.sad 4 2 3 1 5)) (.e13 3 1 2 4)) (.e22 1 2
    4 5)) (.un1 2 3 5 1)) (.un1 3 2 5 0))))) (.un1 1 4 5 0)) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 4 1 3 2))) (.un1 3 1 2 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def stepS_52 : Cert := .sink 2 (seq [
    stepS_36,
    stepS_38,
    stepS_40,
    stepS_42]) stepS_51

def stepS_53 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5
    (.split 4 2 5 (.sad 4 2 3 1 5) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.un1 1 2 5 0))) (.un3 1 2
    3 4)) (.e22 1 2 3 4)))) (.un1 1 2 4 0),
    .e13 5 1 2 3,
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .e22 1 5 2 3,
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e22 1 5 2 3,
    .split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 4 1 5 (.split 4 2 5
    (.e22 2 4 1 5) (.split 4 1 3 (.un1 1 3 5 4) (.split 4 2 3 (.sad 4 1 2 3 5) (.e22 1 2 3 4))))
    (.un1 1 4 5 0)) (.e22 2 4 1 5))))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.e22 3
    6 1 2),
    .e22 1 5 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 4 3 (.split 4 1 5 (.e22 1 4 3 5) (.un1 1 4 5 0)) (.un1 4 3 5
    0)))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 4 2 5 (.sad 4
    2 3 1 5) (.un3 5 2 3 4))) (.un3 1 2 3 4)),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.un1 6
    1 2 3),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 6 (.e22 1 5 2 6) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.split 5 6 1 (.split 5 6 3
    (.split 6 1 5 (.e22 1 6 3 5) (.un1 1 5 6 0)) (.sad 5 2 6 1 3)) (.e22 2 6 1 5)) (.un1 2 3 5
    1))))) (.un1 1 2 5 0)) (.un1 6 1 2 3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_54 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_53

def stepS_55 : Cert := .top 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split
    3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2) (.split 4 0 3
    (.e22 0 4 2 3) (.split 1 3 0 (.split 3 0 4 (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 4 (.sad 3
    1 2 0 4) (.sad 3 0 1 2 4))) (.un1 0 3 4 2)) (.e22 2 3 0 1)))) (.un1 0 1 4 2)) (.un1 4 2 3
    0)))) (.un1 2 0 3 1)) (.e22 0 1 2 3)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.un3 5
    0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split 5 2 3 (.un3 3 2 5 0)
    (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 2 5 (.sad 3 0 2 1 5) (.un1 2 3 5 1))
    (.un1 0 1 3 2))))) (.un1 2 0 3 1)) (.e22 0 1 2 3)))) (.un1 3 1 2 0)),
    .split 1 6 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 6 0 (.split
    6 1 0 (.un3 0 1 6 2) (.split 6 1 4 (.e22 1 6 0 4) (.un1 1 4 6 0))) (.e22 1 6 0 4)))) (.e22 2
    6 0 1),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    stepS_54,
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split 3 2 5 (.e22 2
    3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 4 6 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 2 1 4
    (.e22 1 2 4 6) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2
    4 1 5) (.split 4 2 6 (.split 4 5 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5 (.sad 4 1 2 5
    6) (.un1 1 4 5 0))) (.e22 1 5 2 4)) (.e22 1 2 4 6)))) (.un1 1 2 4 0)) (.e22 4 6 1 2))) (.un1
    4 2 6 0)))) (.un1 1 4 6 0))) (.un1 1 2 5 0)) (.un1 6 1 4 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_56 : Cert := .sink 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2)))])
  stepS_55

def stepS_57 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5
    1 2) (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 0 4)
    (.sad 5 0 1 2 4)) (.un1 1 2 5 0))) (.un1 0 4 5 2))) (.un1 0 1 5 2)) (.un1 5 0 4 1))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 6 0 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 0 2 6 (.e22 0
    2 1 6) (.e31 6 0 1 2))) (.un1 0 1 6 2)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 6 (.un3 6 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 6 (.sad 3 0 2 1 6) (.split 6 2 3 (.un3 3 2 6 0) (.un1 2 3 6 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4
    (.un3 4 2 5 0) (.split 3 2 4 (.split 3 4 2 (.un3 2 3 4 1) (.split 4 1 3 (.e31 3 1 2 4)
    (.split 4 3 1 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.e22 2 3 1 4) (.split
    3 4 5 (.sad 3 1 4 2 5) (.split 3 5 1 (.split 3 5 4 (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 4
    (.un3 4 3 5 0) (.split 5 4 3 (.split 3 2 5 (.sad 3 2 4 1 5) (.split 4 2 5 (.e22 2 4 3 5)
    (.split 4 3 5 (.e22 2 3 4 5) (.un1 3 4 5 1)))) (.un1 4 3 5 0)))) (.sad 3 2 5 1 4)) (.e22 2 5
    1 3))))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3 4 1)))) (.un1 1 2 5 0)) (.e22 1 3 2
    4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 1 2 (.split 4 2 3 (.split 4 2 5 (.un3 5 2
    4 1) (.split 4 3 2 (.un3 2 3 4 1) (.split 5 1 4 (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4)
    (.split 4 1 3 (.un1 1 2 3 4) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0))))))) (.un1 2 3 4
    1)) (.un1 1 2 4 0)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1
    (.split 3 2 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.split 4 3 1 (.split
    4 3 6 (.split 1 4 6 (.split 4 1 6 (.un3 6 1 4 2) (.sad 4 1 3 2 6)) (.e22 2 4 1 6)) (.sad 4 2
    3 1 6)) (.un3 1 2 3 4)) (.un1 2 4 6 1))) (.un1 1 2 4 0)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))))
    (.un1 2 3 4 1)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 6 2 1 (.un3 1
    2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 1 (.split 3 2 6 (.e22 2 3 1 6) (.un1 2 3 6
    1)) (.e22 2 4 1 3)))) (.un1 2 3 4 1))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 6 (.un3 6
    1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3)
    (.split 4 3 2 (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 4 (.split 3 2 6 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 3 1 2 (.split 3 2 1 (.e22 2 3 1 4)
    (.split 3 4 6 (.sad 3 1 4 2 6) (.sad 3 2 4 1 6))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3
    6 1)) (.un1 2 3 4 1))) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))) (.un1 3 1 2 0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split
    3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2
    (.split 4 5 2 (.split 5 1 2 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 4 1 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 3 (.e31 3 1 2 5)
    (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 3 (.sad 5 1 4 2 3) (.split 3 1 2 (.split 3 4 5 (.sad
    3 1 4 2 5) (.un1 4 3 5 0)) (.e22 1 4 2 3)))))))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 5 2 4
    1)) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 2 3 1 (.split 3 5 1 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 3 2 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 5
    (.un3 5 2 6 1) (.split 6 3 2 (.split 3 2 6 (.split 5 2 6 (.split 5 3 1 (.split 5 3 6 (.split
    6 3 1 (.split 3 2 1 (.e22 2 3 1 6) (.split 3 5 6 (.un3 6 3 5 2) (.sad 3 2 5 1 6))) (.e13 3 1
    2 6)) (.sad 5 2 3 1 6)) (.e13 3 1 2 5)) (.e22 1 2 5 6)) (.un1 2 3 6 1)) (.un1 3 2 6 0)))))
    (.un1 1 5 6 0)) (.un1 3 2 5 0)))) (.un1 5 1 3 2)) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 1 7 (.un3 7 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 7 1 5 (.split 7 2 5
    (.un3 5 2 7 1) (.split 2 1 5 (.e22 1 2 5 6) (.split 2 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 7 (.split 5 6 2 (.e22 5 6 1 2) (.split 5 6 7 (.sad 5 1 6 2 7) (.sad 5 2 6
    1 7))) (.e22 1 2 5 7))) (.un1 1 2 5 0)) (.e22 5 6 1 2)))) (.un1 1 5 7 0)) (.un1 5 2 6 1))))
    (.un1 1 5 6 0)) (.un1 6 1 5 2)))])

def stepS_58 : Cert := .sink 2 (seq [
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2)]) stepS_57

def stepS_59 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 1 3 (.un3 3 1 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 6 1 (.split 4 6 3
    (.split 6 1 4 (.e22 1 6 3 4) (.un1 1 4 6 0)) (.sad 4 2 6 1 3)) (.e22 2 6 1 4)) (.un1 2 3 4
    1))))) (.un1 1 2 4 0)) (.un1 6 1 2 3)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def stepS_60 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_59

def stepS_61 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    stepS_60,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 3 4 2 (.split 4 1 2 (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 1) (.split 4 3 6 (.sad 4 1 3 2 6) (.split 4 6 1 (.split 6 2 1
    (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.split 4 2 6 (.sad 4 2 3 1 6) (.un1 2 4 6 1))))
    (.e22 2 6 1 4)))) (.un1 3 1 4 2)))) (.un1 1 2 4 0)) (.un1 4 2 3 0),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 3 (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    5))) (.un1 1 4 5 0)) (.un1 2 3 4 1)))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split
    4 2 3 (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    6))) (.un1 1 4 6 0)) (.un1 2 3 4 1)))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.e31 4 1 2 6))) (.un1 1 4 6 0))])

def stepS_62 : Cert := .sink 2 (seq [
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2))]) stepS_61

def stepS_63 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split
    6 4 1 (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6 1)) (.e22 2 4 1 6)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))])

def stepS_64 : Cert := .sink 2 (seq [
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2)))]) stepS_63

def stepS_65 : Cert := .top 1 (seq [
    stepS_32,
    stepS_34,
    stepS_52,
    stepS_56,
    stepS_58,
    stepS_62,
    stepS_64])

def stepS_66 : Cert := .top 0 (seq [
    stepS_11,
    stepS_18,
    stepS_65])

/-- The certificate for `TwoSlot.top_step_exceptional`. -/
def stepS : Cert := stepS_66

/-! ### `TwoSlot.no_shared` -/

def shared_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def shared_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_1

def shared_3 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def shared_4 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_3

def shared_5 : Cert := .top 2 (seq [
    shared_2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    shared_4,
    .un1 3 0 1 2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def shared_6 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def shared_7 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) shared_6

def shared_8 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    shared_7,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_9 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .e22 0 1 2 3,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 4 1 2 (.e22 1 4 0 2) (.e22 0 1 2 4),
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def shared_10 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def shared_11 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_10

def shared_12 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .e13 3 0 1 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 3 2 4,
    .un1 3 2 4 0,
    .un1 3 2 4 0,
    .un1 5 2 3 4,
    .un1 3 2 4 0,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 3 2 4,
    .un1 3 2 4 0,
    .un1 3 2 4 0,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def shared_13 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_12

def shared_14 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e13 1 0 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_13,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .split 4 1 2 (.e22 1 4 2 3) (.split 4 1 3 (.e13 1 2 3 4) (.un1 1 3 4 0)),
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def shared_15 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_14

def shared_16 : Cert := .top 4 (seq [
    .e22 0 1 2 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e13 1 0 2 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .un1 1 3 4 0,
    .un1 1 3 4 0,
    .un1 5 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .un1 1 3 4 0,
    .un1 1 3 4 0,
    .un1 2 1 3 4,
    .un1 1 3 4 0,
    .un1 5 1 2 4])

def shared_17 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_16

def shared_18 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 0))),
    shared_17,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 0))),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_19 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_18

def shared_20 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_21 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_20

def shared_22 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .e22 1 2 3 4,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .e22 1 2 3 4,
    .e22 1 2 3 6,
    .e22 1 2 3 4,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3])

def shared_23 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_22

def shared_24 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def shared_25 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_24

def shared_26 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 1 0 (.split 3 4 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 3 (.e22 1 4 0 3) (.split
    4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.un3 0 1 3 4)))) (.un1 4 0 3 1)) (.e22 1
    2 0 3),
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    .split 3 0 1 (.e22 0 3 1 2) (.un1 0 1 3 2),
    shared_11,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 1 (.e22 0 3 1 2) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    shared_15,
    .split 4 1 3 (.un3 3 1 4 2) (.split 5 3 2 (.split 3 1 4 (.split 3 4 5 (.split 4 3 5 (.un3 5 3
    4 2) (.split 5 3 4 (.split 5 4 2 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 5 2 (.un3 2 4 5 0)
    (.split 4 5 3 (.split 5 4 3 (.un3 3 4 5 0) (.split 3 5 2 (.split 4 1 2 (.sad 4 1 5 2 3)
    (.split 4 3 2 (.split 3 1 2 (.e22 1 3 2 4) (.sad 3 1 5 2 4)) (.un3 2 3 5 4))) (.e22 4 5 2
    3))) (.un1 5 3 4 2)))) (.e22 3 4 2 5)) (.un1 3 4 5 0))) (.split 5 4 3 (.split 4 1 5 (.e22 1 4
    3 5) (.split 4 5 3 (.un3 3 4 5 0) (.split 5 1 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1)
    (.un1 5 3 4 2)) (.e22 1 3 4 5)) (.un1 1 4 5 0)))) (.un1 4 3 5 1))) (.un1 1 3 4 0)) (.un1 3 2
    5 0)),
    shared_19,
    shared_21,
    shared_23,
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    shared_25,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def shared_27 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 1 0 2 3,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.e13 2 1 3 4)) (.un1 2 1 4 0),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1 1 3 4 0),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_28 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_27

def shared_29 : Cert := .top 4 (seq [
    .e22 0 1 2 4,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .e13 1 0 2 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 3 1 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def shared_30 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_29

def shared_31 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_30,
    .e22 1 4 2 3,
    .split 4 2 1 (.split 4 2 3 (.e22 2 4 1 3) (.e13 2 1 3 4)) (.un1 2 1 4 0),
    .split 4 2 1 (.split 4 2 3 (.e22 2 4 1 3) (.split 4 2 5 (.un3 5 2 4 3) (.split 5 2 3 (.split
    5 2 4 (.un1 2 3 4 5) (.un1 2 4 5 0)) (.un1 2 3 5 1)))) (.un1 2 1 4 0),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1 4 2 3) (.un1 1 3 4 0)),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_32 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_31

def shared_33 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e22 0 3 1 2,
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    shared_28,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5
    1 2 4))),
    shared_32,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.split 4 1 5 (.e22 1
    4 2 5) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.un3 5 1 2 4)))) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def shared_34 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 3 1 5 (.split
    4 1 5 (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1) (.sad 4 1 3 2 5)) (.e22 1 4 3 5)) (.split 4
    2 5 (.e22 1 2 4 5) (.un3 5 1 2 4))) (.un1 1 3 5 0))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 2 3 (.e22 1 2 3 4) (.split
    3 1 4 (.e22 1 2 3 4) (.un1 1 3 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 1 (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un1 3 1 2 4) (.split 5 1 4
    (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4) (.split 3 1 4 (.split 3 2 1 (.split 3 4 1 (.un3 1
    3 4 0) (.split 4 1 5 (.split 4 2 5 (.split 3 4 5 (.split 3 2 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.e22 2 3 4 5)) (.sad 3 2 4 1 5)) (.split 3 1 5 (.sad 3 1 4 2 5) (.split 3 2 5 (.sad 3 1 2 4
    5) (.un3 5 1 2 3)))) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.e22 2 4 1 3)) (.un1 1 3 4 0)))))
    (.e22 2 3 1 4)) (.un3 3 1 2 4)) (.un1 2 1 4 0)))) (.un1 4 2 3 1)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 2 3 (.un3 3 2 5 0) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 2 5 (.split 3 4 1 (.split 4 1 3
    (.split 4 3 1 (.un3 1 3 4 0) (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 1) (.split 4 2 5 (.e22 2
    4 3 5) (.sad 4 2 3 1 5))) (.split 4 1 5 (.sad 4 1 3 2 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.un3
    5 1 2 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3)) (.un1 2 3 5 1)))) (.un1 3 2 4 0))) (.un1 2 1 4
    0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 2 6 (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.sad 4 1 2 3 6) (.un1 1 3 4
    0))) (.un1 3 2 4 0)) (.un3 6 1 2 4)))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)))) (.un1 4 2 3 1)),
    .split 5 2 3 (.un3 3 2 5 0) (.split 3 1 5 (.e22 1 2 3 5) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2
    3 5 1))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)))) (.un1 4 2 3 1)),
    .split 6 2 3 (.un3 3 2 6 0) (.split 3 1 6 (.e22 1 2 3 6) (.split 3 2 6 (.e22 1 2 3 6) (.un1 2
    3 6 1))),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 1) (.e22 1 2 4 6)) (.un1
    1 4 6 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 7 (.e22 1 4 2 7) (.split 4 2 7 (.e22 1 2 4 7) (.un3 7
    1 2 4))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def shared_35 : Cert := .top 1 (seq [
    shared_5,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    shared_8,
    shared_9,
    shared_26,
    shared_33,
    shared_34])

def shared_36 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def shared_37 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_36

def shared_38 : Cert := .top 2 (seq [
    shared_37,
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .e22 0 1 2 4,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_39 : Cert := .top 2 (seq [
    .split 3 0 2 (.e22 0 3 1 2) (.e22 0 1 2 3),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 0 3 (.e22 0 2 3 4) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 0))),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def shared_40 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def shared_41 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_40

def shared_42 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def shared_43 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) shared_42

def shared_44 : Cert := .top 2 (seq [
    shared_41,
    .e22 0 3 1 2,
    shared_43,
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_45 : Cert := .top 4 (seq [
    .un1 3 1 4 0,
    .e22 0 1 3 4,
    .un1 3 1 4 0,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .un1 5 1 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def shared_46 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_45

def shared_47 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 2 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 2 1 (.e22 2 4 1 3) (.split 4 2 3 (.e13 2 1 3 4) (.un1 2 3 4 0)),
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    shared_46,
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def shared_48 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_47

def shared_49 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.e13 1 2 3 4)) (.un1 1 2 4 0),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e31 3 1 2 4) (.e22 1 2 3 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e31 3 1 2 4) (.un1 2 3 4 0)),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_50 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_49

def shared_51 : Cert := .top 2 (seq [
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    shared_48,
    .split 4 1 3 (.un3 3 1 4 0) (.split 5 2 3 (.un3 3 2 5 1) (.split 5 3 2 (.split 3 2 5 (.split
    3 5 2 (.un3 2 3 5 0) (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 2) (.split 5 4 3 (.split 4 1 5
    (.e22 1 4 3 5) (.split 4 5 3 (.un3 3 4 5 0) (.split 5 1 4 (.split 3 5 4 (.split 5 3 4 (.un3 4
    3 5 1) (.split 3 1 4 (.e22 1 3 4 5) (.split 5 1 2 (.split 5 1 3 (.un1 1 3 4 5) (.split 3 1 2
    (.sad 3 1 5 2 4) (.e22 1 5 2 3))) (.sad 5 1 3 2 4)))) (.un1 5 3 4 2)) (.un1 1 4 5 0)))) (.un1
    4 3 5 1))) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 5 3 (.split 5 2 4 (.e22 2 5 3
    4) (.e22 2 3 4 5)) (.un1 5 3 4 2))) (.un1 3 4 5 0)))) (.un1 2 3 5 0)) (.un1 3 2 5 1))),
    shared_50,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 5 2 3 (.un3 3 2 5 1) (.split 3 2 5 (.split
    4 2 5 (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.sad 4 2 3 1 5)) (.e22 2 4 3 5)) (.split 4
    1 5 (.e22 1 2 4 5) (.un3 5 1 2 4))) (.un1 2 3 5 0))) (.un1 3 1 4 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.e22 1 2 4 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 2 3 (.un3 3 2 5 1) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2
    3 5 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.e22 1 2 4 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def shared_52 : Cert := .top 4 (seq [
    .e13 2 0 1 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .e22 0 2 1 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 2 3 4 0,
    .un1 5 2 3 4,
    .e22 1 2 3 4,
    .un1 2 3 4 0,
    .un1 1 2 3 4,
    .un1 2 3 4 0,
    .un1 1 2 3 4,
    .un1 2 3 4 0,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .un1 2 3 4 0,
    .un1 5 1 2 4])

def shared_53 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_52

def shared_54 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 3 2,
    .un1 4 0 3 2,
    .un1 4 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_53,
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_55 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_54

def shared_56 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 3 5 (.un3 5 3 4 2) (.split 5 1 4 (.e22 1 3 4 5) (.split 5 3 4 (.e22 1 3 4 5) (.un1 3
    4 5 0))),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_57 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_56

def shared_58 : Cert := .top 4 (seq [
    .un1 1 2 4 0,
    .e22 0 1 3 4,
    .e22 0 4 1 3,
    .e22 0 2 1 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def shared_59 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_58

def shared_60 : Cert := .top 3 (seq [
    .e22 0 3 2 4,
    .e22 0 3 2 4,
    .e22 0 3 2 4,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 2 (.split 4 1 3 (.e22 1 4 2 3) (.e13 1 2 3 4)) (.un1 1 2 4 0),
    .e22 1 4 2 3,
    shared_59,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.un1 2 3 4 0)),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 2 (.split 4 1 5 (.un3 5 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 4 3 5 (.sad 4 1 3 2 5) (.sad 4 2 3 1 5))) (.e22 2
    3 1 4)) (.un3 5 1 2 4)))) (.un1 1 2 4 0),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_61 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_60

def shared_62 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    shared_55,
    shared_57,
    shared_61,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 4 (.un3 4 2 5 1) (.split 3 2 4 (.split 3 4 2
    (.un3 2 3 4 0) (.split 4 1 3 (.split 4 2 5 (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split
    4 1 5 (.split 3 4 5 (.split 3 1 5 (.split 4 3 5 (.un3 5 3 4 2) (.e22 1 3 4 5)) (.sad 3 1 4 2
    5)) (.split 3 1 5 (.split 3 2 5 (.sad 3 2 4 1 5) (.sad 3 1 2 4 5)) (.un3 5 1 4 3))) (.sad 4 1
    2 3 5))) (.un3 2 1 4 3)) (.un1 2 4 5 0)) (.un3 3 1 2 4))) (.un1 2 3 4 0))) (.e22 1 3 2 4))))
    (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2
    5 1 3) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2 3 5 0)))) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def shared_63 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.un3 3 1 4 0) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .e22 1 5 2 3,
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .e22 1 5 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 5 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_64 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_63

def shared_65 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    shared_64,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 2 (.un1 3 1 2 4) (.split 5 1 3 (.un3 3 1 5 0) (.split 3 1 5 (.split 4 2 5
    (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 1) (.split 4 1 5 (.e22 1 4 3 5) (.sad 4 1 3 2 5)))
    (.sad 4 2 3 1 5)) (.split 4 1 5 (.sad 4 1 2 3 5) (.un3 5 1 2 4))) (.un1 1 3 5 2)))) (.un1 3 1
    4 0)) (.un3 3 1 2 4)))) (.un1 1 2 4 0),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 2 5 (.e22 2
    4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0)))) (.un3 3
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def shared_66 : Cert := .top 1 (seq [
    shared_38,
    shared_39,
    shared_44,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1)),
    shared_51,
    shared_62,
    shared_65])

def shared_67 : Cert := .top 0 (seq [
    shared_35,
    shared_66])

/-- The certificate for `TwoSlot.no_shared`. -/
def shared : Cert := shared_67

/-! ### `TwoSlot.no_single` -/

def single_1 : Cert := .top 2 (seq [
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 1))),
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def single_2 : Cert := .sink 2 (seq [
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 2 4 1 (.un1 4 0 1 2) (.e22 2 4 0 1),
    .split 2 5 1 (.un1 5 0 1 2) (.e22 2 5 0 1)]) single_1

def single_3 : Cert := .top 1 (seq [
    .split 3 1 2 (.un3 2 1 3 0) (.split 3 2 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 0 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 1) (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 3 4 0
    (.un1 4 0 1 3) (.split 2 4 0 (.e22 2 4 0 3) (.split 2 3 0 (.split 2 3 1 (.un1 3 0 1 2)
    (.split 2 4 1 (.sad 2 3 4 0 1) (.e22 3 4 1 2))) (.split 2 1 0 (.e22 1 3 0 2) (.split 2 1 4
    (.e22 1 2 0 4) (.split 4 1 0 (.e22 1 4 0 2) (.split 4 1 3 (.sad 4 1 2 0 3) (.split 4 3 0
    (.e22 3 4 0 2) (.split 2 3 4 (.e22 2 3 0 4) (.split 3 1 4 (.un3 4 1 3 2) (.un1 1 3 4
    0)))))))))))) (.e22 2 4 1 3))) (.split 3 4 2 (.split 4 0 3 (.e22 0 4 2 3) (.split 4 1 3
    (.split 2 1 3 (.split 3 0 4 (.split 2 1 4 (.split 2 1 0 (.split 2 3 0 (.split 3 1 0 (.split 3
    1 4 (.split 3 4 0 (.split 4 3 0 (.un3 0 3 4 1) (.split 2 3 4 (.un1 3 0 4 2) (.e22 1 3 2 4)))
    (.sad 3 1 4 0 2)) (.e22 1 2 3 4)) (.e22 1 2 0 3)) (.e22 1 3 0 2)) (.e22 1 2 0 4)) (.split 2 0
    4 (.split 3 2 4 (.split 2 0 3 (.e22 0 2 3 4) (.sad 2 0 1 3 4)) (.e22 0 2 3 4)) (.un3 4 0 1
    2))) (.un1 0 3 4 1)) (.e22 1 4 2 3)) (.un3 3 0 1 4))) (.un1 4 2 3 0))) (.un1 2 0 4 1))) (.un1
    2 1 3 0)),
    single_2])

def single_4 : Cert := .top 2 (seq [
    .e22 0 1 2 3,
    .split 4 0 2 (.e22 0 4 1 2) (.e22 0 1 2 4),
    .e22 0 1 2 5,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 4 0 3 (.un3 3 0 4 2) (.split 4 1 3 (.e22 0 1 3 4) (.un3 3
    0 1 4))),
    .split 4 0 5 (.un3 5 0 4 2) (.split 4 1 5 (.e22 0 1 4 5) (.un3 5 0 1 4)),
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def single_5 : Cert := .sink 2 (seq [
    .split 2 1 3 (.split 3 1 0 (.split 3 1 4 (.un3 4 1 3 0) (.split 3 4 1 (.split 3 4 2 (.split 4
    3 2 (.un3 2 3 4 0) (.split 2 3 4 (.split 3 1 2 (.e22 1 3 2 4) (.split 3 4 0 (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 3 0 (.un1 3 0 4 2) (.split 4 1 0 (.e22 1 3 0 4) (.split 2 1 4 (.un1
    1 0 4 2) (.sad 2 1 3 0 4))))) (.sad 3 1 4 0 2))) (.un1 3 2 4 1))) (.split 4 2 3 (.split 2 1 4
    (.e22 1 2 3 4) (.split 2 4 3 (.un3 3 2 4 1) (.split 3 2 1 (.split 2 3 1 (.un3 1 2 3 0)
    (.split 2 4 1 (.split 4 3 2 (.e22 3 4 1 2) (.split 2 3 4 (.split 2 3 0 (.split 4 3 0 (.split
    4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.sad 2 1 3 0 4)) (.un1 3 2 4 1))) (.e22
    3 4 1 2))) (.e22 2 4 1 3)))) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4 0)))) (.un1 4 1 3 0)))
    (.e22 1 2 0 3)) (.e22 0 1 2 3),
    .split 2 3 1 (.un1 3 0 1 2) (.split 3 4 1 (.split 2 3 4 (.split 4 3 0 (.split 4 3 1 (.un1 3 0
    1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.e22 3 4 1
    2)) (.un1 3 2 4 1))) (.un1 4 1 3 0)),
    .split 2 1 3 (.split 3 1 4 (.un3 4 1 3 0) (.split 3 4 1 (.split 4 2 3 (.split 2 1 4 (.e22 1 2
    3 4) (.split 2 4 3 (.un3 3 2 4 1) (.split 3 2 1 (.split 2 1 0 (.split 2 3 1 (.un3 1 2 3 0)
    (.split 2 3 4 (.split 2 3 0 (.split 4 3 0 (.split 4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1
    3 0 4 2)) (.sad 2 1 3 0 4)) (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.e22 3 4 1 2)) (.un1
    3 2 4 1)))) (.sad 2 1 4 0 3)) (.e22 2 4 1 3)))) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4 0)))
    (.un1 4 1 3 0))) (.e22 0 1 2 3),
    .split 3 4 1 (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.split 2 3 1 (.split 3 2 0 (.split 3
    2 1 (.un3 1 2 3 0) (.e22 2 3 0 1)) (.e22 2 3 0 1)) (.e22 3 4 1 2))) (.split 2 3 4 (.split 2 3
    0 (.split 4 3 0 (.split 4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.split 2 5 4
    (.split 4 5 0 (.split 4 5 1 (.un1 5 0 1 4) (.e22 4 5 0 1)) (.un1 5 0 4 2)) (.sad 2 3 5 0 4)))
    (.un1 3 2 4 1))) (.un1 4 1 3 0)]) single_4

def single_6 : Cert := .top 1 (seq [
    single_5,
    .split 3 1 2 (.split 2 1 0 (.split 2 1 4 (.e22 1 2 0 4) (.split 4 2 0 (.split 4 2 1 (.un1 2 0
    1 4) (.e22 2 4 0 1)) (.e22 1 2 0 4))) (.e22 1 3 0 2)) (.split 2 0 3 (.e22 0 1 2 3) (.split 2
    1 3 (.e22 0 1 2 3) (.un1 1 2 3 0)))])

def single_7 : Cert := .top 0 (seq [
    single_3,
    single_6])

/-- The certificate for `TwoSlot.no_single`. -/
def single : Cert := single_7

end Data

end BivaluedImpossibility
