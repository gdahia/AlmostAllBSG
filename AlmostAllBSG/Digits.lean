/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# Reading a lattice point as the digits of an integer

The additive map `digits d M : (Fin d → ℤ) →+ ℤ` sends `z` to `∑ i, z i * (10 * M) ^ (d - 1 - i)`,
so that `z 0` is the leading digit in base `10 * M`. On the box `[-2 * M, 2 * M] ^ d` it is
injective, so it is a Freiman isomorphism of order `2` from any subset of `[-M, M] ^ d` onto its
image. This is how Shao turns the lattice shell in `ℤ ^ d` into a set of integers in the proof of
Proposition 5.5.

## Main definitions

* `AlmostAllBSG.digits d M`: the additive map reading `z` in base `10 * M`.

## Main statements

* `AlmostAllBSG.digits_injOn`: `digits d M` is injective on `[-2 * M, 2 * M] ^ d`.
* `AlmostAllBSG.abs_digits_sub_le`: on `[-M, M] ^ d`, `digits d M z` is within
  `(10 * M) ^ (d - 1) / 9` of `z 0 * (10 * M) ^ (d - 1)`.
* `AlmostAllBSG.abs_digits_le`: on `[-M, M] ^ d`, `|digits d M z| ≤ (10 * M) ^ d / 9`.
-/

@[expose] public section

open Finset

namespace AlmostAllBSG

variable {d M : ℕ}

/-- The additive map sending `z : Fin d → ℤ` to `∑ i, z i * (10 * M) ^ (d - 1 - i)`, which reads
`z` as the digits of an integer in base `10 * M` with leading digit `z 0`. -/
def digits (d M : ℕ) : (Fin d → ℤ) →+ ℤ where
  toFun z := ∑ i, z i * (10 * M : ℤ) ^ (d - 1 - i : ℕ)
  map_zero' := by simp
  map_add' z w := by simp [add_mul, sum_add_distrib]

/-- The value of `digits d M` at `z`. -/
lemma digits_apply (z : Fin d → ℤ) :
    digits d M z = ∑ i, z i * (10 * M : ℤ) ^ (d - 1 - i : ℕ) :=
  rfl

/-- Splitting off the leading digit: `digits (n + 1) M z = z 0 * (10 * M) ^ n + digits n M w`,
where `w = Fin.tail z` holds the remaining digits. -/
lemma digits_succ {n : ℕ} (z : Fin (n + 1) → ℤ) :
    digits (n + 1) M z = z 0 * (10 * M : ℤ) ^ n + digits n M (Fin.tail z) := by
  simp only [digits_apply, Fin.sum_univ_succ, Fin.tail]
  congr 2 with i
  grind

/-- If `|z i| ≤ c` for all `i`, then `(10 * M - 1) * |digits d M z| ≤ c * ((10 * M) ^ d - 1)`. This
is the bound `|digits d M z| ≤ c * ((10 * M) ^ d - 1) / (10 * M - 1)` without division. -/
lemma mul_abs_digits_le (hM : 1 ≤ M) {c : ℤ} {z : Fin d → ℤ} (hz : ∀ i, |z i| ≤ c) :
    (10 * M - 1 : ℤ) * |digits d M z| ≤ c * ((10 * M : ℤ) ^ d - 1) := by
  rw [← geom_sum_mul, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range, ← mul_assoc,
    mul_comm (10 * M - 1 : ℤ)]
  gcongr ?_ * _
  · grind
  rw [digits_apply, mul_sum]
  grw [abs_sum_le_sum_abs]
  gcongr with i
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 10 * M)]
  grw [hz i]

/-- For `M ≥ 1`, the only `v ∈ [-4 * M, 4 * M] ^ d` with `digits d M v = 0` is `v = 0`. -/
lemma eq_zero_of_digits_eq_zero (hM : 1 ≤ M) {v : Fin d → ℤ} (hv : ∀ i, |v i| ≤ 4 * M)
    (h : digits d M v = 0) : v = 0 := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [digits_succ, add_eq_zero_iff_eq_neg'] at h
    have h0 : v 0 = 0 := by
      have := mul_abs_digits_le hM (z := Fin.tail v) (fun i ↦ hv i.succ)
      rw [h, abs_neg, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 10 * M)] at this
      have hpos : (0 : ℤ) < (10 * M) ^ n := by positivity
      rw [← abs_nonpos_iff]
      nlinarith [mul_pos (by grind : (0 : ℤ) < 10 * M - 1) hpos,
        mul_nonneg (by grind : (0 : ℤ) ≤ M - 1) hpos.le]
    rw [← Fin.cons_self_tail v, h0,
      ih (v := Fin.tail v) (fun i ↦ hv i.succ) (by simpa [h0] using h)]
    ext i
    cases i using Fin.cases <;> simp

/-- For `M ≥ 1`, `digits d M` is injective on the box `[-2 * M, 2 * M] ^ d`. -/
lemma digits_injOn (hM : 1 ≤ M) :
    Set.InjOn (digits d M) {z | ∀ i, |z i| ≤ 2 * M} := by
  intro z hz w hw h
  rw [← sub_eq_zero, ← map_sub] at h
  rw [← sub_eq_zero]
  apply eq_zero_of_digits_eq_zero hM _ h
  intro i
  grw [Pi.sub_apply, abs_sub, hz i, hw i]
  grind

/-- For `M ≥ 1` and `z ∈ [-M, M] ^ d`, `|digits d M z| ≤ (10 * M) ^ d / 9`. -/
lemma abs_digits_le (hM : 1 ≤ M) {z : Fin d → ℤ} (hz : ∀ i, |z i| ≤ M) :
    9 * |digits d M z| ≤ (10 * M : ℤ) ^ d := by
  have := mul_abs_digits_le hM hz
  nlinarith [mul_nonneg (by grind : (0 : ℤ) ≤ M - 1) (abs_nonneg (digits d M z))]

/-- For `M ≥ 1` and `z ∈ [-M, M] ^ d`, the integer `digits d M z` differs from
`z 0 * (10 * M) ^ (d - 1)` by at most `(10 * M) ^ (d - 1) / 9`. -/
lemma abs_digits_sub_le [NeZero d] (hM : 1 ≤ M) {z : Fin d → ℤ} (hz : ∀ i, |z i| ≤ M) :
    9 * |digits d M z - z 0 * (10 * M : ℤ) ^ (d - 1)| ≤ (10 * M : ℤ) ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  simpa [digits_succ] using abs_digits_le hM (z := Fin.tail z) (fun i ↦ hz i.succ)

end AlmostAllBSG
