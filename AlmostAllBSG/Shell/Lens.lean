/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.EuclideanSpace.Volume
public import AlmostAllBSG.Shell.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Representations of a sum of two points of a thin shell

For a lattice point `y`, the lattice points `x` with `x` and `y - x` both in the shell of radii
`(1 - η) * M` and `M` form a lens. This file bounds the lens from both sides.

* If `x` and `y - x` lie in the shell, then `‖2 * x - y‖ ^ 2 ≤ 4 * M ^ 2 - ‖y‖ ^ 2` by the
  parallelogram identity. So when `‖y‖` is close to `2 * M`, the points `x` lie close to `y / 2`.
  This is the estimate in the proof of Lemma 4.6 of Shao.
* The lens contains many lattice points. After a rotation taking `y` to the first coordinate axis,
  it contains a set of the form `AlmostAllBSG.slabAnnulus`, whose volume
  `AlmostAllBSG.le_volume_slabAnnulus` bounds from below. This is Lemma 4.4 of Shao.

## Main statements

* `AlmostAllBSG.Shell.norm_two_mul_sub_sq_le`: the estimate in the proof of Lemma 4.6 of Shao.
* `AlmostAllBSG.Shell.le_card_filter_sub_mem_latticeShell`: Lemma 4.4 of Shao.
-/

@[expose] public section

open Finset

namespace AlmostAllBSG.Shell

variable {d M : ℕ} {η : ℝ}

/-- If `x` and `y - x` lie in the shell of radii `(1 - η) * M` and `M`, then
`‖toE (2 * x - y)‖ ^ 2 ≤ 4 * M ^ 2 - ‖toE y‖ ^ 2`. -/
lemma norm_two_mul_sub_sq_le {x y : Fin d → ℤ} (hx : x ∈ latticeShell d M η)
    (hyx : y - x ∈ latticeShell d M η) :
    ‖toE (2 * x - y)‖ ^ 2 ≤ 4 * M ^ 2 - ‖toE y‖ ^ 2 := by
  obtain ⟨-, hx⟩ := mem_latticeShell.1 hx
  obtain ⟨-, hyx⟩ := mem_latticeShell.1 hyx
  have h := parallelogram_law_with_norm ℝ (toE x) (toE (y - x))
  rw [← toE_add, ← toE_sub, add_sub_cancel] at h
  rw [two_mul, (by abel : x + x - y = x - (y - x))]
  nlinarith [mul_le_mul hx hx (norm_nonneg _) (Nat.cast_nonneg M),
    mul_le_mul hyx hyx (norm_nonneg _) (Nat.cast_nonneg M)]

/-- Let `f` be a linear isometry equivalence with `f v = EuclideanSpace.single 0 ‖v‖`, and let
`w = f x` satisfy `‖v‖ / 2 ≤ w 0 ≤ ‖v‖ / 2 + h` and `a ≤ ‖w‖ ^ 2 - w 0 ^ 2 ≤ b`. If
`A ^ 2 + 2 * h * ‖v‖ - ‖v‖ ^ 2 / 4 ≤ a` and `b ≤ B ^ 2 - (‖v‖ / 2 + h) ^ 2`, then `‖x‖` and
`‖v - x‖` lie in `Set.Icc A B`. -/
private lemma norm_mem_Icc_of_mem_slabAnnulus {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {v x : EuclideanSpace ℝ (Fin (n + 1))} (hv : f v = EuclideanSpace.single 0 ‖v‖)
    {A B h a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (ha : A ^ 2 + 2 * h * ‖v‖ - ‖v‖ ^ 2 / 4 ≤ a) (hb : b ≤ B ^ 2 - (‖v‖ / 2 + h) ^ 2)
    (hx : f x ∈ slabAnnulus n (‖v‖ / 2) h a b) :
    (A ≤ ‖x‖ ∧ ‖x‖ ≤ B) ∧ A ≤ ‖v - x‖ ∧ ‖v - x‖ ≤ B := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  have hvx : ‖v - x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖v‖ * f x 0 + ‖v‖ ^ 2 := by
    rw [← f.norm_map, map_sub, hv, norm_sub_sq_real, EuclideanSpace.inner_single_left, f.norm_map,
      PiLp.norm_single, norm_norm, conj_trivial]
    ring
  rw [f.norm_map] at h₃ h₄
  rw [← pow_le_pow_iff_left₀ hA (norm_nonneg x) two_ne_zero,
    ← pow_le_pow_iff_left₀ (norm_nonneg x) hB two_ne_zero,
    ← pow_le_pow_iff_left₀ hA (norm_nonneg (v - x)) two_ne_zero,
    ← pow_le_pow_iff_left₀ (norm_nonneg (v - x)) hB two_ne_zero, hvx]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [norm_nonneg v]

/-- If `(1 - η) * M + r ≤ ‖x‖ ≤ M - r` and `dist x p ≤ r`, then `(1 - η) * M ≤ ‖p‖ ≤ M`. -/
private lemma norm_mem_Icc_of_dist_le {E : Type*} [NormedAddCommGroup E] {x p : E} {r : ℝ}
    (hx : (1 - η) * M + r ≤ ‖x‖ ∧ ‖x‖ ≤ M - r) (hp : dist x p ≤ r) :
    (1 - η) * M ≤ ‖p‖ ∧ ‖p‖ ≤ M := by
  grind [abs_le, abs_norm_sub_norm_le x p, dist_eq_norm]

/-- Let `d ≥ 3`, `η ≤ 1` and `√d ≤ M`, let `y` be a lattice point with `Y = ‖toE y‖`, and let
`0 ≤ h` and `0 ≤ b`. If `((1 - η) * M + √d) ^ 2 + 2 * h * Y - Y ^ 2 / 4 ≤ a` and
`b ≤ (M - √d) ^ 2 - (Y / 2 + h) ^ 2`, then at least
`h * unitBallVolume (d - 1) * √b ^ (d - 3) * min b (b - a)` lattice points `x` have both `x` and
`y - x` in the shell. The lens contains the `√d`-neighborhood of the rotated slab of points `w`
with `Y / 2 ≤ w 0 ≤ Y / 2 + h` and `a ≤ ‖w‖ ^ 2 - w 0 ^ 2 ≤ b`. -/
lemma le_card_filter_sub_mem_latticeShell (hd : 3 ≤ d) (hη₁ : η ≤ 1) (hM : √d ≤ M)
    {y : Fin d → ℤ} {h a b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (ha : ((1 - η) * M + √d) ^ 2 + 2 * h * ‖toE y‖ - ‖toE y‖ ^ 2 / 4 ≤ a)
    (hb' : b ≤ (M - √d) ^ 2 - (‖toE y‖ / 2 + h) ^ 2) :
    h * unitBallVolume (d - 1) * √b ^ (d - 3) * min b (b - a) ≤
      #{x ∈ latticeShell d M η | y - x ∈ latticeShell d M η} := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by grind⟩
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_apply_eq_single (toE y)
  have hK := le_volume_slabAnnulus (n := n) (u := ‖toE y‖ / 2) (a := a) (by grind) hh hb
  rw [← (f.measurePreserving (E := EuclideanSpace ℝ (Fin (n + 1)))).measure_preimage_equiv
    (f := f.toMeasurableEquiv)] at hK
  grw [volume_le_card] at hK
  · rwa [(by grind : n + 1 - 3 = n - 2), Nat.add_sub_cancel, ← ENNReal.ofReal_le_natCast]
  intro x hx z hz
  obtain ⟨hx₁, hx₂⟩ := norm_mem_Icc_of_mem_slabAnnulus hf
    (add_nonneg (mul_nonneg (by grind) (Nat.cast_nonneg M)) (Real.sqrt_nonneg _))
    (sub_nonneg.2 hM) hh ha hb' hx
  simp only [mem_filter, mem_latticeShell, toE_sub]
  refine ⟨norm_mem_Icc_of_dist_le hx₁ hz, norm_mem_Icc_of_dist_le hx₂ ?_⟩
  rwa [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm']

end AlmostAllBSG.Shell
