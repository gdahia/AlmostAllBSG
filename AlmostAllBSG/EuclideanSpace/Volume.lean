/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volumes of balls and of slabs of annuli in Euclidean space

This file collects the volume computations in `EuclideanSpace ℝ (Fin d)` used for the lattice shells
of `AlmostAllBSG.Shell`.

## Main definitions

* `AlmostAllBSG.unitBallVolume d`: the volume of the unit ball of `EuclideanSpace ℝ (Fin d)`.
* `AlmostAllBSG.slabAnnulus n u h a b`: the points of `EuclideanSpace ℝ (Fin (n + 1))` whose first
  coordinate lies in `[u, u + h]` and whose other coordinates have a sum of squares in `[a, b]`.

## Main statements

* `AlmostAllBSG.volume_ball_eq`: the volume of a ball of radius `r` is `r ^ d * unitBallVolume d`.
* `AlmostAllBSG.two_div_sqrt_pow_le_unitBallVolume`, `AlmostAllBSG.unitBallVolume_le`: the bounds
  `(2 / √d) ^ d ≤ unitBallVolume d ≤ 2 ^ d`.
* `AlmostAllBSG.unitBallVolume_succ_le`, `AlmostAllBSG.unitBallVolume_le_two_pow_mul`: the bounds
  `unitBallVolume (n + 1) ≤ 2 * unitBallVolume n` and
  `unitBallVolume n ≤ 2 ^ n * unitBallVolume (n + 1)` for `2 ≤ n`.
* `AlmostAllBSG.le_volume_slabAnnulus`, `AlmostAllBSG.volume_slabAnnulus_le`: bounds for the volume
  of a slab of an annulus, which is a product of an interval and an annulus of dimension `n`.
* `AlmostAllBSG.exists_linearIsometryEquiv_apply_eq_single`: a linear isometry moves any vector to a
  multiple of the first basis vector.
-/

@[expose] public section

open MeasureTheory Metric

namespace AlmostAllBSG

/-- The volume of the unit ball of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- The volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)` is
`r ^ d * unitBallVolume d`. -/
lemma volume_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  cases d with
  | zero => simp [unitBallVolume, volume_euclideanSpace_eq_dirac, Subsingleton.elim x 0, hr]
  | succ d =>
    rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, unitBallVolume,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The volume of a ball of radius `r > 0` in `EuclideanSpace ℝ (Fin d)` is
`r ^ d * unitBallVolume d`. -/
lemma volume_ball_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  cases d with
  | zero => simp [unitBallVolume, volume_euclideanSpace_eq_dirac, Subsingleton.elim x 0, hr]
  | succ d => rw [← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq x hr.le]

/-- The unit ball has positive volume. -/
lemma unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- The cube `{x | ∀ i, |x i| < c}` of `EuclideanSpace ℝ (Fin d)` has volume `(2 * c) ^ d`. -/
private lemma volume_cube (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    volume (WithLp.ofLp (p := 2) ⁻¹' Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-c) c) =
      ENNReal.ofReal ((2 * c) ^ d) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo (a := fun _ ↦ -c) (b := fun _ ↦ c), ENNReal.ofReal_pow (by positivity)]
  simp [two_mul]

/-- The cube `{x | ∀ i, |x i| < 1 / √d}` lies in the unit ball of `EuclideanSpace ℝ (Fin d)`. -/
private lemma cube_subset_ball {d : ℕ} (hd : 1 ≤ d) :
    WithLp.ofLp (p := 2) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / √d)) (1 / √d)) ⊆
      ball 0 1 := by
  intro x hx
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
  rw [EuclideanSpace.ball_zero_eq _ zero_le_one, Set.mem_ofPred_eq, one_pow]
  calc ∑ i, x i ^ 2 < ∑ _i : Fin d, (1 / √d) ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        intro i _
        obtain ⟨h₁, h₂⟩ := hx i
        exact sq_lt_sq' h₁ h₂
    _ = 1 := by simp [(by positivity : (d : ℝ) ≠ 0)]

/-- For `1 ≤ d`, `(2 / √d) ^ d ≤ unitBallVolume d`: the unit ball contains the cube of side `2 / √d`
centered at the origin. -/
lemma two_div_sqrt_pow_le_unitBallVolume {d : ℕ} (hd : 1 ≤ d) :
    (2 / √d) ^ d ≤ unitBallVolume d := by
  have h := measure_mono (μ := volume) (cube_subset_ball hd)
  rw [volume_cube d (by positivity), mul_one_div] at h
  rwa [unitBallVolume, ← ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne]

/-- The unit ball of `EuclideanSpace ℝ (Fin d)` lies in the cube `{x | ∀ i, |x i| < 1}`. -/
private lemma ball_subset_cube (d : ℕ) :
    ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      WithLp.ofLp (p := 2) ⁻¹' Set.univ.pi fun _ ↦ Set.Ioo (-1) 1 := by
  intro x hx i _
  rw [mem_ball_zero_iff] at hx
  grw [← PiLp.norm_apply_le x i] at hx
  exact abs_lt.1 hx

/-- `unitBallVolume d ≤ 2 ^ d`: the unit ball lies in the cube of side `2` centered at the
origin. -/
lemma unitBallVolume_le (d : ℕ) : unitBallVolume d ≤ 2 ^ d := by
  have h := measure_mono (μ := volume) (ball_subset_cube d)
  rw [volume_cube d zero_le_one, mul_one] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The points of `EuclideanSpace ℝ (Fin (n + 1))` whose first coordinate lies in `[u, u + h]` and
whose other coordinates have a sum of squares `‖x‖ ^ 2 - x 0 ^ 2` in `[a, b]`. -/
def slabAnnulus (n : ℕ) (u h a b : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | u ≤ x 0 ∧ x 0 ≤ u + h ∧ a ≤ ‖x‖ ^ 2 - x 0 ^ 2 ∧ ‖x‖ ^ 2 - x 0 ^ 2 ≤ b}

/-- The annulus `a ≤ ‖v‖ ^ 2 ≤ b` of `EuclideanSpace ℝ (Fin n)`. -/
private def annulus (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | a ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ b}

/-- The measurable equivalence between `EuclideanSpace ℝ (Fin (n + 1))` and
`ℝ × EuclideanSpace ℝ (Fin n)` that splits off the first coordinate. -/
private noncomputable def splitFirst (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.toLp 2 _).symm.trans <| (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).trans <|
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 _)

/-- `splitFirst n x` is the pair of the first coordinate of `x` and the other coordinates. -/
private lemma splitFirst_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitFirst n x = (x 0, WithLp.toLp 2 fun i ↦ x i.succ) :=
  rfl

/-- `splitFirst n` preserves volume. -/
private lemma measurePreserving_splitFirst (n : ℕ) : MeasurePreserving (splitFirst n) :=
  (PiLp.volume_preserving_ofLp _).trans <| (volume_preserving_piFinSuccAbove _ 0).trans <|
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp _)

/-- Through `splitFirst n`, a slab of an annulus is the product of an interval and an annulus. -/
private lemma slabAnnulus_eq (n : ℕ) (u h a b : ℝ) :
    slabAnnulus n u h a b = splitFirst n ⁻¹' Set.Icc u (u + h) ×ˢ annulus n a b := by
  ext x
  simp [slabAnnulus, splitFirst_apply, annulus, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    and_assoc]

/-- The volume of a slab of an annulus is the product of its height and the volume of the annulus.
-/
private lemma volume_slabAnnulus (n : ℕ) (u h a b : ℝ) :
    volume (slabAnnulus n u h a b) = ENNReal.ofReal h * volume (annulus n a b) := by
  rw [slabAnnulus_eq, (measurePreserving_splitFirst n).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left]

/-- For `2 ≤ n` and `a ≤ b` with `0 ≤ b`, `√b ^ (n - 2) * min b (b - a) ≤ √b ^ n - √a ^ n`. -/
private lemma sqrt_pow_mul_min_le {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) :
    √b ^ (n - 2) * min b (b - a) ≤ √b ^ n - √a ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_add, pow_add, Real.sq_sqrt hb]
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero'.mpr ha]
    grw [min_le_left]
    simp
  · rw [Real.sq_sqrt ha.le]
    grw [min_le_right, Real.sqrt_le_sqrt hab]
    grind

/-- The shell between the radii `√a` and `√b` lies in the annulus `a ≤ ‖v‖ ^ 2 ≤ b`. -/
private lemma closedBall_sdiff_ball_subset_annulus {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    closedBall 0 √b \ ball 0 √a ⊆ annulus n a b := by
  rintro v ⟨hvb, hva⟩
  rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hb] at hvb
  rw [mem_ball_zero_iff, not_lt, Real.sqrt_le_left (norm_nonneg _)] at hva
  exact ⟨hva, hvb⟩

/-- The annulus `a ≤ ‖v‖ ^ 2 ≤ b` lies in the closed ball of radius `√b`. -/
private lemma annulus_subset_closedBall (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    annulus n a b ⊆ closedBall 0 √b := by
  rintro v ⟨-, hv⟩
  rwa [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hb]

/-- The annulus `a ≤ ‖v‖ ^ 2 ≤ b` of dimension `n ≥ 2` has volume at least
`unitBallVolume n * √b ^ (n - 2) * min b (b - a)`. -/
private lemma le_volume_annulus {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (unitBallVolume n * √b ^ (n - 2) * min b (b - a)) ≤ volume (annulus n a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (unitBallVolume_pos n).le (by positivity)) (by grind))]
    exact zero_le
  calc ENNReal.ofReal (unitBallVolume n * √b ^ (n - 2) * min b (b - a))
    _ ≤ ENNReal.ofReal (√b ^ n * unitBallVolume n) -
          ENNReal.ofReal (√a ^ n * unitBallVolume n) := by
        rw [← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (unitBallVolume_pos n).le)]
        gcongr
        nlinarith [sqrt_pow_mul_min_le hn hb hab, unitBallVolume_pos n]
    _ = volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) √b) -
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) √a) := by
        simp [volume_closedBall_eq]
    _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) √b \ ball 0 √a) := by
        grw [← le_measure_sdiff, ball_subset_closedBall]
    _ ≤ volume (annulus n a b) := measure_mono (closedBall_sdiff_ball_subset_annulus hb)

/-- A lower bound for the volume of a slab of an annulus: the slab is the product of an interval of
length `h` and the annulus `a ≤ ‖v‖ ^ 2 ≤ b` of dimension `n`, whose volume is at least
`unitBallVolume n * √b ^ (n - 2) * min b (b - a)`. -/
lemma le_volume_slabAnnulus {n : ℕ} (hn : 2 ≤ n) {u h a b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) :
    ENNReal.ofReal (h * unitBallVolume n * √b ^ (n - 2) * min b (b - a)) ≤
      volume (slabAnnulus n u h a b) := by
  rw [volume_slabAnnulus]
  grw [← le_volume_annulus hn hb, ← ENNReal.ofReal_mul hh, ← mul_assoc, ← mul_assoc]

/-- An upper bound for the volume of a slab of an annulus: the slab lies in the product of an
interval of length `h` and a ball of radius `√b` of dimension `n`. -/
lemma volume_slabAnnulus_le (n : ℕ) {u h a b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) :
    volume (slabAnnulus n u h a b) ≤ ENNReal.ofReal (h * unitBallVolume n * √b ^ n) := by
  rw [volume_slabAnnulus]
  grw [annulus_subset_closedBall n a hb, volume_closedBall_eq _ (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hh, mul_comm (√b ^ n), mul_assoc]

/-- The unit ball of `EuclideanSpace ℝ (Fin (n + 1))` lies in a slab of height `2` of the annulus
`0 ≤ ‖v‖ ^ 2 ≤ 1`. -/
private lemma ball_subset_slabAnnulus (n : ℕ) :
    ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆ slabAnnulus n (-1) 2 0 1 := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have h₀ : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h₀.trans hx.le)
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;>
    nlinarith [sq_abs (x 0), abs_nonneg (x 0), norm_nonneg x]

/-- `unitBallVolume (n + 1) ≤ 2 * unitBallVolume n`: the unit ball lies in the product of `[-1, 1]`
and the unit ball of dimension `n`. -/
lemma unitBallVolume_succ_le (n : ℕ) : unitBallVolume (n + 1) ≤ 2 * unitBallVolume n := by
  have h := (measure_mono (μ := volume) (ball_subset_slabAnnulus n)).trans
    (volume_slabAnnulus_le n zero_le_two zero_le_one)
  rw [Real.sqrt_one, one_pow, mul_one] at h
  exact ENNReal.toReal_le_of_le_ofReal (mul_pos two_pos (unitBallVolume_pos n)).le h

/-- A slab of height `1` of the annulus `0 ≤ ‖v‖ ^ 2 ≤ 3 / 4`, centered at the origin, lies in the
closed unit ball of `EuclideanSpace ℝ (Fin (n + 1))`. -/
private lemma slabAnnulus_subset_closedBall (n : ℕ) :
    slabAnnulus n (-(1 / 2)) 1 0 (3 / 4) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rintro x ⟨h₁, h₂, -, h₄⟩
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x)]
  nlinarith

/-- For `2 ≤ n`, `unitBallVolume n ≤ 2 ^ n * unitBallVolume (n + 1)`: the unit ball contains the
product of `[-1 / 2, 1 / 2]` and the ball of radius `√3 / 2` of dimension `n`. -/
lemma unitBallVolume_le_two_pow_mul {n : ℕ} (hn : 2 ≤ n) :
    unitBallVolume n ≤ 2 ^ n * unitBallVolume (n + 1) := by
  have h := (le_volume_slabAnnulus (u := -(1 / 2)) (a := 0) hn zero_le_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans (measure_mono (slabAnnulus_subset_closedBall n))
  rw [volume_closedBall_eq _ zero_le_one] at h
  simp only [one_pow, one_mul, sub_zero, min_self] at h
  rw [ENNReal.ofReal_le_ofReal_iff (unitBallVolume_pos _).le] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs : (1 / 2 : ℝ) ≤ √(3 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  have hV := unitBallVolume_pos (m + 2)
  have hsq : √(3 / 4 : ℝ) ^ m * (3 / 4) = √(3 / 4) ^ (m + 2) := by
    rw [pow_add, Real.sq_sqrt (by norm_num)]
  rw [Nat.add_sub_cancel, mul_assoc, hsq] at h
  calc unitBallVolume (m + 2) = 2 ^ (m + 2) * (unitBallVolume (m + 2) * (1 / 2) ^ (m + 2)) := by
        rw [one_div_pow]
        field_simp
    _ ≤ 2 ^ (m + 2) * unitBallVolume (m + 2 + 1) := by
        grw [hs]
        gcongr

/-- A linear isometry of `EuclideanSpace ℝ (Fin (n + 1))` moves `y` to `‖y‖` times the first basis
vector. -/
lemma exists_linearIsometryEquiv_apply_eq_single {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      f y = EuclideanSpace.single 0 ‖y‖ := by
  refine ⟨(ℝ ∙ (y - EuclideanSpace.single 0 ‖y‖))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  simp

end AlmostAllBSG
