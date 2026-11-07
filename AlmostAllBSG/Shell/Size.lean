/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.Shell.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The number of lattice points in a thin shell

We count lattice points of the shell of radii `(1 - η) * M` and `M` by comparing them with volumes,
through `AlmostAllBSG.volume_le_card` and `AlmostAllBSG.card_le_volume`. The lattice effects are of
order `√d / M`, so the estimates hold for all `M` large enough in terms of `d` and the other
parameters.

## Main statements

* `AlmostAllBSG.Shell.exists_forall_le_card_latticeShell` and
  `AlmostAllBSG.Shell.exists_forall_card_latticeShell_le`: the shell has between
  `η / 2 * unitBallVolume d * M ^ d` and `2 * d * η * unitBallVolume d * M ^ d` lattice points.
* `AlmostAllBSG.Shell.exists_forall_card_latticeShell_sdiff_trimmedShell_le`: the two caps cut off
  by `trimmedShell` contain at most `4 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) * M ^ d`
  lattice points.
* `AlmostAllBSG.Shell.exists_forall_le_card_filter_trimmedShell`: many lattice points of the
  trimmed shell have a component along `u` close to the least possible value `-(1 - κ) * M`.

The cap and face estimates hold for all unit vectors `u` at once, for `M` large in terms of `d` and
the other parameters only. We rotate `u` to the first basis vector and count in the slabs of
`AlmostAllBSG.slabAnnulus`.
* `AlmostAllBSG.Shell.exists_forall_card_filter_add_le`: few sums of two points of the shell lie
  close to the sphere of radius `2 * M`.
-/

@[expose] public section

open Finset Filter MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace

namespace AlmostAllBSG.Shell

variable {d : ℕ} {η κ θ : ℝ}

/-- If `g` is continuous at `0` and `g 0 < L`, then `g (c / M) < L` for all large `M : ℕ`. -/
private lemma eventually_lt_of_continuousAt (c : ℝ) {g : ℝ → ℝ} {L : ℝ}
    (hg : ContinuousAt g 0) (hL : g 0 < L) : ∀ᶠ M : ℕ in atTop, g (c / M) < L :=
  (hg.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat c)).eventually_lt_const hL

/-- If `g` is continuous at `0` and `L < g 0`, then `L < g (c / M)` for all large `M : ℕ`. -/
private lemma eventually_gt_of_continuousAt (c : ℝ) {g : ℝ → ℝ} {L : ℝ}
    (hg : ContinuousAt g 0) (hL : L < g 0) : ∀ᶠ M : ℕ in atTop, L < g (c / M) :=
  (hg.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat c)).eventually_const_lt hL

/-- In positive dimension, the shell `closedBall 0 R \ ball 0 r` with `0 ≤ r ≤ R` has volume
`R ^ d * unitBallVolume d - r ^ d * unitBallVolume d`. -/
private lemma volume_closedBall_sdiff_ball (hd : d ≠ 0) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ ball 0 r) =
      ENNReal.ofReal (R ^ d * unitBallVolume d - r ^ d * unitBallVolume d) := by
  rw [measure_sdiff (by grw [ball_subset_closedBall, hrR]) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, volume_closedBall_eq _ (by linarith),
    ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (unitBallVolume_pos d).le)]
  rcases hr.eq_or_lt with rfl | hr
  · simp [hd]
  · rw [volume_ball_eq _ hr]

/-- For `M` large, `(1 - η) * M + √d ≤ M - √d`, and the difference of the `d`-th powers of these
two radii is at least `η / 2 * M ^ d`. -/
private lemma eventually_le_sub_pow (hd : 1 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ M : ℕ in atTop, (1 - η) * M + √d ≤ M - √d ∧
      η / 2 * M ^ d ≤ (M - √d) ^ d - ((1 - η) * M + √d) ^ d := by
  have h₀ : η / 2 < (1 - 0) ^ d - (1 - η + 0) ^ d := by
    rw [sub_zero, add_zero, one_pow]
    linarith [pow_le_of_le_one (sub_nonneg.2 hη₁) (by linarith) (by grind : d ≠ 0)]
  filter_upwards [eventually_gt_atTop 0, eventually_lt_of_continuousAt (2 * √d) continuousAt_id hη,
    eventually_gt_of_continuousAt √d (g := fun t ↦ (1 - t) ^ d - (1 - η + t) ^ d) (by fun_prop)
    h₀] with M hM h₁ h₂
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  rw [id, div_lt_iff₀ hM] at h₁
  refine ⟨by linarith, ?_⟩
  calc η / 2 * M ^ d ≤ M ^ d * ((1 - √d / M) ^ d - (1 - η + √d / M) ^ d) := by
        rw [mul_comm]
        gcongr
    _ = (M - √d) ^ d - ((1 - η) * M + √d) ^ d := by
        rw [mul_sub, ← mul_pow, ← mul_pow]
        field_simp

/-- Every lattice point within `√d` of a point `x` with `(1 - η) * M + √d ≤ ‖x‖ ≤ M - √d` lies in
the shell, so the shell has at least as many points as the volume of these points `x`. -/
private lemma volume_closedBall_sdiff_ball_le_card {M : ℕ} :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (M - √d) \ ball 0 ((1 - η) * M + √d)) ≤
      #(latticeShell d M η) := by
  apply volume_le_card
  rintro x ⟨hx₁, hx₂⟩ z hz
  rw [mem_closedBall_zero_iff] at hx₁
  rw [mem_ball_zero_iff, not_lt] at hx₂
  rw [dist_eq_norm] at hz
  rw [mem_latticeShell]
  constructor <;>
    linarith [norm_sub_norm_le x (toE z), norm_sub_norm_le (toE z) x, norm_sub_rev x (toE z)]

/-- For `M` large, the difference of the `d`-th powers of the radii `M + √d` and
`max ((1 - η) * M - √d) 0` is at most `2 * d * η * M ^ d`. -/
private lemma eventually_add_pow_sub_le (hd : 1 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ M : ℕ in atTop, (M + √d) ^ d - max ((1 - η) * M - √d) 0 ^ d ≤ 2 * d * η * M ^ d := by
  have h₀ : (1 + 0) ^ d - max (1 - η - 0) 0 ^ d < 2 * d * η := by
    have h := one_add_mul_le_pow (a := -η) (by linarith) d
    rw [← sub_eq_add_neg] at h
    rw [add_zero, sub_zero, one_pow, max_eq_left (by linarith)]
    nlinarith [(Nat.one_le_cast.2 hd : (1 : ℝ) ≤ d)]
  filter_upwards [eventually_gt_atTop 0, eventually_lt_of_continuousAt √d
    (g := fun t ↦ (1 + t) ^ d - max (1 - η - t) 0 ^ d) (by fun_prop) h₀] with M hM h
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  calc (M + √d) ^ d - max ((1 - η) * M - √d) 0 ^ d
      = M ^ d * ((1 + √d / M) ^ d - max (1 - η - √d / M) 0 ^ d) := by
        rw [mul_sub, ← mul_pow, ← mul_pow, mul_max_of_nonneg _ _ hM.le, mul_zero]
        field_simp
    _ ≤ 2 * d * η * M ^ d := by
        rw [mul_comm]
        gcongr

/-- The closed `√d`-neighborhood of every lattice point of the shell lies in the shell of radii
`max ((1 - η) * M - √d) 0` and `M + √d`, so the shell has at most as many points as the volume of
the latter. -/
private lemma card_le_volume_closedBall_sdiff_ball {M : ℕ} :
    #(latticeShell d M η) ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (M + √d) \
      ball 0 (max ((1 - η) * M - √d) 0)) := by
  apply card_le_volume
  intro z hz x hx
  rw [mem_latticeShell] at hz
  rw [dist_eq_norm] at hx
  rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, max_le_iff]
  refine ⟨?_, ?_, norm_nonneg x⟩ <;>
    linarith [norm_sub_norm_le x (toE z), norm_sub_norm_le (toE z) x, norm_sub_rev x (toE z)]

/-- For `M` large, the shell of radii `(1 - η) * M` and `M`, where `0 < η ≤ 1`, has at least
`η / 2 * unitBallVolume d * M ^ d` lattice points. -/
lemma exists_forall_le_card_latticeShell (hd : 1 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, η / 2 * unitBallVolume d * M ^ d ≤ #(latticeShell d M η) := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_le_sub_pow hd hη hη₁] with M ⟨hrR, h⟩
  have hK := volume_closedBall_sdiff_ball_le_card (d := d) (M := M) (η := η)
  rw [volume_closedBall_sdiff_ball (by grind)
    (add_nonneg (mul_nonneg (by linarith) M.cast_nonneg) (Real.sqrt_nonneg d)) hrR,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity), ← sub_mul] at hK
  linarith [mul_le_mul_of_nonneg_right h (unitBallVolume_pos d).le]

/-- For `M` large, the shell of radii `(1 - η) * M` and `M`, where `0 < η ≤ 1`, has at most
`2 * d * η * unitBallVolume d * M ^ d` lattice points. -/
lemma exists_forall_card_latticeShell_le (hd : 1 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, #(latticeShell d M η) ≤ 2 * d * η * unitBallVolume d * M ^ d := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_add_pow_sub_le hd hη hη₁] with M h
  have hK := card_le_volume_closedBall_sdiff_ball (d := d) (M := M) (η := η)
  have hV := unitBallVolume_pos d
  rw [volume_closedBall_sdiff_ball (by grind) (le_max_right _ _)
    (max_le (by linarith [Real.sqrt_nonneg d, mul_nonneg hη.le M.cast_nonneg]) (by positivity)),
    ← sub_mul] at hK
  grw [mul_le_mul_of_nonneg_right h hV.le] at hK
  simpa [mul_right_comm] using ENNReal.toReal_le_of_le_ofReal (by positivity) hK

/-- For a unit vector `u`, some linear isometry equivalence `f` turns the component along `u` into
the first coordinate: `f x 0 = ⟪u, x⟫` for all `x`. -/
private lemma exists_linearIsometryEquiv_apply_zero_eq_inner {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) :
    ∃ f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x, f x 0 = ⟪u, x⟫ := by
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_apply_eq_single u
  refine ⟨f, fun x ↦ ?_⟩
  rw [← f.inner_map_map, hf, hu, EuclideanSpace.inner_single_left]
  simp

/-- A linear isometry equivalence preserves the volume of preimages. -/
private lemma volume_preimage_linearIsometryEquiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : volume (f ⁻¹' s) = volume s := by
  rw [← f.coe_toMeasurableEquiv]
  exact f.measurePreserving.measure_preimage_equiv s

/-- The two caps `|⟪u, toE z⟫| > (1 - κ) * M` of the shell are the cap
`⟪u, toE z⟫ > (1 - κ) * M` and its image under `z ↦ -z`, so they contain at most twice as many
lattice points as the first one. -/
private lemma card_latticeShell_sdiff_trimmedShell_le {M : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    #(latticeShell d M η \ trimmedShell d M η κ u) ≤
      2 * #{z ∈ latticeShell d M η | (1 - κ) * M < ⟪u, toE z⟫} := by
  set P := {z ∈ latticeShell d M η | (1 - κ) * M < ⟪u, toE z⟫}
  have h : latticeShell d M η \ trimmedShell d M η κ u ⊆ P ∪ P.image Neg.neg := by
    intro z hz
    rw [Finset.mem_sdiff, mem_trimmedShell, not_and, not_le] at hz
    obtain ⟨hS, h0⟩ := hz
    rw [mem_union, mem_image, mem_filter]
    rcases le_or_gt 0 ⟪u, toE z⟫ with hz | hz
    · exact Or.inl ⟨hS, by simpa [abs_of_nonneg hz] using h0 hS⟩
    · refine Or.inr ⟨-z, mem_filter.2 ⟨neg_mem_latticeShell hS, ?_⟩, neg_neg z⟩
      simpa [abs_of_neg hz] using h0 hS
  grw [card_le_card h, card_union_le, card_image_le]
  grind

/-- For `M` large, `c ≤ (1 - κ) * M`, `κ * M + 2 * c ≤ 2 * κ * M` and
`(M + c) ^ 2 - ((1 - κ) * M - c) ^ 2 ≤ 2 * κ * M ^ 2`. -/
private lemma eventually_add_sq_sub_sq_le (c : ℝ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2) :
    ∀ᶠ M : ℕ in atTop, c ≤ (1 - κ) * M ∧ κ * M + 2 * c ≤ 2 * κ * M ∧
      (M + c) ^ 2 - ((1 - κ) * M - c) ^ 2 ≤ 2 * κ * M ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, eventually_lt_of_continuousAt (2 * c) continuousAt_id hκ,
    eventually_lt_of_continuousAt c (g := fun t ↦ (1 + t) ^ 2 - (1 - κ - t) ^ 2) (by fun_prop)
      (by nlinarith : (1 + 0) ^ 2 - (1 - κ - 0) ^ 2 < 2 * κ)] with M hM h₁ h₂
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  rw [id, div_lt_iff₀ hM] at h₁
  refine ⟨by nlinarith, by linarith, ?_⟩
  calc (M + c) ^ 2 - ((1 - κ) * M - c) ^ 2 = M ^ 2 * ((1 + c / M) ^ 2 - (1 - κ - c / M) ^ 2) := by
        field_simp
    _ ≤ 2 * κ * M ^ 2 := by
        rw [mul_comm]
        gcongr

/-- If `‖p‖ ≤ M`, `(1 - κ) * M < p 0` and `dist x p ≤ r ≤ (1 - κ) * M`, then `x` lies in the slab
of an annulus of points `w` with `(1 - κ) * M - r ≤ w 0 ≤ M + r` and
`‖w‖ ^ 2 - w 0 ^ 2 ≤ (M + r) ^ 2 - ((1 - κ) * M - r) ^ 2`. -/
private lemma mem_slabAnnulus_of_dist_le {n M : ℕ} {r : ℝ} {x p : EuclideanSpace ℝ (Fin (n + 1))}
    (hc : r ≤ (1 - κ) * M) (hpM : ‖p‖ ≤ M) (hp0 : (1 - κ) * M < p 0) (hx : dist x p ≤ r) :
    x ∈ slabAnnulus n ((1 - κ) * M - r) (κ * M + 2 * r) 0
      ((M + r) ^ 2 - ((1 - κ) * M - r) ^ 2) := by
  have h₀ := PiLp.dist_apply_le x p 0
  grw [hx] at h₀
  rw [Real.dist_eq, abs_le] at h₀
  rw [dist_eq_norm] at hx
  have hxM : ‖x‖ ≤ M + r := by linarith [norm_sub_norm_le x p]
  refine ⟨by linarith, by linarith [le_abs_self (p 0),
    (by simpa using PiLp.norm_apply_le p 0 : |p 0| ≤ ‖p‖)], ?_, ?_⟩
  · nlinarith [sq_abs (x 0), pow_le_pow_left₀ (abs_nonneg _)
      (by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖) 2]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg x) hxM 2,
      pow_le_pow_left₀ (sub_nonneg.2 hc) (by linarith : (1 - κ) * M - r ≤ x 0) 2]

/-- Let `f` be a linear isometry equivalence with `f x 0 = ⟪u, x⟫`. The closed
`√(n + 1)`-neighborhood of every lattice point `z` of the shell with
`⟪u, toE z⟫ > (1 - κ) * M ≥ √(n + 1)` lies in the preimage under `f` of a slab of an annulus. -/
private lemma card_cap_le_volume {n M : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ∀ x, f x 0 = ⟪u, x⟫) (hc : √(n + 1 : ℕ) ≤ (1 - κ) * M) :
    #{z ∈ latticeShell (n + 1) M η | (1 - κ) * M < ⟪u, toE z⟫} ≤
      volume (f ⁻¹' slabAnnulus n ((1 - κ) * M - √(n + 1 : ℕ)) (κ * M + 2 * √(n + 1 : ℕ)) 0
        ((M + √(n + 1 : ℕ)) ^ 2 - ((1 - κ) * M - √(n + 1 : ℕ)) ^ 2)) := by
  apply card_le_volume
  intro z hz x hx
  rw [mem_filter, mem_latticeShell, ← hf] at hz
  obtain ⟨⟨-, hzM⟩, hz0⟩ := hz
  exact mem_slabAnnulus_of_dist_le hc (by rwa [f.norm_map]) hz0 (by rwa [f.dist_map])

/-- For `M` large and every unit vector `u`, the cap `⟪u, toE z⟫ > (1 - κ) * M` of the shell in
dimension `n + 1` contains at most `2 * κ * unitBallVolume n * √(2 * κ) ^ n * M ^ (n + 1)` lattice
points. -/
private lemma eventually_card_cap_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2) (n : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ u : EuclideanSpace ℝ (Fin (n + 1)), ‖u‖ = 1 →
      #{z ∈ latticeShell (n + 1) M η | (1 - κ) * M < ⟪u, toE z⟫} ≤
        2 * κ * unitBallVolume n * √(2 * κ) ^ n * M ^ (n + 1) := by
  filter_upwards [eventually_add_sq_sub_sq_le √(n + 1 : ℕ) hκ hκ₁] with M ⟨hc, hh, hb⟩ u hu
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_apply_zero_eq_inner hu
  have hV := unitBallVolume_pos n
  have hK := card_cap_le_volume (η := η) hf hc
  rw [volume_preimage_linearIsometryEquiv] at hK
  grw [volume_slabAnnulus_le n (by positivity) (by nlinarith [Real.sqrt_nonneg (n + 1 : ℕ)]), hh,
    hb, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq M.cast_nonneg] at hK
  rw [(by ring : 2 * κ * unitBallVolume n * √(2 * κ) ^ n * M ^ (n + 1) =
    2 * κ * M * unitBallVolume n * (√(2 * κ) * M) ^ n)]
  simpa using ENNReal.toReal_le_of_le_ofReal (by positivity) hK

/-- For `M` large and every unit vector `u`, the two caps `|⟪u, toE z⟫| > (1 - κ) * M` of the
shell, where `0 < κ ≤ 1 / 2`, contain at most
`4 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) * M ^ d` lattice points. -/
lemma exists_forall_card_latticeShell_sdiff_trimmedShell_le [NeZero d] (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 2) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      #(latticeShell d M η \ trimmedShell d M η κ u) ≤
        4 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) * M ^ d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne d)
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_card_cap_le (η := η) hκ hκ₁ n] with M h u hu
  grw [Nat.add_sub_cancel, card_latticeShell_sdiff_trimmedShell_le]
  push_cast
  linarith [h u hu]

/-- For `M` large, `c ≤ (1 - κ) * M`, `θ / 2 * M ≤ θ * M - 2 * c`, `κ * M ^ 2 ≤ b` and
`η * M ^ 2 ≤ b - a`, where `b = (M - c) ^ 2 - ((1 - κ) * M - c) ^ 2` and
`a = ((1 - η) * M + c) ^ 2 - ((1 - κ - θ) * M + c) ^ 2`. -/
private lemma eventually_le_sq_sub_sq (c : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 2) (hθ : 0 < θ) (hθη : θ ≤ η / 4) :
    ∀ᶠ M : ℕ in atTop, c ≤ (1 - κ) * M ∧ θ / 2 * M ≤ θ * M - 2 * c ∧
      κ * M ^ 2 ≤ (M - c) ^ 2 - ((1 - κ) * M - c) ^ 2 ∧
      η * M ^ 2 ≤ (M - c) ^ 2 - ((1 - κ) * M - c) ^ 2 -
        (((1 - η) * M + c) ^ 2 - ((1 - κ - θ) * M + c) ^ 2) := by
  filter_upwards [eventually_gt_atTop 0, eventually_lt_of_continuousAt (4 * c) continuousAt_id hθ,
    eventually_gt_of_continuousAt c (g := fun t ↦ (1 - t) ^ 2 - (1 - κ - t) ^ 2) (by fun_prop)
      (by nlinarith : κ < (1 - 0) ^ 2 - (1 - κ - 0) ^ 2),
    eventually_gt_of_continuousAt c (g := fun t ↦ (1 - t) ^ 2 - (1 - κ - t) ^ 2 -
      ((1 - η + t) ^ 2 - (1 - κ - θ + t) ^ 2)) (by fun_prop)
      (by nlinarith : η < (1 - 0) ^ 2 - (1 - κ - 0) ^ 2 - ((1 - η + 0) ^ 2 - (1 - κ - θ + 0) ^ 2))]
    with M hM h₁ h₂ h₃
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  rw [id, div_lt_iff₀ hM] at h₁
  refine ⟨by nlinarith, by linarith, ?_, ?_⟩
  · calc κ * M ^ 2 ≤ M ^ 2 * ((1 - c / M) ^ 2 - (1 - κ - c / M) ^ 2) := by
          rw [mul_comm]
          gcongr
      _ = (M - c) ^ 2 - ((1 - κ) * M - c) ^ 2 := by field_simp
  · calc η * M ^ 2 ≤ M ^ 2 * ((1 - c / M) ^ 2 - (1 - κ - c / M) ^ 2 -
          ((1 - η + c / M) ^ 2 - (1 - κ - θ + c / M) ^ 2)) := by
          rw [mul_comm]
          gcongr
      _ = (M - c) ^ 2 - ((1 - κ) * M - c) ^ 2 -
          (((1 - η) * M + c) ^ 2 - ((1 - κ - θ) * M + c) ^ 2) := by field_simp

/-- If `u ≤ y ≤ v ≤ 0`, `0 ≤ r`, `0 ≤ R` and `ρ ^ 2 - v ^ 2 ≤ r ^ 2 - y ^ 2 ≤ R ^ 2 - u ^ 2`, then
`ρ ≤ r ≤ R`. -/
private lemma le_and_le_of_sq_sub_sq_le {u v y r ρ R : ℝ} (huy : u ≤ y) (hyv : y ≤ v) (hv : v ≤ 0)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hρ : ρ ^ 2 - v ^ 2 ≤ r ^ 2 - y ^ 2)
    (hR' : r ^ 2 - y ^ 2 ≤ R ^ 2 - u ^ 2) : ρ ≤ r ∧ r ≤ R := by
  constructor <;> nlinarith

/-- If `x` lies in a suitable slab of an annulus and `dist x p ≤ r`, where
`0 ≤ r ≤ (1 - κ) * M`, then `(1 - η) * M ≤ ‖p‖ ≤ M`, `|p 0| ≤ (1 - κ) * M` and
`p 0 ≤ (θ - (1 - κ)) * M`. -/
private lemma norm_mem_Icc_of_mem_slabAnnulus {n M : ℕ} {r : ℝ} (hκ : 0 ≤ κ) (hκθ : θ ≤ 1 - κ)
    (hr : 0 ≤ r) (hc : r ≤ (1 - κ) * M) {x p : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ slabAnnulus n (-(1 - κ) * M + r) (θ * M - 2 * r)
      (((1 - η) * M + r) ^ 2 - ((1 - κ - θ) * M + r) ^ 2) ((M - r) ^ 2 - ((1 - κ) * M - r) ^ 2))
    (hp : dist x p ≤ r) :
    ((1 - η) * M ≤ ‖p‖ ∧ ‖p‖ ≤ M) ∧ |p 0| ≤ (1 - κ) * M ∧ p 0 ≤ (θ - (1 - κ)) * M := by
  obtain ⟨hu, huh, ha, hb⟩ := hx
  have h₀ := PiLp.dist_apply_le x p 0
  grw [hp] at h₀
  rw [Real.dist_eq, abs_le] at h₀
  rw [dist_eq_norm] at hp
  obtain ⟨h₁, h₂⟩ := le_and_le_of_sq_sub_sq_le (ρ := (1 - η) * M + r) (R := M - r) hu huh
    (by linarith [mul_nonneg (sub_nonneg.2 hκθ) M.cast_nonneg]) (norm_nonneg x)
    (by linarith [mul_nonneg hκ M.cast_nonneg]) (by linear_combination ha)
    (by linear_combination hb)
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    linarith [norm_sub_norm_le x p, norm_sub_norm_le p x, norm_sub_rev x p,
      mul_nonneg (sub_nonneg.2 hκθ) M.cast_nonneg]

/-- Let `f` be a linear isometry equivalence with `f x 0 = ⟪u, x⟫`. Every lattice point within
`√(n + 1)` of a point of the preimage under `f` of a suitable slab of an annulus lies in the
trimmed shell and has `⟪u, toE z⟫ ≤ (θ - (1 - κ)) * M`. -/
private lemma volume_slabAnnulus_le_card {n M : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ∀ x, f x 0 = ⟪u, x⟫) (hκ : 0 ≤ κ) (hκθ : θ ≤ 1 - κ) (hc : √(n + 1 : ℕ) ≤ (1 - κ) * M) :
    volume (f ⁻¹' slabAnnulus n (-(1 - κ) * M + √(n + 1 : ℕ)) (θ * M - 2 * √(n + 1 : ℕ))
      (((1 - η) * M + √(n + 1 : ℕ)) ^ 2 - ((1 - κ - θ) * M + √(n + 1 : ℕ)) ^ 2)
      ((M - √(n + 1 : ℕ)) ^ 2 - ((1 - κ) * M - √(n + 1 : ℕ)) ^ 2)) ≤
      #{z ∈ trimmedShell (n + 1) M η κ u | ⟪u, toE z⟫ ≤ (θ - (1 - κ)) * M} := by
  apply volume_le_card
  intro x hx z hz
  rw [← f.dist_map] at hz
  obtain ⟨h₁, h₂, h₃⟩ := norm_mem_Icc_of_mem_slabAnnulus hκ hκθ (Real.sqrt_nonneg _) hc hx hz
  rw [f.norm_map] at h₁
  rw [hf] at h₂ h₃
  exact mem_filter.2 ⟨mem_trimmedShell.2 ⟨mem_latticeShell.2 h₁, h₂⟩, h₃⟩

/-- The lower bound of `le_volume_slabAnnulus`, for an interval of length `h ≥ θ / 2 * M` and an
annulus with `κ * M ^ 2 ≤ b` and `η * M ^ 2 ≤ b - a`, is at least
`θ / 2 * unitBallVolume n * √κ ^ (n - 2) * min κ η * M ^ (n + 1)`. -/
private lemma le_mul_sqrt_pow_mul_min {n : ℕ} (hn : 2 ≤ n) {M h a b : ℝ} (hM : 0 ≤ M)
    (hη : 0 < η) (hκ : 0 < κ) (hθ : 0 < θ) (hh : θ / 2 * M ≤ h) (hb : κ * M ^ 2 ≤ b)
    (hab : η * M ^ 2 ≤ b - a) :
    θ / 2 * unitBallVolume n * √κ ^ (n - 2) * min κ η * M ^ (n + 1) ≤
      h * unitBallVolume n * √b ^ (n - 2) * min b (b - a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hV := unitBallVolume_pos (m + 2)
  have hh₀ : 0 ≤ h := by
    grw [← hh]
    positivity
  rw [Nat.add_sub_cancel, (by ring : θ / 2 * unitBallVolume (m + 2) * √κ ^ m * min κ η *
    M ^ (m + 2 + 1) = θ / 2 * M * unitBallVolume (m + 2) * (√κ * M) ^ m * (min κ η * M ^ 2)),
    min_mul_of_nonneg _ _ (sq_nonneg M)]
  gcongr
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul hκ.le]
  gcongr

/-- For `M` large and every unit vector `u`, at least
`θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d` lattice points `z` of the
trimmed shell have `⟪u, toE z⟫ ≤ (θ - (1 - κ)) * M`. Here `d ≥ 3`, `0 < η ≤ 1 / 4`,
`0 < κ ≤ 1 / 2` and `0 < θ ≤ η / 4`. -/
lemma exists_forall_le_card_filter_trimmedShell (hd : 3 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1 / 4)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2) (hθ : 0 < θ) (hθη : θ ≤ η / 4) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d ≤
        #{z ∈ trimmedShell d M η κ u | ⟪u, toE z⟫ ≤ (θ - (1 - κ)) * M} := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by grind⟩
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_le_sq_sub_sq √(n + 1 : ℕ) hη hη₁ hκ hκ₁ hθ hθη]
    with M ⟨hc, hh, hb, hab⟩ u hu
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_apply_zero_eq_inner hu
  have hK := volume_slabAnnulus_le_card (η := η) (θ := θ) hf hκ.le (by linarith) hc
  rw [volume_preimage_linearIsometryEquiv] at hK
  grw [← le_volume_slabAnnulus (by grind) (by nlinarith [M.cast_nonneg (α := ℝ)])
    (by nlinarith [M.cast_nonneg (α := ℝ)])] at hK
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hK
  rw [Nat.add_sub_cancel, (by grind : n + 1 - 3 = n - 2)]
  grw [← hK]
  exact le_mul_sqrt_pow_mul_min (by grind) M.cast_nonneg hη hκ hθ hh hb hab

/-- For `M` large, `0 ≤ (2 - ε) * M - √d ≤ 2 * M + √d`, and the difference of the `d`-th powers of
these two radii is at most `L * M ^ d`, provided `2 ^ d * d * ε ≤ 1` and
`2 ^ d * d * ε / 2 < L`. -/
private lemma eventually_two_add_pow_sub_le {ε L : ℝ} (hd : 1 ≤ d) (hε : 0 ≤ ε)
    (hε₁ : 2 ^ d * d * ε ≤ 1) (hL : 2 ^ d * d * ε / 2 < L) :
    ∀ᶠ M : ℕ in atTop, 0 ≤ (2 - ε) * M - √d ∧ (2 - ε) * M - √d ≤ 2 * M + √d ∧
      (2 * M + √d) ^ d - ((2 - ε) * M - √d) ^ d ≤ L * M ^ d := by
  have hε₂ : ε ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (M₀ := ℝ) (n := d) one_le_two) (Nat.one_le_cast.2 hd)) hε]
  have h₀ : (2 + 0) ^ d - (2 - ε - 0) ^ d < L := by
    have h := one_add_mul_le_pow (a := -(ε / 2)) (by linarith) d
    rw [← sub_eq_add_neg] at h
    rw [add_zero, sub_zero, (by ring : 2 - ε = 2 * (1 - ε / 2)), mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h (pow_pos two_pos d).le]
  filter_upwards [eventually_gt_atTop 0, eventually_lt_of_continuousAt √d continuousAt_id one_pos,
    eventually_lt_of_continuousAt √d (g := fun t ↦ (2 + t) ^ d - (2 - ε - t) ^ d) (by fun_prop)
      h₀] with M hM h₁ h₂
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  rw [id, div_lt_iff₀ hM] at h₁
  refine ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg d], ?_⟩
  calc (2 * M + √d) ^ d - ((2 - ε) * M - √d) ^ d =
      M ^ d * ((2 + √d / M) ^ d - (2 - ε - √d / M) ^ d) := by
        simp only [mul_sub, mul_add, ← mul_pow]
        field_simp
    _ ≤ L * M ^ d := by
        rw [mul_comm]
        gcongr

/-- The closed `√d`-neighborhood of every sum `y` of two points of the shell with
`2 * M - ε * M < ‖toE y‖` lies in the shell of radii `(2 - ε) * M - √d` and `2 * M + √d`. -/
private lemma card_filter_add_le_volume {M : ℕ} {ε : ℝ} :
    #{y ∈ latticeShell d M η + latticeShell d M η | 2 * M - ε * M < ‖toE y‖} ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * M + √d) \
        ball 0 ((2 - ε) * M - √d)) := by
  apply card_le_volume
  intro y hy x hx
  rw [mem_filter, Finset.mem_add] at hy
  obtain ⟨⟨a, ha, b, hb, rfl⟩, hy⟩ := hy
  rw [mem_latticeShell] at ha hb
  rw [dist_eq_norm, toE_add] at hx
  rw [toE_add] at hy
  rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  constructor <;> linarith [norm_add_le (toE a) (toE b), norm_sub_norm_le x (toE a + toE b),
    norm_sub_norm_le (toE a + toE b) x, norm_sub_rev x (toE a + toE b)]

/-- For `M` large, few sums of two points of the shell lie within `(400 * d * 2 ^ d)⁻¹ * η * M` of
the outer sphere of radius `2 * M`: at most `#(latticeShell d M η) / 180` of them. -/
lemma exists_forall_card_filter_add_le (hd : 1 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, 180 * #{y ∈ latticeShell d M η + latticeShell d M η |
      2 * M - (400 * d * 2 ^ d : ℝ)⁻¹ * η * M < ‖toE y‖} ≤ #(latticeShell d M η) := by
  have hε : 2 ^ d * d * ((400 * d * 2 ^ d : ℝ)⁻¹ * η) = η / 400 := by field_simp
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_atTop.2 (exists_forall_le_card_latticeShell hd hη hη₁),
    eventually_two_add_pow_sub_le (ε := (400 * d * 2 ^ d : ℝ)⁻¹ * η) (L := η / 360) hd
      (by positivity) (by linarith) (by linarith)]
    with M h₁ ⟨hr, hrR, h₂⟩
  have hK := card_filter_add_le_volume (d := d) (M := M) (η := η)
    (ε := (400 * d * 2 ^ d : ℝ)⁻¹ * η)
  have hV := unitBallVolume_pos d
  rw [volume_closedBall_sdiff_ball (by grind) hr hrR, ← sub_mul _ _ (unitBallVolume d)] at hK
  grw [mul_le_mul_of_nonneg_right h₂ hV.le, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hK
  rify
  linarith

end AlmostAllBSG.Shell
