/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.Shell.Basic

/-!
# Three-term progressions in a thin shell

If `x - y`, `x` and `x + y` all lie in the shell of radii `(1 - η) * M` and `M`, the parallelogram
identity `‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2` forces
`‖y‖ ^ 2 ≤ (1 - (1 - η) ^ 2) * M ^ 2 ≤ 2 * η * M ^ 2`. So the common difference of a three-term
progression in the shell is short, and the shell contains few such progressions. This is Lemma 4.1
of Shao, in the discrete form of Lemma 5.2.

## Main statements

* `AlmostAllBSG.Shell.norm_sq_le_of_mem_latticeShell`: the common difference of a three-term
  progression in the shell is short.
* `AlmostAllBSG.Shell.card_filter_add_mem_image_two_mul_le`: a set of lattice points of the shell
  has at most `#T * (2 * √(2 * η) * M + 1) ^ d` pairs whose sum is twice one of its points.
-/

@[expose] public section

open Finset

namespace AlmostAllBSG.Shell

variable {d M : ℕ} {η : ℝ}

/-- If `x - y`, `x` and `x + y` lie in the shell of radii `(1 - η) * M` and `M`, where `η ≤ 1`,
then `‖toE y‖ ^ 2 ≤ 2 * η * M ^ 2`. -/
lemma norm_sq_le_of_mem_latticeShell {x y : Fin d → ℤ} (hη₁ : η ≤ 1)
    (hx : x ∈ latticeShell d M η) (hxy : x + y ∈ latticeShell d M η)
    (hxy' : x - y ∈ latticeShell d M η) :
    ‖toE y‖ ^ 2 ≤ 2 * η * M ^ 2 := by
  rw [mem_latticeShell] at hx hxy hxy'
  rw [toE_add] at hxy
  rw [toE_sub] at hxy'
  obtain ⟨hx, -⟩ := hx
  obtain ⟨-, hxy⟩ := hxy
  obtain ⟨-, hxy'⟩ := hxy'
  have hlow : 0 ≤ (1 - η) * M := mul_nonneg (by linarith) (Nat.cast_nonneg M)
  nlinarith [parallelogram_law_with_norm ℝ (toE x) (toE y), mul_le_mul hx hx hlow (norm_nonneg _),
    mul_le_mul hxy hxy (norm_nonneg _) (Nat.cast_nonneg M),
    mul_le_mul hxy' hxy' (norm_nonneg _) (Nat.cast_nonneg M), sq_nonneg (η * M)]

/-- If `a`, `x` and `b` lie in the shell and `a + b = 2 * x`, then `b` lies within
`√(2 * η) * M` of `x`. -/
lemma dist_le_of_add_eq_two_mul {a b x : Fin d → ℤ} (hη₁ : η ≤ 1) (ha : a ∈ latticeShell d M η)
    (hb : b ∈ latticeShell d M η) (hx : x ∈ latticeShell d M η) (hab : 2 * x = a + b) :
    dist (toE b) (toE x) ≤ √(2 * η) * M := by
  have h := norm_sq_le_of_mem_latticeShell (y := b - x) hη₁ hx (by simpa using hb)
    (by rwa [(by linear_combination hab : x - (b - x) = a)])
  rw [dist_eq_norm, ← toE_sub, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (Nat.cast_nonneg M),
    ← Real.sqrt_mul' _ (by positivity)]
  exact Real.sqrt_le_sqrt h

/-- **Few three-term progressions in the shell.** For a set `T` of lattice points of the shell of
radii `(1 - η) * M` and `M`, where `η ≤ 1`, at most `#T * (2 * √(2 * η) * M + 1) ^ d` pairs
`(a, b)` of `T` have `a + b = 2 * x` for some `x ∈ T`. -/
lemma card_filter_add_mem_image_two_mul_le {T : Finset (Fin d → ℤ)} (hT : T ⊆ latticeShell d M η)
    (hη₁ : η ≤ 1) :
    (#{p ∈ T ×ˢ T | p.1 + p.2 ∈ T.image (2 * ·)} : ℝ) ≤ #T * (2 * (√(2 * η) * M) + 1) ^ d := by
  have hsub : {p ∈ T ×ˢ T | p.1 + p.2 ∈ T.image (2 * ·)} ⊆
      T.biUnion fun x ↦
        {b ∈ T | dist (toE b) (toE x) ≤ √(2 * η) * M}.image fun b ↦ (2 * x - b, b) := by
    rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_image] at h
    obtain ⟨⟨ha, hb⟩, x, hx, hab⟩ := h
    simp only [mem_biUnion, mem_image, mem_filter]
    exact ⟨x, hx, b, ⟨hb, dist_le_of_add_eq_two_mul hη₁ (hT ha) (hT hb) (hT hx) hab⟩,
      Prod.ext (by linear_combination hab) rfl⟩
  grw [card_le_card hsub, card_biUnion_le]
  push_cast
  grw [sum_le_card_nsmul T _ ((2 * (√(2 * η) * M) + 1) ^ d)]
  · simp
  intro x _
  grw [card_image_le]
  exact card_filter_dist_le_le _ _ (by positivity)

end AlmostAllBSG.Shell
