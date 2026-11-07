/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.Shell.Basic
import AlmostAllBSG.Shell.Lens
import AlmostAllBSG.Shell.Size
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The sumset of almost all of a thin shell

Let `L` be the set of lattice points of the shell of radii `(1 - η) * M` and `M`. Removing a small
proportion of `L` removes few elements from `L + L`. This is Proposition 4.2 of Shao, in the
discrete form of Lemma 5.4.

The proof is a double count. Let `T' ⊆ L` and let `y ∈ (L + L) \ (T' + T')`. Every representation
`y = x + (y - x)` with `x, y - x ∈ L` uses a point of `L \ T'`, so at least half of the lens of
representations of `y` consists of removed points. If `‖y‖ ≥ 2 * M - 2 * s`, the lens lies within
`√(2 * M * s)` of `y / 2`, so a removed point `x` serves only the sums `y` within `2 * √(2 * M * s)`
of `2 * x`. Comparing with the lower bound on the size of the lens bounds the number of missing sums
`y` with `2 * M - 2 * s ≤ ‖y‖ ≤ 2 * M - s`. Summing over `K` dyadic scales `s` covers all missing
sums except those very close to the outer sphere of radius `2 * M`, which are few by volume.

## Main statements

* `AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le`: Lemma 5.4 of Shao.
* `AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le_trimmedShell`: Lemma 5.4 of Shao for the
  trimmed shell.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG.Shell

variable {d M : ℕ} {η : ℝ}

/-- If `y ∉ T' + T'`, then at least half of the representations `y = x + (y - x)` with
`x, y - x ∈ latticeShell d M η` have `x ∉ T'`. -/
lemma card_filter_sub_mem_le_two_mul {T' : Finset (Fin d → ℤ)} {y : Fin d → ℤ}
    (hy : y ∉ T' + T') :
    #{x ∈ latticeShell d M η | y - x ∈ latticeShell d M η} ≤
      2 * #{x ∈ latticeShell d M η \ T' | y - x ∈ latticeShell d M η} := by
  rw [two_mul]
  nth_rw 2 [← card_image_of_injective _ (sub_right_injective (b := y))]
  grw [← card_union_le]
  apply card_le_card
  intro x hx
  obtain ⟨hx, hyx⟩ := mem_filter.1 hx
  simp only [mem_union, mem_image, mem_filter, mem_sdiff]
  by_cases hxT : x ∈ T'
  · refine Or.inl ⟨y - x, ⟨⟨hyx, ?_⟩, by simpa using hx⟩, by simp⟩
    intro h
    apply hy
    simpa using add_mem_add hxT h
  · exact Or.inr ⟨⟨hx, hxT⟩, hyx⟩

/-- Let `B ⊆ latticeShell d M η`, and let every `y ∈ Y` satisfy `4 * M ^ 2 - ‖toE y‖ ^ 2 ≤ ρ ^ 2`.
Then the pairs `(y, x) ∈ Y ×ˢ B` with `y - x` in the shell number at most
`#B * ((ρ + √d) ^ d * unitBallVolume d)`, since for each `x` the sums `y` lie within `ρ` of
`2 * x`. -/
lemma sum_card_filter_sub_mem_le {Y B : Finset (Fin d → ℤ)} (hB : B ⊆ latticeShell d M η)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hY : ∀ y ∈ Y, 4 * M ^ 2 - ‖toE y‖ ^ 2 ≤ ρ ^ 2) :
    (∑ y ∈ Y, #{x ∈ B | y - x ∈ latticeShell d M η} : ℝ) ≤
      #B * ((ρ + √d) ^ d * unitBallVolume d) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Y) (t := B)
    (r := fun y x ↦ y - x ∈ latticeShell d M η)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [← Nat.cast_sum, h, Nat.cast_sum]
  grw [sum_le_card_nsmul B _ ((ρ + √d) ^ d * unitBallVolume d)]
  · simp
  intro x hx
  grw [card_le_card (t := {y ∈ Y | dist (toE y) (toE (2 * x)) ≤ ρ})]
  · exact card_filter_dist_le_le_mul_unitBallVolume _ _ hρ
  intro y hy
  obtain ⟨hy, hyx⟩ := mem_filter.1 hy
  rw [mem_filter, dist_comm, dist_eq_norm, ← toE_sub,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero]
  grw [norm_two_mul_sub_sq_le (hB hx) hyx]
  exact ⟨hy, hY y hy⟩

/-- The outer parameter of the lens at scale `s`. With `h = min (s / 4) (η * M / 8)` and
`‖toE y‖ ≤ 2 * M - s`, the outer parameter `b = (M - √d) ^ 2 - (‖toE y‖ / 2 + h) ^ 2` is at least
`s * M / 8`. -/
private lemma le_sq_sub_sq_of_norm_le (hη : 0 ≤ η) {s : ℝ} (hs₂ : s ≤ 2 * M) (hsd : 8 * √d ≤ s)
    {y : Fin d → ℤ} (hy : ‖toE y‖ ≤ 2 * M - s) :
    s * M / 8 ≤ (M - √d) ^ 2 - (‖toE y‖ / 2 + min (s / 4) (η * M / 8)) ^ 2 := by
  have hsq : (‖toE y‖ / 2 + min (s / 4) (η * M / 8)) ^ 2 ≤ (M - s / 4) ^ 2 := by
    apply pow_le_pow_left₀ (add_nonneg (by positivity)
      (le_min (by linarith [Real.sqrt_nonneg d]) (by positivity)))
    linarith [min_le_left (s / 4) (η * M / 8)]
  nlinarith [mul_le_mul (by linarith : s / 8 ≤ s / 4 - √d)
    (by linarith : (M : ℝ) ≤ 2 * M - √d - s / 4) (Nat.cast_nonneg M)
    (by linarith [Real.sqrt_nonneg d])]

/-- The inner parameter of the lens at scale `s`. With `h = min (s / 4) (η * M / 8)`,
`‖toE y‖ ≤ 2 * M - s`, the outer parameter `b` of `le_sq_sub_sq_of_norm_le` and the inner
parameter `a = ((1 - η) * M + √d) ^ 2 + 2 * h * ‖toE y‖ - ‖toE y‖ ^ 2 / 4`, the gap condition
`hgap` gives `c * η * M ^ 2 / 8 ≤ b - a` for `c ≤ 1 / 2`. -/
private lemma le_sq_sub_sq_sub_of_norm_le (hη : 0 ≤ η) {c s : ℝ} (hc₁ : c ≤ 1 / 2)
    (hsd : 8 * √d ≤ s) (hgap : η * M ^ 2 / 2 + 3 / 4 * η * M ^ 2 + η ^ 2 * M ^ 2 / 64 ≤
      (M - √d) ^ 2 - ((1 - η) * M + √d) ^ 2)
    {y : Fin d → ℤ} (hy : ‖toE y‖ ≤ 2 * M - s) :
    c * η * M ^ 2 / 8 ≤ (M - √d) ^ 2 - (‖toE y‖ / 2 + min (s / 4) (η * M / 8)) ^ 2 -
      (((1 - η) * M + √d) ^ 2 + 2 * min (s / 4) (η * M / 8) * ‖toE y‖ - ‖toE y‖ ^ 2 / 4) := by
  have hh₀ : 0 ≤ min (s / 4) (η * M / 8) :=
    le_min (by linarith [Real.sqrt_nonneg d]) (by positivity)
  nlinarith [mul_le_mul (min_le_right (s / 4) (η * M / 8))
      (by linarith [Real.sqrt_nonneg d] : ‖toE y‖ ≤ 2 * M) (norm_nonneg _) (by positivity),
    pow_le_pow_left₀ hh₀ (min_le_right _ _) 2,
    mul_nonneg (by linarith : 0 ≤ 1 / 2 - c / 8) (mul_nonneg hη (sq_nonneg (M : ℝ)))]

/-- Let `d ≥ 3`, `0 ≤ η ≤ 1`, `0 < c ≤ 1 / 2`, and let the scale `s` satisfy
`c * η * M ≤ s ≤ 2 * M` and `8 * √d ≤ s`, where `M` is large enough for the gap condition `hgap`.
Then every lattice point `y` with `‖toE y‖ ≤ 2 * M - s` has at least
`c * η * M / 4 * unitBallVolume (d - 1) * √(s * M / 8) ^ (d - 3) * (c * η * M ^ 2 / 8)`
representations `y = x + (y - x)` with `x, y - x` in the shell. -/
lemma le_card_filter_sub_mem_of_norm_le (hd : 3 ≤ d) (hη : 0 ≤ η) (hη₁ : η ≤ 1) {c s : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1 / 2) (hs : c * η * M ≤ s) (hs₂ : s ≤ 2 * M) (hsd : 8 * √d ≤ s)
    (hgap : η * M ^ 2 / 2 + 3 / 4 * η * M ^ 2 + η ^ 2 * M ^ 2 / 64 ≤
      (M - √d) ^ 2 - ((1 - η) * M + √d) ^ 2)
    {y : Fin d → ℤ} (hy : ‖toE y‖ ≤ 2 * M - s) :
    c * η * M / 4 * unitBallVolume (d - 1) * √(s * M / 8) ^ (d - 3) * (c * η * M ^ 2 / 8) ≤
      #{x ∈ latticeShell d M η | y - x ∈ latticeShell d M η} := by
  have hb := le_sq_sub_sq_of_norm_le hη hs₂ hsd hy
  have hh₀ : 0 ≤ min (s / 4) (η * M / 8) :=
    le_min (by linarith [Real.sqrt_nonneg d]) (by positivity)
  grw [← le_card_filter_sub_mem_latticeShell hd hη₁ (by linarith [Real.sqrt_nonneg d]) hh₀
    (by nlinarith [Real.sqrt_nonneg d]) le_rfl le_rfl]
  have := unitBallVolume_pos (d - 1)
  gcongr ?_ * _ * √?_ ^ _ * ?_
  · exact le_min (by linarith)
      (by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc₁) hη) M.cast_nonneg])
  · exact le_min (by nlinarith [mul_le_mul_of_nonneg_right hs M.cast_nonneg])
      (le_sq_sub_sq_sub_of_norm_le hη hc₁ hsd hgap hy)

/-- The radius factor `(2 * √(2 * M * s) + √d) ^ d` of the double count at scale `s` is at most
`12 ^ d * (M ^ 3 / 8) * √(s * M / 8) ^ (d - 3)`, for `d ≥ 3`, `0 ≤ s ≤ 2 * M` and
`d ≤ 2 * M * s`. -/
lemma two_mul_sqrt_add_sqrt_pow_le (hd : 3 ≤ d) {s : ℝ} (hs₂ : s ≤ 2 * M)
    (hds : d ≤ 2 * M * s) :
    (2 * √(2 * M * s) + √d) ^ d ≤ 12 ^ d * (M ^ 3 / 8) * √(s * M / 8) ^ (d - 3) := by
  have hq : √(2 * M * s) = 4 * √(s * M / 8) := by
    rw [(by ring : 2 * (M : ℝ) * s = 4 ^ 2 * (s * M / 8)), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hle : √(s * M / 8) ≤ M / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) M]⟩
  calc (2 * √(2 * M * s) + √d) ^ d ≤ (12 * √(s * M / 8)) ^ d := by
        gcongr
        linarith [Real.sqrt_le_sqrt hds]
    _ = 12 ^ d * √(s * M / 8) ^ 3 * √(s * M / 8) ^ (d - 3) := by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]
    _ ≤ 12 ^ d * (M / 2) ^ 3 * √(s * M / 8) ^ (d - 3) := by grw [hle]
    _ = 12 ^ d * (M ^ 3 / 8) * √(s * M / 8) ^ (d - 3) := by ring

/-- A sum `y` with `2 * M - 2 * s ≤ ‖y‖` has `4 * M ^ 2 - ‖y‖ ^ 2 ≤ (2 * √(2 * M * s)) ^ 2`. -/
private lemma four_mul_sq_sub_sq_le {s Y : ℝ} (hs : 0 ≤ s) (hY : 2 * M - 2 * s ≤ Y) :
    4 * M ^ 2 - Y ^ 2 ≤ (2 * √(2 * M * s)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases le_total 0 (2 * M - 2 * s) with h | h
  · nlinarith [pow_le_pow_left₀ h hY 2]
  · nlinarith

/-- The missing sums at one scale. Under the conditions of `le_card_filter_sub_mem_of_norm_le`, let
`Y` be a set of sums `y ∉ T' + T'` with `2 * M - 2 * s ≤ ‖toE y‖ ≤ 2 * M - s`. Then
`#Y * (c ^ 2 * η ^ 2) ≤ 16 * 12 ^ d * #(latticeShell d M η \ T')`. -/
lemma card_mul_le_of_norm_mem_Icc (hd : 3 ≤ d) (hη : 0 ≤ η) (hη₁ : η ≤ 1) {c s : ℝ} (hc : 0 < c)
    (hc₁ : c ≤ 1 / 2) (hs : c * η * M ≤ s) (hs₂ : s ≤ 2 * M) (hsd : 8 * √d ≤ s)
    (hds : d ≤ 2 * M * s)
    (hgap : η * M ^ 2 / 2 + 3 / 4 * η * M ^ 2 + η ^ 2 * M ^ 2 / 64 ≤
      (M - √d) ^ 2 - ((1 - η) * M + √d) ^ 2)
    {T' Y : Finset (Fin d → ℤ)} (hYT : ∀ y ∈ Y, y ∉ T' + T')
    (hY : ∀ y ∈ Y, 2 * M - 2 * s ≤ ‖toE y‖ ∧ ‖toE y‖ ≤ 2 * M - s) :
    #Y * (c ^ 2 * η ^ 2) ≤ 16 * 12 ^ d * #(latticeShell d M η \ T') := by
  have hs₀ : 0 < s := by
    linarith [Real.sqrt_pos.2 (by exact_mod_cast (by grind : 0 < d) : (0 : ℝ) < d)]
  have hM : (0 : ℝ) < M := by linarith
  have hV₀ := unitBallVolume_pos d
  have hV := unitBallVolume_succ_le (d - 1)
  rw [Nat.sub_add_cancel (by grind : 1 ≤ d)] at hV
  refine le_of_mul_le_mul_right ?_ (mul_pos (unitBallVolume_pos (d - 1)) (by positivity :
    0 < (M : ℝ) ^ 3 / 32 * √(s * M / 8) ^ (d - 3)))
  calc (#Y : ℝ) * (c ^ 2 * η ^ 2) *
      (unitBallVolume (d - 1) * (M ^ 3 / 32 * √(s * M / 8) ^ (d - 3)))
      = ∑ y ∈ Y, c * η * M / 4 * unitBallVolume (d - 1) * √(s * M / 8) ^ (d - 3) *
          (c * η * M ^ 2 / 8) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ y ∈ Y, (#{x ∈ latticeShell d M η | y - x ∈ latticeShell d M η} : ℝ) := by
        gcongr with y hy
        obtain ⟨-, hy⟩ := hY y hy
        exact le_card_filter_sub_mem_of_norm_le hd hη hη₁ hc hc₁ hs hs₂ hsd hgap hy
    _ ≤ ∑ y ∈ Y, (2 * #{x ∈ latticeShell d M η \ T' | y - x ∈ latticeShell d M η} : ℝ) := by
        gcongr with y hy
        exact_mod_cast card_filter_sub_mem_le_two_mul (hYT y hy)
    _ ≤ 2 * (#(latticeShell d M η \ T') *
          ((2 * √(2 * M * s) + √d) ^ d * unitBallVolume d)) := by
        rw [← mul_sum]
        gcongr
        apply sum_card_filter_sub_mem_le sdiff_subset (by positivity)
        intro y hy
        obtain ⟨hy, -⟩ := hY y hy
        exact four_mul_sq_sub_sq_le hs₀.le hy
    _ ≤ 2 * (#(latticeShell d M η \ T') * (12 ^ d * (M ^ 3 / 8) * √(s * M / 8) ^ (d - 3) *
          (2 * unitBallVolume (d - 1)))) := by
        grw [two_mul_sqrt_add_sqrt_pow_le hd hs₂ hds, hV]
    _ = 16 * 12 ^ d * #(latticeShell d M η \ T') *
          (unitBallVolume (d - 1) * (M ^ 3 / 32 * √(s * M / 8) ^ (d - 3))) := by
        ring

/-- If `2 * M < 2 ^ K * s₀`, then every sum `y ∈ (L + L) \ (T' + T')` either has
`2 * M - s₀ < ‖toE y‖`, or lies at some dyadic scale `s = 2 ^ k * s₀` with `k < K`, in the sense
that `2 * M - 2 * s ≤ ‖toE y‖ ≤ 2 * M - s`. -/
lemma sdiff_subset_union_biUnion {L T' : Finset (Fin d → ℤ)} {s₀ : ℝ} {K : ℕ}
    (hK : 2 * M < 2 ^ K * s₀) :
    (L + L) \ (T' + T') ⊆ {y ∈ L + L | 2 * M - s₀ < ‖toE y‖} ∪
      (range K).biUnion fun k ↦ {y ∈ (L + L) \ (T' + T') |
        2 * M - 2 * (2 ^ k * s₀) ≤ ‖toE y‖ ∧ ‖toE y‖ ≤ 2 * M - 2 ^ k * s₀} := by
  intro y hy
  obtain ⟨hyL, -⟩ := mem_sdiff.1 hy
  rw [mem_union, mem_biUnion]
  by_cases hys : 2 * M - s₀ < ‖toE y‖
  · exact Or.inl (mem_filter.2 ⟨hyL, hys⟩)
  right
  have hs₀ : 0 < s₀ := by nlinarith [pow_pos (two_pos (α := ℝ)) K, M.cast_nonneg (α := ℝ)]
  obtain ⟨k, hk, hk₁⟩ := exists_nat_pow_near
    ((one_le_div hs₀).2 (by linarith) : 1 ≤ (2 * M - ‖toE y‖) / s₀) one_lt_two
  rw [le_div_iff₀ hs₀] at hk
  rw [div_lt_iff₀ hs₀, pow_succ] at hk₁
  refine ⟨k, mem_range.2 ?_, mem_filter.2 ⟨hy, by linarith, by linarith⟩⟩
  rw [← pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))]
  exact lt_of_mul_lt_mul_right (by linarith [norm_nonneg (toE y)]) hs₀.le

/-- For `η ≤ 1 / 4` and `20 * √d ≤ η * M`, the gap condition of
`le_card_filter_sub_mem_of_norm_le` holds. -/
lemma le_sub_sq_sub_sq_of_mul_sqrt_le (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hM : 20 * √d ≤ η * M) :
    η * M ^ 2 / 2 + 3 / 4 * η * M ^ 2 + η ^ 2 * M ^ 2 / 64 ≤
      (M - √d) ^ 2 - ((1 - η) * M + √d) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right (by nlinarith : η ^ 2 ≤ η / 4) (sq_nonneg (M : ℝ)),
    mul_nonneg (Real.sqrt_nonneg d) (mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) M))]

/-- `400 ≤ 400 * d * 2 ^ d` for `d ≥ 1`. -/
private lemma four_hundred_le_mul_mul_two_pow (hd : 1 ≤ d) : (400 : ℝ) ≤ 400 * d * 2 ^ d := by
  nlinarith [(Nat.one_le_cast (α := ℝ)).2 hd, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d)]

/-- The scale conditions of `card_mul_le_of_norm_mem_Icc` at the smallest scale
`s₀ = (400 * d * 2 ^ d)⁻¹ * η * M`: if `8 * √d * (400 * d * 2 ^ d) / η ≤ M`, then `8 * √d ≤ s₀`,
`8 ≤ s₀`, `20 * √d ≤ η * M` and `8 ≤ M`. -/
private lemma eight_mul_sqrt_le_inv_mul_mul_of_div_le (hd : 1 ≤ d) (hη : 0 < η)
    (hη₁ : η ≤ 1 / 4) (hM : 8 * √d * (400 * d * 2 ^ d) / η ≤ M) :
    8 * √d ≤ (400 * d * 2 ^ d : ℝ)⁻¹ * η * M ∧ 8 ≤ (400 * d * 2 ^ d : ℝ)⁻¹ * η * M ∧
      20 * √d ≤ η * M ∧ (8 : ℝ) ≤ M := by
  have h400 := four_hundred_le_mul_mul_two_pow hd
  have hsd : 1 ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  rw [div_le_iff₀ hη] at hM
  have h₁ : 8 * √d ≤ (400 * d * 2 ^ d : ℝ)⁻¹ * η * M := by
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  exact ⟨h₁, by linarith, by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) M]⟩

/-- The `K` dyadic scales `2 ^ k * s₀` reach past `2 * M`: if `800 * d * 2 ^ d < η * 2 ^ K` and
`M > 0`, then `2 * M < 2 ^ K * ((400 * d * 2 ^ d)⁻¹ * η * M)`. -/
private lemma two_mul_lt_two_pow_mul (hd : 1 ≤ d) {K : ℕ} (hK : 800 * d * 2 ^ d < η * 2 ^ K)
    (hM : (0 : ℝ) < M) :
    2 * M < 2 ^ K * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M) := by
  have h400 := four_hundred_le_mul_mul_two_pow hd
  calc (2 : ℝ) * M = (400 * d * 2 ^ d : ℝ)⁻¹ * M * (800 * d * 2 ^ d) := by
        field_simp
        ring
    _ < (400 * d * 2 ^ d : ℝ)⁻¹ * M * (η * 2 ^ K) :=
        mul_lt_mul_of_pos_left hK (mul_pos (by positivity) hM)
    _ = 2 ^ K * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M) := by ring

/-- The missing sums at the scale `s = 2 ^ k * s₀`, where `s₀ = (400 * d * 2 ^ d)⁻¹ * η * M` and `M`
satisfies the conclusions of `eight_mul_sqrt_le_inv_mul_mul_of_div_le`. -/
private lemma card_mul_le_of_scale (hd : 3 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1 / 4)
    (hs₀ : 8 * √d ≤ (400 * d * 2 ^ d : ℝ)⁻¹ * η * M)
    (h8' : 8 ≤ (400 * d * 2 ^ d : ℝ)⁻¹ * η * M) (h20 : 20 * √d ≤ η * M)
    (T' : Finset (Fin d → ℤ)) (k : ℕ) :
    (#{y ∈ (latticeShell d M η + latticeShell d M η) \ (T' + T') |
      2 * M - 2 * (2 ^ k * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M)) ≤ ‖toE y‖ ∧
        ‖toE y‖ ≤ 2 * M - 2 ^ k * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M)} : ℝ) *
      ((400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 * η ^ 2) ≤ 16 * 12 ^ d * #(latticeShell d M η \ T') := by
  have hsk : (400 * d * 2 ^ d : ℝ)⁻¹ * η * M ≤ 2 ^ k * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M) :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  by_cases hk : 2 ^ k * ((400 * d * 2 ^ d : ℝ)⁻¹ * η * M) ≤ 2 * M
  · have hc₁ : (400 * d * 2 ^ d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [four_hundred_le_mul_mul_two_pow (d := d) (by grind)]
    have hMd : 80 * √d ≤ M := by
      nlinarith [mul_le_mul_of_nonneg_right hη₁ (Nat.cast_nonneg (α := ℝ) M)]
    exact card_mul_le_of_norm_mem_Icc hd hη.le (by linarith) (by positivity) hc₁ hsk hk
      (by linarith) (by nlinarith [mul_le_mul hMd (hs₀.trans hsk) (by positivity) M.cast_nonneg,
        Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)])
      (le_sub_sq_sub_sq_of_mul_sqrt_le hη hη₁ h20) (by grind) (by grind)
  · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero, zero_mul]
    · positivity
    · rintro y - ⟨-, h⟩
      linarith [norm_nonneg (toE y)]

/-- Summing the bounds at the `K` scales: if `m ≤ ε₀ * n`, each scale has at most
`16 * 12 ^ d * m / ((400 * d * 2 ^ d)⁻¹ ^ 2 * η ^ 2)` missing sums and `ε₀` satisfies the
smallness condition of `exists_forall_card_add_sdiff_add_le`, then all scales together have at most
`n / 180` missing sums. -/
private lemma one_hundred_eighty_mul_sum_le (hd : 1 ≤ d) (hη : 0 < η) {K : ℕ} {ε₀ : ℝ}
    (hε₀ : ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2)
    {f : ℕ → ℕ} {m n : ℕ} (hm : m ≤ ε₀ * n)
    (h : ∀ k ∈ range K, f k * ((400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 * η ^ 2) ≤ 16 * 12 ^ d * m) :
    180 * (∑ k ∈ range K, f k : ℝ) ≤ n := by
  have h400 := four_hundred_le_mul_mul_two_pow hd
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 * η ^ 2)
  grw [mul_assoc, sum_mul, sum_le_card_nsmul _ _ _ h]
  rw [card_range, nsmul_eq_mul]
  grw [hm]
  calc 180 * (K * (16 * 12 ^ d * (ε₀ * n)))
      = ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) * n * (400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 := by
        field_simp
        ring
    _ ≤ η ^ 2 * n * (400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 := by gcongr
    _ = n * ((400 * d * 2 ^ d : ℝ)⁻¹ ^ 2 * η ^ 2) := by ring

/-- Lemma 5.4 of Shao: almost all of the shell has almost all of its sumset. Let `d ≥ 3`,
`0 < η ≤ 1 / 4`, let `K` count enough dyadic scales, `800 * d * 2 ^ d < η * 2 ^ K`, and let `ε₀` be
small: `ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2`. Then for `M` large, removing at
most `ε₀ * #L` points from `L = latticeShell d M η` removes at most `#L / 90` elements from
`L + L`. -/
lemma exists_forall_card_add_sdiff_add_le (hd : 3 ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1 / 4) {K : ℕ}
    (hK : 800 * d * 2 ^ d < η * 2 ^ K) {ε₀ : ℝ}
    (hε₀ : ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ T' : Finset (Fin d → ℤ),
      #(latticeShell d M η \ T') ≤ ε₀ * #(latticeShell d M η) →
        90 * #((latticeShell d M η + latticeShell d M η) \ (T' + T')) ≤
          #(latticeShell d M η) := by
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_atTop.2
      (exists_forall_card_filter_add_le (d := d) (by grind) hη (by linarith)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * √d * (400 * d * 2 ^ d) / η)]
    with M hout hM T' hT'
  obtain ⟨hs₀, h8', h20, h8⟩ := eight_mul_sqrt_le_inv_mul_mul_of_div_le (by grind) hη hη₁ hM
  have hS := one_hundred_eighty_mul_sum_le (by grind) hη hε₀ hT' fun k _ ↦
    card_mul_le_of_scale hd hη hη₁ hs₀ h8' h20 T' k
  have hcover := sdiff_subset_union_biUnion (L := latticeShell d M η) (T' := T')
    (two_mul_lt_two_pow_mul (M := M) (by grind) hK (by linarith))
  rify at hout ⊢
  grw [card_le_card hcover, card_union_le, card_biUnion_le]
  push_cast
  linarith

/-- The cap condition
`16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d` forces
`0 ≤ ε₀`. -/
private lemma nonneg_of_mul_le_mul_unitBallVolume {ε₀ κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d) :
    0 ≤ ε₀ := by
  have hV := unitBallVolume_pos d
  have hV' := unitBallVolume_pos (d - 1)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.1 h) (mul_pos hη hV),
    mul_nonneg (mul_nonneg hκ.le hV'.le) (pow_nonneg (Real.sqrt_nonneg (2 * κ)) (d - 1))]

/-- Under the cap condition, and with the size and cap bounds of `AlmostAllBSG.Shell.Size`, the
caps hold at most `ε₀ / 2 * #(latticeShell d M η)` points. -/
private lemma card_latticeShell_sdiff_trimmedShell_le_mul_card {ε₀ κ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hε₀ : 0 ≤ ε₀)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d)
    (hcaps : #(latticeShell d M η \ trimmedShell d M η κ u) ≤
      4 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) * M ^ d)
    (hL : η / 2 * unitBallVolume d * M ^ d ≤ #(latticeShell d M η)) :
    #(latticeShell d M η \ trimmedShell d M η κ u) ≤ ε₀ / 2 * #(latticeShell d M η) := by
  nlinarith [mul_le_mul_of_nonneg_right hcap (pow_nonneg (Nat.cast_nonneg (α := ℝ) M) d),
    mul_le_mul_of_nonneg_left hL hε₀]

/-- If `T'` misses at most `ε₀ / 2 * #T` points of `T = trimmedShell d M η κ u` and the caps hold
at most `ε₀ / 2 * #L` points of `L = latticeShell d M η`, then `T'` misses at most `ε₀ * #L` points
of `L`. -/
private lemma card_latticeShell_sdiff_le {ε₀ κ : ℝ} {u : EuclideanSpace ℝ (Fin d)} (hε₀ : 0 ≤ ε₀)
    {T' : Finset (Fin d → ℤ)}
    (hT' : #(trimmedShell d M η κ u \ T') ≤ ε₀ / 2 * #(trimmedShell d M η κ u))
    (hcaps : #(latticeShell d M η \ trimmedShell d M η κ u) ≤ ε₀ / 2 * #(latticeShell d M η)) :
    #(latticeShell d M η \ T') ≤ ε₀ * #(latticeShell d M η) := by
  grw [card_le_card (sdiff_triangle _ (trimmedShell d M η κ u) T'), sup_eq_union, card_union_le]
  push_cast
  have := card_le_card (trimmedShell_subset (d := d) (M := M) (η := η) (κ := κ) (u := u))
  rify at this
  nlinarith

/-- Lemma 5.4 of Shao for the trimmed shell. Under the conditions of
`exists_forall_card_add_sdiff_add_le`, with `ε₀ ≤ 1 / 5`, and if the caps cut off by
`trimmedShell d M η κ u` are small,
`16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d`, then for `M`
large and every unit vector `u`, removing at most `ε₀ / 2 * #T` points from
`T = trimmedShell d M η κ u` removes at most `#T / 80` elements from `T + T`. -/
lemma exists_forall_card_add_sdiff_add_le_trimmedShell [NeZero d] (hd : 3 ≤ d) (hη : 0 < η)
    (hη₁ : η ≤ 1 / 4) {K : ℕ} (hK : 800 * d * 2 ^ d < η * 2 ^ K) {ε₀ : ℝ}
    (hε₀ : ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2)
    (hε₀₁ : ε₀ ≤ 1 / 5) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ T' : Finset (Fin d → ℤ),
      #(trimmedShell d M η κ u \ T') ≤ ε₀ / 2 * #(trimmedShell d M η κ u) →
        80 * #((trimmedShell d M η κ u + trimmedShell d M η κ u) \ (T' + T')) ≤
          #(trimmedShell d M η κ u) := by
  have hε₀0 := nonneg_of_mul_le_mul_unitBallVolume hη hκ hcap
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_atTop.2 (exists_forall_card_add_sdiff_add_le hd hη hη₁ hK hε₀),
    Filter.eventually_atTop.2
      (exists_forall_card_latticeShell_sdiff_trimmedShell_le (d := d) (η := η) hκ hκ₁),
    Filter.eventually_atTop.2
      (exists_forall_le_card_latticeShell (d := d) (by grind) hη (by linarith))]
    with M h₁ h₂ h₃ u hu T' hT'
  have hcaps := card_latticeShell_sdiff_trimmedShell_le_mul_card hε₀0 hcap (h₂ u hu) h₃
  have h90 := h₁ T' (card_latticeShell_sdiff_le hε₀0 hT' hcaps)
  have hsplit := card_sdiff_add_card_eq_card (trimmedShell_subset (d := d) (M := M) (η := η)
    (κ := κ) (u := u))
  grw [card_le_card (sdiff_subset_sdiff (add_subset_add trimmedShell_subset trimmedShell_subset)
    subset_rfl)]
  rify at h90 hsplit ⊢
  linarith [mul_le_mul_of_nonneg_right hε₀₁ (Nat.cast_nonneg (α := ℝ) #(latticeShell d M η))]

end AlmostAllBSG.Shell
