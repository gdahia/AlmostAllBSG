/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
public import AlmostAllBSG.EuclideanSpace.Volume
import AlmostAllBSG.Digits
import AlmostAllBSG.Padding
import AlmostAllBSG.Shell.Progression
import AlmostAllBSG.Shell.Size
import AlmostAllBSG.Shell.Sumset

/-!
# A counterexample in `ℤ` to polynomial bounds in the almost-all Balog–Szemerédi–Gowers theorem

This is Propositions 5.5 and 5.6 of Shao, with explicit conditions on the parameters. The
counterexample is built from the lattice points `T = trimmedShell d M η κ` of a thin spherical
shell in `ℤ ^ d`, with its caps in the direction of the first coordinate cut off.

* `T` has few three-term progressions (`AlmostAllBSG.Shell.card_filter_add_mem_image_two_mul_le`).
  So removing the pairs `(a, b)` with `a + b ∈ 2 * T` removes a proportion of only about
  `η ^ (d / 2)` of the pairs, and the restricted sumset misses the elements `2 * x`.
* The sumset of almost all of `T` is almost all of `T + T`
  (`AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le_trimmedShell`), with a threshold of
  order `d ^ (-O(d))`.
* Many points of `T` have their first coordinate close to the least possible value
  (`AlmostAllBSG.Shell.exists_forall_le_card_filter_trimmedShell`).

The map `AlmostAllBSG.digits d M` reads these lattice points as integers, with the first coordinate
as the leading digit. It is injective on the box `[-2 * M, 2 * M] ^ d`, so it is a Freiman
isomorphism of order `2` on `T`. Then `AlmostAllBSG.exists_restrictedSumset_add_lt_card_add` pads
the resulting set of integers with a long interval to bring the doubling down to `2 + ν`.

## Main statements

* `AlmostAllBSG.exists_counterexample_of_le`: the counterexample, with explicit conditions on its
  parameters.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG

open Shell

variable {d M : ℕ} {T : Finset (Fin d → ℤ)}

/-! ### Reading points of `[-M, M] ^ d` as integers -/

/-- If the coordinates of `a` and `b` are at most `M` in absolute value, then those of `a + b` are
at most `2 * M` in absolute value. -/
private lemma abs_add_apply_le {a b : Fin d → ℤ} (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (i : Fin d) : |(a + b) i| ≤ 2 * M := by
  rw [Pi.add_apply]
  grw [abs_add_le, ha i, hb i]
  grind

/-- `digits d M` is injective on a set `T` of points of `[-M, M] ^ d`. -/
private lemma injOn_digits (hM : 1 ≤ M) (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M) :
    Set.InjOn (digits d M) T := by
  apply (digits_injOn hM).mono
  intro z hz i
  grind [hT z hz i]

/-- `digits d M` preserves the size of a set `T` of points of `[-M, M] ^ d`. -/
private lemma card_image_digits (hM : 1 ≤ M) (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M) :
    #(T.image (digits d M)) = #T :=
  card_image_of_injOn (injOn_digits hM hT)

/-- Reading a set `T` of points of `[-M, M] ^ d` as integers creates no new three-term
progressions: every pair of `T.image (digits d M)` summing to twice an element is the image of a
pair of `T` summing to twice an element. -/
private lemma card_filter_add_mem_image_two_mul_image_digits_le (hM : 1 ≤ M)
    (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M) :
    #{p ∈ T.image (digits d M) ×ˢ T.image (digits d M) |
        p.1 + p.2 ∈ (T.image (digits d M)).image (2 * ·)} ≤
      #{p ∈ T ×ˢ T | p.1 + p.2 ∈ T.image (2 * ·)} := by
  apply card_le_card_of_surjOn (Prod.map (digits d M) (digits d M))
  rintro ⟨x, y⟩ hp
  simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq] at hp
  obtain ⟨⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hcab⟩ := hp
  refine ⟨(a, b), ?_, rfl⟩
  simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq]
  refine ⟨⟨ha, hb⟩, c, hc, ?_⟩
  rw [two_mul]
  apply digits_injOn hM (abs_add_apply_le (hT c hc) (hT c hc))
    (abs_add_apply_le (hT a ha) (hT b hb))
  simpa [two_mul] using hcab

/-- Let `T' = {z ∈ T | digits d M z ∈ B'}`. Every sum of two elements of `T.image (digits d M)`
outside `B' + B'` is the image of a sum of two points of `T` outside `T' + T'`. -/
private lemma card_add_sdiff_add_image_digits_le (B' : Finset ℤ) :
    #((T.image (digits d M) + T.image (digits d M)) \ (B' + B')) ≤
      #((T + T) \ ({z ∈ T | digits d M z ∈ B'} + {z ∈ T | digits d M z ∈ B'})) := by
  apply card_le_card_of_surjOn (digits d M)
  intro y hy
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, Finset.mem_add, mem_image] at hy
  obtain ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hy⟩ := hy
  refine ⟨a + b, ?_, map_add _ _ _⟩
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, Finset.mem_add, mem_filter]
  refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
  rintro ⟨a', ⟨_, ha'⟩, b', ⟨_, hb'⟩, hab⟩
  exact hy ⟨_, ha', _, hb', by rw [← map_add, hab, map_add]⟩

/-- Let `T' = {z ∈ T | digits d M z ∈ B'}`. Removing `T'` from a set `T` of points of
`[-M, M] ^ d` removes at most as many points as removing `B'` from `T.image (digits d M)`. -/
private lemma card_sdiff_filter_le (hM : 1 ≤ M) (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M) (B' : Finset ℤ) :
    #(T \ {z ∈ T | digits d M z ∈ B'}) ≤ #(T.image (digits d M) \ B') := by
  rw [← filter_not]
  apply card_le_card_of_injOn (digits d M) _ ((injOn_digits hM hT).mono (filter_subset _ _))
  intro z hz
  simp only [coe_filter, Set.mem_ofPred_eq, coe_sdiff, Set.mem_sdiff, mem_coe] at hz ⊢
  obtain ⟨hz, hzB⟩ := hz
  exact ⟨mem_image_of_mem _ hz, hzB⟩

/-- **The robust sumset property, transported.** Let `T` be a set of points of `[-M, M] ^ d` such
that removing at most `c * #T` points from `T` removes at most `#T / 80` sums. Then the same holds
for `T.image (digits d M)`. -/
private lemma forall_card_add_sdiff_add_image_digits_le (hM : 1 ≤ M)
    (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M) {c : ℝ}
    (h : ∀ T' : Finset (Fin d → ℤ), #(T \ T') ≤ c * #T → 80 * #((T + T) \ (T' + T')) ≤ #T) :
    ∀ B' ⊆ T.image (digits d M), #(T.image (digits d M) \ B') ≤ c * #(T.image (digits d M)) →
      80 * #((T.image (digits d M) + T.image (digits d M)) \ (B' + B')) ≤
        #(T.image (digits d M)) := by
  intro B' _ hB'
  rw [card_image_digits hM hT] at hB' ⊢
  grw [card_add_sdiff_add_image_digits_le]
  apply h
  grw [card_sdiff_filter_le hM hT]
  exact hB'

/-! ### The largest absolute value -/

/-- Every element of `s : Finset ℤ` is at most `s.sup Int.natAbs` in absolute value. -/
private lemma abs_le_sup_natAbs {s : Finset ℤ} {x : ℤ} (hx : x ∈ s) : |x| ≤ s.sup Int.natAbs := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le_sup hx

/-- A nonempty symmetric `s : Finset ℤ` contains `-s.sup Int.natAbs`. -/
private lemma neg_sup_natAbs_mem {s : Finset ℤ} (hs : s.Nonempty) (hsymm : ∀ x ∈ s, -x ∈ s) :
    -((s.sup Int.natAbs : ℕ) : ℤ) ∈ s := by
  obtain ⟨x, hx, hsup⟩ := exists_mem_eq_sup s hs Int.natAbs
  rw [hsup]
  obtain h | h := Int.natAbs_eq x
  · rw [← h]
    exact hsymm x hx
  · rwa [← h]

/-- If `s : Finset ℤ` has a nonzero element, then `s.sup Int.natAbs` is positive. -/
private lemma sup_natAbs_pos {s : Finset ℤ} {x : ℤ} (hx : x ∈ s) (hx₀ : x ≠ 0) :
    0 < s.sup Int.natAbs :=
  (Int.natAbs_pos.2 hx₀).trans_le (le_sup hx)

/-- If `T ⊆ [-M, M] ^ d` has at least `η / 4 * unitBallVolume d * M ^ d` points and
`4 * 10 ^ d ≤ Λ * η * unitBallVolume d`, then the integers read from `T` are at most
`Λ * #(T.image (digits d M))` in absolute value. -/
private lemma sup_natAbs_image_digits_le {η Λ : ℝ} (hM : 1 ≤ M) (hT : ∀ z ∈ T, ∀ i, |z i| ≤ M)
    (hη : 0 < η) (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #T)
    (hΛ : 4 * 10 ^ d ≤ Λ * η * unitBallVolume d) :
    (T.image (digits d M)).sup Int.natAbs ≤ Λ * #(T.image (digits d M)) := by
  have hN : (T.image (digits d M)).sup Int.natAbs ≤ (10 * M) ^ d := by
    rw [sup_image]
    apply Finset.sup_le
    intro z hz
    zify
    grind [abs_digits_le hM (hT z hz)]
  have hΛ₀ : 0 < Λ := by
    nlinarith [mul_pos hη (unitBallVolume_pos d), pow_pos (by norm_num : (0 : ℝ) < 10) d]
  rw [card_image_digits hM hT]
  calc (((T.image (digits d M)).sup Int.natAbs : ℕ) : ℝ) ≤ 10 ^ d * M ^ d := by
        rw [← mul_pow]
        exact_mod_cast hN
    _ ≤ Λ * (η / 4 * unitBallVolume d * M ^ d) := by
        linarith [mul_le_mul_of_nonneg_right hΛ (by positivity : (0 : ℝ) ≤ M ^ d)]
    _ ≤ Λ * #T := by gcongr

/-! ### The trimmed shell -/

/-- The coordinates of a lattice point of the shell are at most `M` in absolute value. -/
private lemma abs_le_of_mem_latticeShell {η : ℝ} {z : Fin d → ℤ} (hz : z ∈ latticeShell d M η)
    (i : Fin d) : |z i| ≤ M := by
  exact_mod_cast (abs_le_norm_toE z i).trans (mem_latticeShell.1 hz).2

/-- A lattice point of the shell of radii `(1 - η) * M` and `M`, where `η < 1` and `M ≥ 1`, is not
read as `0`. -/
private lemma digits_ne_zero_of_mem_latticeShell {η : ℝ} {z : Fin d → ℤ} (hM : 1 ≤ M)
    (hη₁ : η < 1) (hz : z ∈ latticeShell d M η) : digits d M z ≠ 0 := by
  intro h
  have := (mem_latticeShell.1 hz).1
  rw [eq_zero_of_digits_eq_zero hM (fun i ↦ by grind [abs_le_of_mem_latticeShell hz i]) h,
    toE_zero, norm_zero] at this
  nlinarith [(by exact_mod_cast hM : (1 : ℝ) ≤ M)]

/-- The identity `10 * M * (10 * M) ^ (d - 1) = 10 ^ d * M ^ d`, for `d ≥ 1`. -/
private lemma ten_mul_mul_pow_sub_one [NeZero d] :
    10 * M * (10 * M : ℝ) ^ (d - 1) = 10 ^ d * M ^ d := by
  rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, mul_pow]

/-- For `M` large, the trimmed shell has between `η / 4 * unitBallVolume d * M ^ d` and
`2 * d * η * unitBallVolume d * M ^ d` points, when its caps are small. -/
private lemma exists_forall_card_trimmedShell_mem [NeZero d] {η κ ε₀ : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2) (hε₀₁ : ε₀ ≤ 1 / 5)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ) ∧
      #(trimmedShell d M η κ) ≤ 2 * d * η * unitBallVolume d * M ^ d := by
  obtain ⟨M₁, hM₁⟩ := exists_forall_le_card_latticeShell (NeZero.one_le : 1 ≤ d) hη hη₁
  obtain ⟨M₂, hM₂⟩ := exists_forall_card_latticeShell_le (NeZero.one_le : 1 ≤ d) hη hη₁
  obtain ⟨M₃, hM₃⟩ :=
    exists_forall_card_latticeShell_sdiff_trimmedShell_le (d := d) (η := η) hκ hκ₁
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro M hM
  simp only [ge_iff_le, max_le_iff] at hM
  obtain ⟨h₁, h₂, h₃⟩ := hM
  refine ⟨?_, ?_⟩
  · have hcap' : 4 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) * M ^ d ≤
        η / 4 * unitBallVolume d * M ^ d := by
      gcongr ?_ * _
      linarith [mul_le_mul_of_nonneg_right hε₀₁ (mul_pos hη (unitBallVolume_pos d)).le,
        mul_pos hη (unitBallVolume_pos d)]
    have := hM₁ M h₁
    rw [← card_sdiff_add_card_eq_card (trimmedShell_subset (κ := κ))] at this
    push_cast at this
    linarith [hM₃ M h₃]
  · grw [card_le_card trimmedShell_subset]
    exact hM₂ M h₂

/-- The coordinates of a point of the trimmed shell are at most `M` in absolute value. -/
private lemma forall_abs_le_of_mem_trimmedShell [NeZero d] {η κ : ℝ} :
    ∀ z ∈ trimmedShell d M η κ, ∀ i, |z i| ≤ M := by
  intro z hz
  exact abs_le_of_mem_latticeShell (trimmedShell_subset hz)

/-- The integers read from the trimmed shell form a symmetric set. -/
private lemma neg_mem_image_digits_trimmedShell [NeZero d] {η κ : ℝ} :
    ∀ x ∈ (trimmedShell d M η κ).image (digits d M),
      -x ∈ (trimmedShell d M η κ).image (digits d M) := by
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro z hz
  exact ⟨-z, neg_mem_trimmedShell hz, map_neg _ _⟩

/-- **Few three-term progressions, transported.** Let `T` be a set of points of the shell with at
least `η / 4 * unitBallVolume d * M ^ d` points, where `1 ≤ √(2 * η) * M`. If
`4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d`, then at most `δ * #B₀ ^ 2` pairs of
`B₀ = T.image (digits d M)` sum to twice an element of `B₀`. -/
private lemma card_filter_add_mem_image_two_mul_image_digits_le_mul {η δ : ℝ} (hM : 1 ≤ M)
    (hTL : T ⊆ latticeShell d M η) (hη : 0 < η) (hη₁ : η ≤ 1) (hηM : 1 ≤ √(2 * η) * M)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #T)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d) :
    #{p ∈ T.image (digits d M) ×ˢ T.image (digits d M) |
        p.1 + p.2 ∈ (T.image (digits d M)).image (2 * ·)} ≤ δ * #(T.image (digits d M)) ^ 2 := by
  have hT : ∀ z ∈ T, ∀ i, |z i| ≤ M := fun z hz ↦ abs_le_of_mem_latticeShell (hTL hz)
  have hδ₀ : 0 ≤ δ := by
    nlinarith [mul_pos hη (unitBallVolume_pos d), pow_pos (by positivity : 0 < 3 * √(2 * η)) d]
  grw [card_filter_add_mem_image_two_mul_image_digits_le hM hT,
    card_filter_add_mem_image_two_mul_le hTL hη₁, card_image_digits hM hT, sq, mul_left_comm δ]
  gcongr
  calc (2 * (√(2 * η) * M) + 1) ^ d ≤ (3 * √(2 * η)) ^ d * M ^ d := by
        rw [← mul_pow]
        gcongr
        linarith
    _ ≤ δ * (η / 4 * unitBallVolume d * M ^ d) := by
        linarith [mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ M ^ d)]
    _ ≤ δ * #T := by gcongr

/-- For `z, w ∈ [-M, M] ^ d`, the integers read from `z` and `w` differ by
`(z 0 - w 0) * (10 * M) ^ (d - 1)`, up to an error of at most `2 / 9 * (10 * M) ^ (d - 1)`. -/
private lemma nine_mul_digits_sub_digits_le [NeZero d] (hM : 1 ≤ M) {z w : Fin d → ℤ}
    (hz : ∀ i, |z i| ≤ M) (hw : ∀ i, |w i| ≤ M) :
    9 * (digits d M z - digits d M w) ≤
      9 * (z 0 - w 0) * (10 * M) ^ (d - 1) + 2 * (10 * M) ^ (d - 1) := by
  have h₁ := abs_digits_sub_le hM hz
  have h₂ := abs_digits_sub_le hM hw
  linarith [le_abs_self (digits d M z - z 0 * (10 * M : ℤ) ^ (d - 1)),
    neg_abs_le (digits d M w - w 0 * (10 * M : ℤ) ^ (d - 1))]

/-- Let `z` and `w` be points of the trimmed shell with `z 0 ≤ (θ - (1 - κ)) * M`. Then the integer
read from `z` exceeds the one read from `w` by at most
`(θ * 10 ^ d * M ^ d + 3 * (10 * M) ^ (d - 1)) / 10`. -/
private lemma ten_mul_digits_sub_digits_le [NeZero d] {η κ θ : ℝ} (hM : 1 ≤ M)
    {z w : Fin d → ℤ} (hz : z ∈ trimmedShell d M η κ) (hw : w ∈ trimmedShell d M η κ)
    (hz0 : z 0 ≤ (θ - (1 - κ)) * M) :
    10 * (digits d M z - digits d M w) ≤ θ * 10 ^ d * M ^ d + 3 * (10 * M) ^ (d - 1) := by
  have h : (9 * (digits d M z - digits d M w) : ℝ) ≤
      9 * (z 0 - w 0) * (10 * M) ^ (d - 1) + 2 * (10 * M) ^ (d - 1) := by
    exact_mod_cast nine_mul_digits_sub_digits_le hM (forall_abs_le_of_mem_trimmedShell z hz)
      (forall_abs_le_of_mem_trimmedShell w hw)
  have hzw : (z 0 - w 0 : ℝ) * (10 * M) ^ (d - 1) ≤ θ * M * (10 * M) ^ (d - 1) := by
    gcongr
    linarith [neg_le_of_abs_le (mem_trimmedShell.1 hw).2]
  rw [mul_assoc θ, ← ten_mul_mul_pow_sub_one]
  linarith [(by positivity : (0 : ℝ) ≤ (10 * M) ^ (d - 1))]

/-- If `24 * 10 ^ d ≤ c * M` and `M ≥ 1`, then `3 * (10 * M) ^ (d - 1) ≤ c / 8 * M ^ d`. -/
private lemma three_mul_pow_sub_one_le [NeZero d] {c : ℝ} (hM : 1 ≤ M) (h : 24 * 10 ^ d ≤ c * M) :
    3 * (10 * M : ℝ) ^ (d - 1) ≤ c / 8 * M ^ d := by
  rw [← mul_le_mul_iff_of_pos_left (mul_pos (by norm_num) (Nat.cast_pos.2 hM) : (0 : ℝ) < 10 * M)]
  nlinarith [ten_mul_mul_pow_sub_one (d := d) (M := M),
    mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ M ^ d),
    (by positivity : (0 : ℝ) ≤ 10 ^ d * M ^ d)]

/-- **The endpoint.** Let `-N` be read from a point of the trimmed shell `T`, and let `T` have at
least `θ * 10 ^ d * M ^ d + 3 * (10 * M) ^ (d - 1)` points. Then every point `z ∈ T` with
`z 0 ≤ (θ - (1 - κ)) * M` is read as an integer `b` with `10 * (b + N) ≤ #T`. -/
private lemma card_filter_le_card_filter_image_digits [NeZero d] {η κ θ : ℝ} (hM : 1 ≤ M) {N : ℕ}
    (hN : -(N : ℤ) ∈ (trimmedShell d M η κ).image (digits d M))
    (hcard : θ * 10 ^ d * M ^ d + 3 * (10 * M) ^ (d - 1) ≤ #(trimmedShell d M η κ)) :
    #{z ∈ trimmedShell d M η κ | (z 0 : ℝ) ≤ (θ - (1 - κ)) * M} ≤
      #{b ∈ (trimmedShell d M η κ).image (digits d M) |
        10 * (b + N) ≤ (#((trimmedShell d M η κ).image (digits d M)) : ℤ)} := by
  rw [card_image_digits hM forall_abs_le_of_mem_trimmedShell]
  obtain ⟨w, hw, hwN⟩ := mem_image.1 hN
  apply card_le_card_of_injOn (digits d M) _
    ((injOn_digits hM forall_abs_le_of_mem_trimmedShell).mono (filter_subset _ _))
  intro z hz
  simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨hz, hz0⟩ := hz
  refine ⟨mem_image_of_mem _ hz, ?_⟩
  have := ten_mul_digits_sub_digits_le hM hz hw hz0
  rw [hwN] at this
  push_cast at this
  exact_mod_cast (by linarith : (10 * (digits d M z + N) : ℝ) ≤ #(trimmedShell d M η κ))

/-- **Many integers near the left end.** Let `B₀` be read from the trimmed shell `T`, with
`-N ∈ B₀`. If `T` has between `η / 4 * unitBallVolume d * M ^ d` and
`2 * d * η * unitBallVolume d * M ^ d` points, and at least
`θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d` of them have
`z 0 ≤ (θ - (1 - κ)) * M`, then more than `μ * #B₀` elements `b ∈ B₀` have `10 * (b + N) ≤ #B₀`. -/
private lemma lt_card_filter_image_digits [NeZero d] {η κ θ μ : ℝ} (hM : 1 ≤ M) {N : ℕ}
    (hN : -(N : ℤ) ∈ (trimmedShell d M η κ).image (digits d M)) (hθ : 0 < θ) (hκ : 0 < κ)
    (hη : 0 < η) (hM₁ : 24 * 10 ^ d ≤ η * unitBallVolume d * M)
    (hθη : 8 * 10 ^ d * θ ≤ η * unitBallVolume d)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ))
    (hcard₁ : #(trimmedShell d M η κ) ≤ 2 * d * η * unitBallVolume d * M ^ d)
    (hcount : θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d ≤
      #{z ∈ trimmedShell d M η κ | (z 0 : ℝ) ≤ (θ - (1 - κ)) * M})
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η) :
    μ * #((trimmedShell d M η κ).image (digits d M)) <
      #{b ∈ (trimmedShell d M η κ).image (digits d M) |
        10 * (b + N) ≤ (#((trimmedShell d M η κ).image (digits d M)) : ℤ)} := by
  have hend : θ * 10 ^ d * M ^ d + 3 * (10 * M) ^ (d - 1) ≤ #(trimmedShell d M η κ) := by
    linarith [three_mul_pow_sub_one_le hM hM₁,
      mul_le_mul_of_nonneg_right hθη (by positivity : (0 : ℝ) ≤ M ^ d)]
  have hpos : 0 < θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d :=
    mul_pos (mul_pos (mul_pos (mul_pos hθ (unitBallVolume_pos _))
      (pow_pos (Real.sqrt_pos.2 hκ) _)) (lt_min hκ hη)) (pow_pos (Nat.cast_pos.2 hM) d)
  grw [← card_filter_le_card_filter_image_digits hM hN hend, ← hcount,
    card_image_digits hM forall_abs_le_of_mem_trimmedShell]
  obtain hμ₀ | hμ₀ := le_or_gt μ 0
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hcard₁ hμ₀.le,
      mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ M ^ d)]

/-- If `8 * 10 ^ d * θ ≤ η * unitBallVolume d` and `η > 0`, then `θ ≤ η / 4`. -/
private lemma le_div_four_of_mul_le {η θ : ℝ} (hη : 0 < η)
    (hθη : 8 * 10 ^ d * θ ≤ η * unitBallVolume d) : θ ≤ η / 4 := by
  have h₁ := mul_le_mul_of_nonneg_left (unitBallVolume_le d) hη.le
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 10) d) hη.le
  nlinarith [mul_pos hη (pow_pos (by norm_num : (0 : ℝ) < 10) d)]

/-- **The counterexample at a fixed scale `M`.** Let `T = trimmedShell d M η κ` have between
`η / 4 * unitBallVolume d * M ^ d` and `2 * d * η * unitBallVolume d * M ^ d` points, with the
robust sumset property at threshold `ε₀` and many points near its left end. Then the padding of
`T.image (digits d M)` is the counterexample. -/
private lemma exists_counterexample_of_trimmedShell [NeZero d] {η κ θ ε₀ Λ δ μ ν ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hκ : 0 < κ) (hθ : 0 < θ) (hM : 1 ≤ M)
    (hηM : 1 ≤ √(2 * η) * M) (hM₁ : 24 * 10 ^ d ≤ η * unitBallVolume d * M)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ))
    (hcard₁ : #(trimmedShell d M η κ) ≤ 2 * d * η * unitBallVolume d * M ^ d)
    (hcount : θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d ≤
      #{z ∈ trimmedShell d M η κ | (z 0 : ℝ) ≤ (θ - (1 - κ)) * M})
    (hrobust : ∀ T' : Finset (Fin d → ℤ),
      #(trimmedShell d M η κ \ T') ≤ ε₀ * #(trimmedShell d M η κ) →
        80 * #((trimmedShell d M η κ + trimmedShell d M η κ) \ (T' + T')) ≤
          #(trimmedShell d M η κ))
    (hθη : 8 * 10 ^ d * θ ≤ η * unitBallVolume d) (hΛ : 4 * 10 ^ d ≤ Λ * η * unitBallVolume d)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d)
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε) (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min ε₀ μ) :
    ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - δ) * #A ^ 2 ≤ #Γ ∧
      #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
        ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε) * #A ≤ #A' → (1 - ε) * #A ≤ #B' →
          #(restrictedSumset Γ) + ε * #A < #(A' + B') := by
  obtain ⟨z, hz⟩ : (trimmedShell d M η κ).Nonempty := by
    rw [← card_pos]
    exact_mod_cast (mul_pos (mul_pos (by linarith) (unitBallVolume_pos d))
      (pow_pos (Nat.cast_pos.2 hM) d)).trans_le hcard
  have hN := neg_sup_natAbs_mem ⟨_, mem_image_of_mem _ hz⟩ neg_mem_image_digits_trimmedShell
  exact exists_restrictedSumset_add_lt_card_add
    (sup_natAbs_pos (mem_image_of_mem _ hz)
      (digits_ne_zero_of_mem_latticeShell hM hη₁ (trimmedShell_subset hz)))
    neg_mem_image_digits_trimmedShell hN (fun _ ↦ abs_le_sup_natAbs)
    (sup_natAbs_image_digits_le hM forall_abs_le_of_mem_trimmedShell hη hcard hΛ)
    (card_filter_add_mem_image_two_mul_image_digits_le_mul hM trimmedShell_subset hη hη₁.le hηM
      hcard hδ)
    (forall_card_add_sdiff_add_image_digits_le hM forall_abs_le_of_mem_trimmedShell hrobust)
    (lt_card_filter_image_digits hM hN hθ hκ hη hM₁ hθη hcard hcard₁ hcount hμ) hν hν₁ hε hεΛ

/-- **The counterexample**, with explicit conditions on its parameters. Let `d ≥ 3`. The shell has
relative thickness `0 < η ≤ 1 / 4`, its caps of height `κ` are cut off, and the robust sumset
threshold `ε₀` and the number `K` of dyadic scales are as in
`AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le_trimmedShell`. The endpoint window has
width `θ`, the integer set lies in an interval of length about `Λ` times its size, a proportion `μ`
of it lies near its left end, and `δ` bounds the proportion of three-term progressions. Then there
are `A ⊆ ℤ` and `Γ ⊆ A ×ˢ A` with at least `(1 - δ) * #A ^ 2` pairs and
`#(restrictedSumset Γ) ≤ (2 + ν) * #A`, such that every `A', B' ⊆ A` with at least `(1 - ε) * #A`
elements each have `#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
theorem exists_counterexample_of_le (hd : 3 ≤ d) {η κ θ ε₀ Λ δ μ ν ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hK : 800 * d * 2 ^ d < η * 2 ^ K)
    (hε₀ : ε₀ * (1440 * K * 20 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2 * unitBallVolume (d - 1))
    (hε₀₁ : ε₀ ≤ 1 / 5) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d)
    (hθ : 0 < θ) (hθη : 8 * 10 ^ d * θ ≤ η * unitBallVolume d)
    (hΛ : 4 * 10 ^ d ≤ Λ * η * unitBallVolume d)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d)
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε) (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min (ε₀ / 2) μ) :
    ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - δ) * #A ^ 2 ≤ #Γ ∧
      #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
        ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε) * #A ≤ #A' → (1 - ε) * #A ≤ #B' →
          #(restrictedSumset Γ) + ε * #A < #(A' + B') := by
  have : NeZero d := ⟨by grind⟩
  obtain ⟨M, ⟨hcard, hcard₁⟩, hcount, hrobust, hM, hηM, hM₁⟩ :=
    ((Filter.eventually_atTop.2
      (exists_forall_card_trimmedShell_mem hη (by linarith) hκ hκ₁ hε₀₁ hcap)).and <|
    (Filter.eventually_atTop.2 (exists_forall_le_card_filter_trimmedShell hd hη hη₁ hκ hκ₁ hθ
      (le_div_four_of_mul_le hη hθη))).and <|
    (Filter.eventually_atTop.2 (exists_forall_card_add_sdiff_add_le_trimmedShell hd hη hη₁ hK hε₀
      hε₀₁ hκ hκ₁ hcap)).and <|
    (Filter.eventually_ge_atTop 1).and <|
    ((tendsto_natCast_atTop_atTop.const_mul_atTop
      (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 2 * η))).eventually_ge_atTop 1).and <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (mul_pos hη (unitBallVolume_pos d))).eventually_ge_atTop (24 * 10 ^ d)).exists
  exact exists_counterexample_of_trimmedShell hη (by linarith) hκ hθ hM hηM hM₁ hcard hcard₁ hcount
    hrobust hθη hΛ hδ hμ hν hν₁ hε hεΛ

end AlmostAllBSG
