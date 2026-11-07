/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
public import AlmostAllBSG.EuclideanSpace.Volume
import AlmostAllBSG.EuclideanSpace.LinearForm
import AlmostAllBSG.Padding
import AlmostAllBSG.Shell.Progression
import AlmostAllBSG.Shell.Size
import AlmostAllBSG.Shell.Sumset

/-!
# A counterexample in `ℤ` to polynomial bounds in the almost-all Balog–Szemerédi–Gowers theorem

This is the analogue of Propositions 5.5 and 5.6 of Shao, with explicit conditions on the
parameters. For `M` large, `AlmostAllBSG.exists_forall_exists_dotProduct_ne_zero` gives
`c : Fin d → ℤ` with `‖toE c‖` of order `16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1)` such
that `c ⬝ᵥ w ≠ 0` for every nonzero lattice point `w` with `‖toE w‖ ≤ 4 * M`. Let `u` be the unit
vector in the direction of `toE c`. The counterexample is built from the lattice points
`T = trimmedShell d M η κ u` of a thin spherical shell in `Fin d → ℤ`, with its caps in the
directions `u` and `-u` cut off.

* `T` has few three-term progressions (`AlmostAllBSG.Shell.card_filter_add_mem_image_two_mul_le`).
  So removing the pairs `(a, b)` with `a + b ∈ 2 * T` removes a proportion of only about
  `η ^ (d / 2)` of the pairs, and the restricted sumset misses the elements `2 * x`.
* The sumset of almost all of `T` is almost all of `T + T`
  (`AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le_trimmedShell`), with a threshold of order
  `d ^ (-O(d))`.
* Many points of `T` have their component along `u` close to the least possible value
  (`AlmostAllBSG.Shell.exists_forall_le_card_filter_trimmedShell`).

The map `z ↦ c ⬝ᵥ z` reads these lattice points as integers. It is injective on the lattice points
of the ball of radius `2 * M`, so it is a Freiman isomorphism of order `2` on `T`. Since
`c ⬝ᵥ z = ‖toE c‖ * ⟪u, toE z⟫`, the resulting set of integers lies in an interval of length about
`‖toE c‖ * M`, a bounded multiple of `#T`, and its elements near the left end come from the points
of `T` near the face in the direction `-u`. Then
`AlmostAllBSG.exists_restrictedSumset_add_lt_card_add` pads this set of integers with a long
interval to bring the doubling down to `2 + ν`.

## Main statements

* `AlmostAllBSG.exists_counterexample_of_le`: the counterexample, with explicit conditions on its
  parameters.
-/

@[expose] public section

open Finset
open scoped Pointwise RealInnerProductSpace

namespace AlmostAllBSG

open Shell

variable {d M : ℕ} {T : Finset (Fin d → ℤ)} {c : Fin d → ℤ}

/-! ### Reading lattice points of the ball of radius `M` as integers -/

/-- If `a` and `b` have norm at most `M`, then `a + b` has norm at most `2 * M`. -/
private lemma norm_toE_add_le {a b : Fin d → ℤ} (ha : ‖toE a‖ ≤ M) (hb : ‖toE b‖ ≤ M) :
    ‖toE (a + b)‖ ≤ 2 * M := by
  rw [toE_add, two_mul]
  grw [norm_add_le, ha, hb]

/-- If `c ⬝ᵥ w ≠ 0` for every nonzero lattice point `w` of norm at most `4 * M`, then `c ⬝ᵥ ·` is
injective on the lattice points of norm at most `2 * M`. -/
private lemma injOn_dotProduct (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) :
    Set.InjOn (c ⬝ᵥ ·) {z | ‖toE z‖ ≤ 2 * M} := by
  intro z hz w hw h
  by_contra hzw
  apply hc (z - w) (sub_ne_zero.2 hzw)
  · rw [toE_sub]
    grw [norm_sub_le, Set.mem_ofPred.1 hz, Set.mem_ofPred.1 hw]
    linarith
  · rw [dotProduct_sub, sub_eq_zero]
    exact h

/-- `c ⬝ᵥ ·` is injective on a set `T` of lattice points of norm at most `M`. -/
private lemma injOn_dotProduct_of_norm_le
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hT : ∀ z ∈ T, ‖toE z‖ ≤ M) : Set.InjOn (c ⬝ᵥ ·) T := by
  apply (injOn_dotProduct hc).mono
  intro z hz
  rw [Set.mem_ofPred]
  linarith [hT z hz, M.cast_nonneg (α := ℝ)]

/-- `c ⬝ᵥ ·` preserves the size of a set `T` of lattice points of norm at most `M`. -/
private lemma card_image_dotProduct (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hT : ∀ z ∈ T, ‖toE z‖ ≤ M) : #(T.image (c ⬝ᵥ ·)) = #T :=
  card_image_of_injOn (injOn_dotProduct_of_norm_le hc hT)

/-- Reading a set `T` of lattice points of norm at most `M` as integers creates no new three-term
progressions: every pair of `T.image (c ⬝ᵥ ·)` summing to twice an element is the image of a pair
of `T` summing to twice an element. -/
private lemma card_filter_add_mem_image_two_mul_image_dotProduct_le
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hT : ∀ z ∈ T, ‖toE z‖ ≤ M) :
    #{p ∈ T.image (c ⬝ᵥ ·) ×ˢ T.image (c ⬝ᵥ ·) | p.1 + p.2 ∈ (T.image (c ⬝ᵥ ·)).image (2 * ·)} ≤
      #{p ∈ T ×ˢ T | p.1 + p.2 ∈ T.image (2 * ·)} := by
  apply card_le_card_of_surjOn (Prod.map (c ⬝ᵥ ·) (c ⬝ᵥ ·))
  rintro ⟨x, y⟩ hp
  simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq] at hp
  obtain ⟨⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, _, ⟨e, he, rfl⟩, heab⟩ := hp
  refine ⟨(a, b), ?_, rfl⟩
  simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq]
  refine ⟨⟨ha, hb⟩, e, he, ?_⟩
  rw [two_mul]
  apply injOn_dotProduct hc (norm_toE_add_le (hT e he) (hT e he))
    (norm_toE_add_le (hT a ha) (hT b hb))
  simpa [two_mul, dotProduct_add] using heab

/-- Let `T' = {z ∈ T | c ⬝ᵥ z ∈ B'}`. Every sum of two elements of `T.image (c ⬝ᵥ ·)` outside
`B' + B'` is the image of a sum of two points of `T` outside `T' + T'`. -/
private lemma card_add_sdiff_add_image_dotProduct_le (B' : Finset ℤ) :
    #((T.image (c ⬝ᵥ ·) + T.image (c ⬝ᵥ ·)) \ (B' + B')) ≤
      #((T + T) \ ({z ∈ T | c ⬝ᵥ z ∈ B'} + {z ∈ T | c ⬝ᵥ z ∈ B'})) := by
  apply card_le_card_of_surjOn (c ⬝ᵥ ·)
  intro y hy
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, Finset.mem_add, mem_image] at hy
  obtain ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hy⟩ := hy
  refine ⟨a + b, ?_, dotProduct_add _ _ _⟩
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, Finset.mem_add, mem_filter]
  refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
  rintro ⟨a', ⟨_, ha'⟩, b', ⟨_, hb'⟩, hab⟩
  refine hy ⟨_, ha', _, hb', ?_⟩
  rw [← dotProduct_add, hab, dotProduct_add]

/-- Let `T' = {z ∈ T | c ⬝ᵥ z ∈ B'}`. Removing `T'` from a set `T` of lattice points of norm at
most `M` removes at most as many points as removing `B'` from `T.image (c ⬝ᵥ ·)`. -/
private lemma card_sdiff_filter_le (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hT : ∀ z ∈ T, ‖toE z‖ ≤ M) (B' : Finset ℤ) :
    #(T \ {z ∈ T | c ⬝ᵥ z ∈ B'}) ≤ #(T.image (c ⬝ᵥ ·) \ B') := by
  rw [← filter_not]
  apply card_le_card_of_injOn (c ⬝ᵥ ·) _
    ((injOn_dotProduct_of_norm_le hc hT).mono (filter_subset _ _))
  intro z hz
  simp only [coe_filter, Set.mem_ofPred_eq, coe_sdiff, Set.mem_sdiff, mem_coe] at hz ⊢
  obtain ⟨hz, hzB⟩ := hz
  exact ⟨mem_image_of_mem _ hz, hzB⟩

/-- **The robust sumset property, transported.** Let `T` be a set of lattice points of norm at most
`M` such that removing at most `r * #T` points from `T` removes at most `#T / 80` sums. Then
removing at most `r * #B₀` points from `B₀ = T.image (c ⬝ᵥ ·)` removes at most `#B₀ / 80`
sums. -/
private lemma mul_card_add_sdiff_add_image_dotProduct_le
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hT : ∀ z ∈ T, ‖toE z‖ ≤ M) {r : ℝ}
    (h : ∀ T' : Finset (Fin d → ℤ), #(T \ T') ≤ r * #T → 80 * #((T + T) \ (T' + T')) ≤ #T)
    {B' : Finset ℤ} (hB' : #(T.image (c ⬝ᵥ ·) \ B') ≤ r * #(T.image (c ⬝ᵥ ·))) :
    80 * #((T.image (c ⬝ᵥ ·) + T.image (c ⬝ᵥ ·)) \ (B' + B')) ≤ #(T.image (c ⬝ᵥ ·)) := by
  rw [card_image_dotProduct hc hT] at hB' ⊢
  grw [card_add_sdiff_add_image_dotProduct_le]
  apply h
  grw [card_sdiff_filter_le hc hT]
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
    0 < s.sup Int.natAbs := by
  grw [← le_sup hx]
  simpa using hx₀

/-- If `‖toE c‖ ≤ C * M ^ (d - 1)` with `d ≥ 1`, then `‖toE c‖ * M ≤ C * M ^ d`. -/
private lemma norm_toE_mul_le [NeZero d] {C : ℝ} (hC : ‖toE c‖ ≤ C * M ^ (d - 1)) :
    ‖toE c‖ * M ≤ C * M ^ d := by
  grw [hC]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel NeZero.one_le]

/-- The integer `c ⬝ᵥ z` is at most `‖toE c‖ * ‖toE z‖` in absolute value. -/
private lemma abs_dotProduct_le (c z : Fin d → ℤ) : |((c ⬝ᵥ z : ℤ) : ℝ)| ≤ ‖toE c‖ * ‖toE z‖ := by
  rw [← inner_toE_toE]
  exact abs_real_inner_le_norm _ _

/-- Let `T` be a set of lattice points of norm at most `M` with at least
`η / 4 * unitBallVolume d * M ^ d` points, and let
`‖toE c‖ * M ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ d`. If `4 * 16 ^ (d + 1) * d ≤ Λ * η`,
then the integers `c ⬝ᵥ z` with `z ∈ T` are at most `Λ * #(T.image (c ⬝ᵥ ·))` in absolute
value. -/
private lemma sup_natAbs_image_dotProduct_le {η Λ : ℝ}
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) (hT : ∀ z ∈ T, ‖toE z‖ ≤ M)
    (hcn : ‖toE c‖ * M ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ d) (hη : 0 < η)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #T) (hΛ : 4 * 16 ^ (d + 1) * d ≤ Λ * η) :
    (T.image (c ⬝ᵥ ·)).sup Int.natAbs ≤ Λ * #(T.image (c ⬝ᵥ ·)) := by
  have hΛ₀ : 0 ≤ Λ := by nlinarith [(by positivity : (0 : ℝ) ≤ 4 * 16 ^ (d + 1) * d)]
  have hN : (((T.image (c ⬝ᵥ ·)).sup Int.natAbs : ℕ) : ℝ) ≤ ‖toE c‖ * M := by
    grw [← Nat.floor_le (by positivity : 0 ≤ ‖toE c‖ * M)]
    norm_cast
    apply Finset.sup_le
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    rw [Nat.le_floor_iff (by positivity), Nat.cast_natAbs, Int.cast_abs]
    grw [abs_dotProduct_le, hT z hz]
  rw [card_image_dotProduct hc hT]
  grw [hN, hcn, ← hcard]
  linarith [mul_le_mul_of_nonneg_right hΛ
    (mul_nonneg (unitBallVolume_pos d).le (by positivity) : (0 : ℝ) ≤ unitBallVolume d * M ^ d)]

/-! ### The trimmed shell -/

/-- A lattice point of the shell has norm at most `M`. -/
private lemma norm_le_of_mem_latticeShell {η : ℝ} {z : Fin d → ℤ} (hz : z ∈ latticeShell d M η) :
    ‖toE z‖ ≤ M :=
  (mem_latticeShell.1 hz).2

/-- A lattice point of the shell of radii `(1 - η) * M` and `M`, where `η < 1` and `M ≥ 1`, is not
read as `0`. -/
private lemma dotProduct_ne_zero_of_mem_latticeShell {η : ℝ}
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) (hM : 1 ≤ M) (hη₁ : η < 1)
    {z : Fin d → ℤ} (hz : z ∈ latticeShell d M η) : c ⬝ᵥ z ≠ 0 := by
  obtain ⟨hz₁, hz₂⟩ := mem_latticeShell.1 hz
  apply hc z _ (by linarith [M.cast_nonneg (α := ℝ)])
  rintro rfl
  rw [toE_zero, norm_zero] at hz₁
  nlinarith [(Nat.one_le_cast.2 hM : (1 : ℝ) ≤ M)]

/-- For `M` large and every unit vector `u`, the trimmed shell has between
`η / 4 * unitBallVolume d * M ^ d` and `2 * d * η * unitBallVolume d * M ^ d` points, when its caps
are small. -/
private lemma exists_forall_le_card_trimmedShell_and_card_trimmedShell_le [NeZero d]
    {η κ ε₀ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2) (hε₀₁ : ε₀ ≤ 1 / 5)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ u) ∧
        #(trimmedShell d M η κ u) ≤ 2 * d * η * unitBallVolume d * M ^ d := by
  obtain ⟨M₁, hM₁⟩ := exists_forall_le_card_latticeShell (NeZero.one_le : 1 ≤ d) hη hη₁
  obtain ⟨M₂, hM₂⟩ := exists_forall_card_latticeShell_le (NeZero.one_le : 1 ≤ d) hη hη₁
  obtain ⟨M₃, hM₃⟩ :=
    exists_forall_card_latticeShell_sdiff_trimmedShell_le (d := d) (η := η) hκ hκ₁
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro M hM u hu
  rw [ge_iff_le, max_le_iff, max_le_iff] at hM
  obtain ⟨h₁, h₂, h₃⟩ := hM
  constructor
  · have := hM₁ M h₁
    rw [← card_sdiff_add_card_eq_card (trimmedShell_subset (κ := κ) (u := u))] at this
    push_cast at this
    nlinarith [hM₃ M h₃ u hu, mul_le_mul_of_nonneg_right hcap (by positivity : (0 : ℝ) ≤ M ^ d),
      mul_le_mul_of_nonneg_right hε₀₁ (mul_pos hη (unitBallVolume_pos d)).le,
      mul_pos hη (unitBallVolume_pos d)]
  · grw [card_le_card trimmedShell_subset]
    exact hM₂ M h₂

/-- A point of the trimmed shell has norm at most `M`. -/
private lemma norm_le_of_mem_trimmedShell {η κ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {z : Fin d → ℤ} (hz : z ∈ trimmedShell d M η κ u) : ‖toE z‖ ≤ M :=
  norm_le_of_mem_latticeShell (trimmedShell_subset hz)

/-- The integers read from the trimmed shell form a symmetric set. -/
private lemma neg_mem_image_dotProduct_trimmedShell {η κ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {x : ℤ} (hx : x ∈ (trimmedShell d M η κ u).image (c ⬝ᵥ ·)) :
    -x ∈ (trimmedShell d M η κ u).image (c ⬝ᵥ ·) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  rw [← dotProduct_neg]
  exact mem_image_of_mem _ (neg_mem_trimmedShell hz)

/-- **Few three-term progressions, transported.** Let `T` be a set of points of the shell with at
least `η / 4 * unitBallVolume d * M ^ d` points, where `1 ≤ √(2 * η) * M`. If
`4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d`, then at most `δ * #B₀ ^ 2` pairs of
`B₀ = T.image (c ⬝ᵥ ·)` sum to twice an element of `B₀`. -/
private lemma card_filter_add_mem_image_two_mul_image_dotProduct_le_mul {η δ : ℝ}
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hTL : T ⊆ latticeShell d M η) (hη : 0 < η) (hη₁ : η ≤ 1) (hηM : 1 ≤ √(2 * η) * M)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #T)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d) :
    #{p ∈ T.image (c ⬝ᵥ ·) ×ˢ T.image (c ⬝ᵥ ·) | p.1 + p.2 ∈ (T.image (c ⬝ᵥ ·)).image (2 * ·)} ≤
      δ * #(T.image (c ⬝ᵥ ·)) ^ 2 := by
  have hT : ∀ z ∈ T, ‖toE z‖ ≤ M := fun z hz ↦ norm_le_of_mem_latticeShell (hTL hz)
  have hδ₀ : 0 ≤ δ := by
    nlinarith [mul_pos hη (unitBallVolume_pos d), pow_pos (by positivity : 0 < 3 * √(2 * η)) d]
  grw [card_filter_add_mem_image_two_mul_image_dotProduct_le hc hT,
    card_filter_add_mem_image_two_mul_le hTL hη₁, card_image_dotProduct hc hT, sq,
    mul_left_comm δ]
  gcongr
  grw [← hcard, (by linarith : 2 * (√(2 * η) * M) + 1 ≤ 3 * √(2 * η) * M), mul_pow]
  linarith [mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ M ^ d)]

/-! ### The endpoint -/

/-- The unit vector `‖toE c‖⁻¹ • toE c` in the direction of `toE c`. -/
private noncomputable def direction (c : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ‖toE c‖⁻¹ • toE c

/-- For `c ≠ 0`, `direction c` is a unit vector. -/
private lemma norm_direction (hc : c ≠ 0) : ‖direction c‖ = 1 :=
  norm_smul_inv_norm (by simpa [← toE_zero] using toE_injective.ne hc)

/-- The integer `c ⬝ᵥ z` is `‖toE c‖` times the component of `toE z` along `direction c`. -/
private lemma intCast_dotProduct_eq (c z : Fin d → ℤ) :
    ((c ⬝ᵥ z : ℤ) : ℝ) = ‖toE c‖ * ⟪direction c, toE z⟫ := by
  rw [direction, real_inner_smul_left, inner_toE_toE]
  obtain h | h := eq_or_ne ‖toE c‖ 0
  · rw [norm_eq_zero, ← toE_zero, toE_injective.eq_iff] at h
    simp [h]
  · rw [mul_inv_cancel_left₀ h]

/-- Let `z` and `w` be points of the trimmed shell in the direction of `toE c`, with
`⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M`. Then `c ⬝ᵥ z` exceeds `c ⬝ᵥ w` by at most
`‖toE c‖ * θ * M`. -/
private lemma dotProduct_sub_dotProduct_le {η κ θ : ℝ} {z w : Fin d → ℤ}
    (hw : w ∈ trimmedShell d M η κ (direction c))
    (hz0 : ⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M) :
    ((c ⬝ᵥ z - c ⬝ᵥ w : ℤ) : ℝ) ≤ ‖toE c‖ * θ * M := by
  obtain ⟨-, hw0⟩ := mem_trimmedShell.1 hw
  push_cast
  rw [intCast_dotProduct_eq, intCast_dotProduct_eq, ← mul_sub, mul_assoc]
  gcongr
  linarith [neg_le_of_abs_le hw0]

/-- **The endpoint.** Let `-N` be read from a point of the trimmed shell `T` in the direction of
`toE c`, and let `T` have at least `10 * (‖toE c‖ * θ * M)` points. Then every point `z ∈ T` with
`⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M` is read as an integer `b` with `10 * (b + N) ≤ #T`. -/
private lemma card_filter_le_card_filter_image_dotProduct {η κ θ : ℝ}
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) {N : ℕ}
    (hN : -(N : ℤ) ∈ (trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·))
    (hcard : 10 * (‖toE c‖ * θ * M) ≤ #(trimmedShell d M η κ (direction c))) :
    #{z ∈ trimmedShell d M η κ (direction c) | ⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M} ≤
      #{b ∈ (trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·) |
        10 * (b + N) ≤ (#((trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·)) : ℤ)} := by
  rw [card_image_dotProduct hc fun _ ↦ norm_le_of_mem_trimmedShell]
  obtain ⟨w, hw, hwN⟩ := mem_image.1 hN
  apply card_le_card_of_injOn (c ⬝ᵥ ·) _
    ((injOn_dotProduct_of_norm_le hc fun _ ↦ norm_le_of_mem_trimmedShell).mono
      (filter_subset _ _))
  intro z hz
  simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨hz, hz0⟩ := hz
  refine ⟨mem_image_of_mem _ hz, ?_⟩
  have := dotProduct_sub_dotProduct_le hw hz0
  rw [hwN] at this
  push_cast at this
  rify
  linarith

/-- **Many integers near the left end.** Let `B₀` be read from the trimmed shell `T` in the
direction of `toE c`, with `-N ∈ B₀`, and let
`‖toE c‖ * M ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ d`. If `T` has between
`η / 4 * unitBallVolume d * M ^ d` and `2 * d * η * unitBallVolume d * M ^ d` points, and at least
`θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d` of them have
`⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M`, then more than `μ * #B₀` elements `b ∈ B₀` have
`10 * (b + N) ≤ #B₀`. -/
private lemma lt_card_filter_image_dotProduct {η κ θ μ : ℝ}
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) (hM : 1 ≤ M) {N : ℕ}
    (hN : -(N : ℤ) ∈ (trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·)) (hθ : 0 < θ)
    (hκ : 0 < κ) (hη : 0 < η)
    (hcn : ‖toE c‖ * M ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ d)
    (hθη : 40 * 16 ^ (d + 1) * d * θ ≤ η)
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ (direction c)))
    (hcard₁ : #(trimmedShell d M η κ (direction c)) ≤ 2 * d * η * unitBallVolume d * M ^ d)
    (hcount : θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d ≤
      #{z ∈ trimmedShell d M η κ (direction c) | ⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M})
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η) :
    μ * #((trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·)) <
      #{b ∈ (trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·) |
        10 * (b + N) ≤ (#((trimmedShell d M η κ (direction c)).image (c ⬝ᵥ ·)) : ℤ)} := by
  have hend : 10 * (‖toE c‖ * θ * M) ≤ #(trimmedShell d M η κ (direction c)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcn (by linarith : (0 : ℝ) ≤ 10 * θ),
      mul_le_mul_of_nonneg_right hθη
        (mul_nonneg (unitBallVolume_pos d).le (by positivity) : (0 : ℝ) ≤ unitBallVolume d * M ^ d)]
  have hpos : 0 < θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d :=
    mul_pos (mul_pos (mul_pos (mul_pos hθ (unitBallVolume_pos _))
      (pow_pos (Real.sqrt_pos.2 hκ) _)) (lt_min hκ hη)) (pow_pos (Nat.cast_pos.2 hM) d)
  grw [← card_filter_le_card_filter_image_dotProduct hc hN hend, ← hcount,
    card_image_dotProduct hc fun _ ↦ norm_le_of_mem_trimmedShell]
  obtain hμ₀ | hμ₀ := le_or_gt μ 0
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hcard₁ hμ₀.le,
      mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ M ^ d)]

/-- If `40 * 16 ^ (d + 1) * d * θ ≤ η` with `d ≥ 1` and `θ > 0`, then `θ ≤ η / 4`. -/
private lemma le_div_four_of_mul_le [NeZero d] {η θ : ℝ} (hθ : 0 < θ)
    (hθη : 40 * 16 ^ (d + 1) * d * θ ≤ η) : θ ≤ η / 4 := by
  have h : (4 : ℝ) ≤ 40 * 16 ^ (d + 1) * d := by
    nlinarith [(Nat.one_le_cast.2 NeZero.one_le : (1 : ℝ) ≤ d),
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := d + 1)]
  linarith [mul_le_mul_of_nonneg_right h hθ.le]

/-- If `c ⬝ᵥ w ≠ 0` for every nonzero lattice point `w` of norm at most `4 * M`, where `d ≥ 1` and
`M ≥ 1`, then `c ≠ 0`. -/
private lemma ne_zero_of_forall_dotProduct_ne_zero [NeZero d] (hM : 1 ≤ M)
    (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) : c ≠ 0 := by
  rintro rfl
  apply hc (Pi.single 0 1) (by simp) _ (zero_dotProduct _)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_toE_sq]
  norm_cast
  simp [Pi.single_apply]
  grind

/-- **The counterexample at a fixed scale `M`.** Let `c ⬝ᵥ w ≠ 0` for every nonzero lattice point
`w` of norm at most `4 * M`, with `‖toE c‖ ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1)`.
Let `T = trimmedShell d M η κ (direction c)` have between `η / 4 * unitBallVolume d * M ^ d` and
`2 * d * η * unitBallVolume d * M ^ d` points, with the robust sumset property at threshold `ε₀`
and many points near its face in the direction `-direction c`. Then the padding of
`T.image (c ⬝ᵥ ·)` is the counterexample. -/
private lemma exists_counterexample_of_trimmedShell [NeZero d] {η κ θ ε₀ Λ δ μ ν ε : ℝ}
    (hη : 0 < η) (hη₁ : η < 1) (hκ : 0 < κ) (hθ : 0 < θ) (hM : 1 ≤ M)
    (hηM : 1 ≤ √(2 * η) * M) (hc : ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0)
    (hcn : ‖toE c‖ ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1))
    (hcard : η / 4 * unitBallVolume d * M ^ d ≤ #(trimmedShell d M η κ (direction c)))
    (hcard₁ : #(trimmedShell d M η κ (direction c)) ≤ 2 * d * η * unitBallVolume d * M ^ d)
    (hcount : θ / 2 * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η * M ^ d ≤
      #{z ∈ trimmedShell d M η κ (direction c) | ⟪direction c, toE z⟫ ≤ (θ - (1 - κ)) * M})
    (hrobust : ∀ T' : Finset (Fin d → ℤ),
      #(trimmedShell d M η κ (direction c) \ T') ≤ ε₀ * #(trimmedShell d M η κ (direction c)) →
        80 * #((trimmedShell d M η κ (direction c) + trimmedShell d M η κ (direction c)) \
          (T' + T')) ≤ #(trimmedShell d M η κ (direction c)))
    (hθη : 40 * 16 ^ (d + 1) * d * θ ≤ η) (hΛ : 4 * 16 ^ (d + 1) * d ≤ Λ * η)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d)
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε) (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min ε₀ μ) :
    ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - δ) * #A ^ 2 ≤ #Γ ∧
      #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
        ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε) * #A ≤ #A' → (1 - ε) * #A ≤ #B' →
          #(restrictedSumset Γ) + ε * #A < #(A' + B') := by
  obtain ⟨z, hz⟩ : (trimmedShell d M η κ (direction c)).Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    grw [← hcard]
    exact mul_pos (mul_pos (by linarith) (unitBallVolume_pos d)) (pow_pos (Nat.cast_pos.2 hM) d)
  have hN := neg_sup_natAbs_mem ⟨_, mem_image_of_mem (c ⬝ᵥ ·) hz⟩
    fun _ ↦ neg_mem_image_dotProduct_trimmedShell
  exact exists_restrictedSumset_add_lt_card_add
    (sup_natAbs_pos (mem_image_of_mem _ hz)
      (dotProduct_ne_zero_of_mem_latticeShell hc hM hη₁ (trimmedShell_subset hz)))
    (fun _ ↦ neg_mem_image_dotProduct_trimmedShell) hN (fun _ ↦ abs_le_sup_natAbs)
    (sup_natAbs_image_dotProduct_le hc (fun _ ↦ norm_le_of_mem_trimmedShell)
      (norm_toE_mul_le hcn) hη hcard hΛ)
    (card_filter_add_mem_image_two_mul_image_dotProduct_le_mul hc trimmedShell_subset hη hη₁.le
      hηM hcard hδ)
    (fun _ _ ↦ mul_card_add_sdiff_add_image_dotProduct_le hc
      (fun _ ↦ norm_le_of_mem_trimmedShell) hrobust)
    (lt_card_filter_image_dotProduct hc hM hN hθ hκ hη (norm_toE_mul_le hcn) hθη hcard hcard₁
      hcount hμ) hν hν₁ hε hεΛ

/-- **The counterexample**, with explicit conditions on its parameters. Let `d ≥ 3`. The shell has
relative thickness `0 < η ≤ 1 / 4`, its caps of height `κ` are cut off, and the robust sumset
threshold `ε₀` and the number `K` of dyadic scales are as in
`AlmostAllBSG.Shell.exists_forall_card_add_sdiff_add_le_trimmedShell`. The endpoint window has width
`θ`, the integer set lies in an interval of length about `Λ` times its size, a proportion `μ` of it
lies near its left end, and `δ` bounds the proportion of three-term progressions. Then there are
`A ⊆ ℤ` and `Γ ⊆ A ×ˢ A` with at least `(1 - δ) * #A ^ 2` pairs and
`#(restrictedSumset Γ) ≤ (2 + ν) * #A`, such that every `A', B' ⊆ A` with at least `(1 - ε) * #A`
elements each have `#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
lemma exists_counterexample_of_le (hd : 3 ≤ d) {η κ θ ε₀ Λ δ μ ν ε : ℝ} {K : ℕ}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hK : 800 * d * 2 ^ d < η * 2 ^ K)
    (hε₀ : ε₀ * (2880 * K * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤ η ^ 2)
    (hε₀₁ : ε₀ ≤ 1 / 5) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 2)
    (hcap : 16 * κ * unitBallVolume (d - 1) * √(2 * κ) ^ (d - 1) ≤ ε₀ * η * unitBallVolume d)
    (hθ : 0 < θ) (hθη : 40 * 16 ^ (d + 1) * d * θ ≤ η) (hΛ : 4 * 16 ^ (d + 1) * d ≤ Λ * η)
    (hδ : 4 * (3 * √(2 * η)) ^ d ≤ δ * η * unitBallVolume d)
    (hμ : 8 * d * η * unitBallVolume d * μ ≤
      θ * unitBallVolume (d - 1) * √κ ^ (d - 3) * min κ η)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε) (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min (ε₀ / 2) μ) :
    ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - δ) * #A ^ 2 ≤ #Γ ∧
      #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
        ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε) * #A ≤ #A' → (1 - ε) * #A ≤ #B' →
          #(restrictedSumset Γ) + ε * #A < #(A' + B') := by
  have : NeZero d := ⟨by grind⟩
  obtain ⟨M, hsize, hcount, hrobust, ⟨c, hc, hcn⟩, hM, hηM⟩ :=
    ((Filter.eventually_atTop.2
      (exists_forall_le_card_trimmedShell_and_card_trimmedShell_le hη (by linarith) hκ hκ₁ hε₀₁
        hcap)).and <|
    (Filter.eventually_atTop.2 (exists_forall_le_card_filter_trimmedShell hd hη hη₁ hκ hκ₁ hθ
      (le_div_four_of_mul_le hθ hθη))).and <|
    (Filter.eventually_atTop.2 (exists_forall_card_add_sdiff_add_le_trimmedShell hd hη hη₁ hK hε₀
      hε₀₁ hκ hκ₁ hcap)).and <|
    (Filter.eventually_atTop.2 (exists_forall_exists_dotProduct_ne_zero hd)).and <|
    (Filter.eventually_ge_atTop 1).and <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 2 * η))).eventually_ge_atTop 1).exists
  have hu := norm_direction (ne_zero_of_forall_dotProduct_ne_zero hM hc)
  obtain ⟨hcard, hcard₁⟩ := hsize _ hu
  exact exists_counterexample_of_trimmedShell hη (by linarith) hκ hθ hM hηM hc hcn hcard hcard₁
    (hcount _ hu) (hrobust _ hu) hθη hΛ hδ hμ hν hν₁ hε hεΛ

end AlmostAllBSG
