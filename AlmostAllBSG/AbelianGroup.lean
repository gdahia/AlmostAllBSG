/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.ArithmeticRemoval
import AlmostAllBSG.Cleanup
import Mathlib.Data.Finset.CastCard

/-!
# The almost-all Balog–Szemerédi–Gowers theorem in an abelian group

This file proves Theorem 1.1 of Shao, *On an almost all version of the Balog–Szemerédi–Gowers
theorem*, in an arbitrary abelian group.

For `Γ ⊆ A ×ˢ B`, the restricted sumset `restrictedSumset Γ` is the set of sums `a + b` with
`(a, b) ∈ Γ`. Theorem 1.1 says that if `#A = #B = N`, `#Γ ≥ (1 - δ) * N ^ 2` and
`#(restrictedSumset Γ) ≤ K * N`, where `δ` is small in terms of `K` and `ε`, then there are `A' ⊆ A`
and `B' ⊆ B` with at least `(1 - ε) * N` elements each and
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`.

We first prove a form for sets of unequal sizes, in which `Γ` is the set of pairs whose sum lies in
a given set `P`. Its proof applies the two cleanup lemmas of `AlmostAllBSG.Cleanup` in turn. The
covering bound removes few elements and leaves sets `X₁` and `Y₁` with
`#(X₁ + Y₁) ≤ 4 * L ^ 3 * min #X₁ #Y₁`. The sharp cleanup, which rests on a removal property of the
sets of small doubling, then applies to `X₁` and `Y₁`. The removal property is a hypothesis of
`exists_subset_card_sdiff_le_card_add_le_of_isRemovable`, so that the same argument gives the
polynomial bound of `AlmostAllBSG.VectorSpace` from the arithmetic removal lemma in vector spaces.

## Main definitions

* `AlmostAllBSG.restrictedSumset`: the restricted sumset of a set of pairs.
* `AlmostAllBSG.delta`: the modulus `delta L η`.

## Main statements

* `AlmostAllBSG.exists_subset_card_sdiff_le_card_add_le_of_card_le`: the almost-all
  Balog–Szemerédi–Gowers theorem for sets of unequal sizes, with the modulus `delta L η`.
* `AlmostAllBSG.exists_subset_card_add_le_card_restrictedSumset_add`: Theorem 1.1 of Shao, with
  `δ = delta K ε`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`: the proportion of pairs whose sum may
lie outside `P` in `exists_subset_card_sdiff_le_card_add_le_of_card_le`. It is small enough for the
covering bound and for the sharp cleanup at the doubling `4 * L ^ 3`. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / 16) (ArithmeticRemoval.removalConst (16 * (4 * L ^ 3) ^ 7) (η / (8 * L ^ 3)) / 4)

variable {L η : ℝ}

/-- The modulus is positive. -/
lemma delta_pos (hL : 1 ≤ L) (hη : 0 < η) : 0 < delta L η :=
  lt_min (by positivity)
    (div_pos (ArithmeticRemoval.removalConst_pos (by positivity) (by positivity)) (by positivity))

/-- The modulus is at most `η / 16`. -/
lemma delta_le (L η : ℝ) : delta L η ≤ η / 16 := by
  simp [delta]

/-- Four times the modulus lies below the threshold of the sharp cleanup at the doubling `4 * L ^ 3`
and the deletion proportion `η / 2`. -/
lemma four_mul_delta_le (L η : ℝ) :
    4 * delta L η ≤
      ArithmeticRemoval.removalConst (16 * (4 * L ^ 3) ^ 7) (η / 2 / (4 * L ^ 3)) := by
  rw [delta, div_div, (by ring : 2 * (4 * L ^ 3) = 8 * L ^ 3)]
  grw [min_le_right]
  linarith

/-- If `s * (x * y) ≤ 2 * p ^ 3` with `0 ≤ p ≤ L * min x y`, then `s ≤ 2 * L ^ 3 * min x y`. -/
private lemma le_of_mul_le_two_mul_pow_three {s x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hpL : p ≤ L * min x y) (h : s * (x * y) ≤ 2 * p ^ 3) :
    s ≤ 2 * L ^ 3 * min x y := by
  have hn : 0 < min x y := lt_min hx hy
  refine le_of_mul_le_mul_right ?_ (pow_pos hn 2)
  nlinarith [pow_le_pow_left₀ hp hpL 3, mul_le_mul_of_nonneg_left
    (mul_le_mul (min_le_left x y) (min_le_right x y) hn.le hx.le) hs]

/-- A subset `X₁ ⊆ X` missing at most `ρ * #X` elements has at least `(1 - ρ) * #X` elements. -/
lemma sub_mul_le_card_of_card_sdiff_le {G : Type*} [DecidableEq G] {X X₁ : Finset G} {ρ : ℝ}
    (hX₁ : X₁ ⊆ X) (h : #(X \ X₁) ≤ ρ * #X) : (1 - ρ) * #X ≤ #X₁ := by
  rw [cast_card_sdiff hX₁] at h
  linarith

/-- Removing at most `a` elements from `X` and then at most `b` from the result removes at most
`a + b` elements from `X`. -/
private lemma card_sdiff_le_add {G : Type*} [DecidableEq G] {X X₁ X₀ : Finset G} {a b : ℝ}
    (hX₁ : X₁ ⊆ X) (hX₀ : X₀ ⊆ X₁) (h₁ : #(X \ X₁) ≤ a) (h₀ : #(X₁ \ X₀) ≤ b) :
    #(X \ X₀) ≤ a + b := by
  rw [cast_card_sdiff (hX₀.trans hX₁)]
  rw [cast_card_sdiff hX₁] at h₁
  rw [cast_card_sdiff hX₀] at h₀
  linarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X Y P : Finset G}

/-- Pruning by the covering bound. If at most a `δ` proportion of the pairs of `X ×ˢ Y` have their
sum outside `P`, where `#P ≤ L * min #X #Y` and `δ ≤ η / 16`, then the covering bound removes at
most `η / 2 * #X` elements from `X` and at most `η / 2 * #Y` from `Y` and leaves sets `X₁` and `Y₁`,
each with at least half the elements, with `#(X₁ + Y₁) ≤ 4 * L ^ 3 * min #X₁ #Y₁`. -/
private lemma exists_subset_card_add_le_mul_min_of_le (hX : X.Nonempty) (hY : Y.Nonempty)
    (hL : 1 ≤ L) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y) {δ : ℝ} (hδ : 0 < δ)
    (hδη : δ ≤ η / 16) (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, #(X \ X₁) ≤ η / 2 * #X ∧ #(Y \ Y₁) ≤ η / 2 * #Y ∧
      (#X : ℝ) ≤ 2 * #X₁ ∧ (#Y : ℝ) ≤ 2 * #Y₁ ∧ #(X₁ + Y₁) ≤ 4 * L ^ 3 * min (#X₁ : ℝ) #Y₁ := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hS₁⟩ :=
    Cleanup.exists_subset_card_sdiff_le_card_add_mul_le (ρ := η / 2) hX hY hδ (by linarith)
      (by linarith) hbad
  have hX₁c : (#X : ℝ) ≤ 2 * #X₁ := by nlinarith [sub_mul_le_card_of_card_sdiff_le hX₁ hX₁d]
  have hY₁c : (#Y : ℝ) ≤ 2 * #Y₁ := by nlinarith [sub_mul_le_card_of_card_sdiff_le hY₁ hY₁d]
  refine ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hX₁c, hY₁c, ?_⟩
  have hmin : min (#X : ℝ) #Y ≤ 2 * min (#X₁ : ℝ) #Y₁ := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min hX₁c hY₁c
  nlinarith [le_of_mul_le_two_mul_pow_three (L := L) (by exact_mod_cast hX.card_pos)
    (by exact_mod_cast hY.card_pos) (by positivity) (by positivity) hP hS₁, one_le_pow₀ (n := 3) hL]

omit [AddCommGroup G] [DecidableEq G] in
/-- A set `X₁` with `#X ≤ 2 * #X₁` is nonempty when `X` is. -/
private lemma nonempty_of_card_le_two_mul {X₁ : Finset G} (hX : X.Nonempty)
    (h : (#X : ℝ) ≤ 2 * #X₁) : X₁.Nonempty := by
  rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
  linarith [(Nat.cast_pos (α := ℝ)).2 hX.card_pos]

/-- Passing to subsets `X₁ ⊆ X` and `Y₁ ⊆ Y` with at least half the elements each at most quadruples
the proportion of pairs whose sum lies outside `P`. -/
private lemma card_filter_add_notMem_le_four_mul {X₁ Y₁ : Finset G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hX₁ : X₁ ⊆ X) (hY₁ : Y₁ ⊆ Y) (hX₁c : (#X : ℝ) ≤ 2 * #X₁) (hY₁c : (#Y : ℝ) ≤ 2 * #Y₁)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    #{p ∈ X₁ ×ˢ Y₁ | p.1 + p.2 ∉ P} ≤ 4 * δ * (#X₁ * #Y₁) := by
  grw [filter_subset_filter _ (product_subset_product hX₁ hY₁), hbad, hX₁c, hY₁c]
  linarith

/-- **The almost-all Balog–Szemerédi–Gowers theorem, for any removal threshold.** Let `X` and `Y` be
finite nonempty subsets of an abelian group, let `L ≥ 1` and `0 < η ≤ 1`, and let `P` be a finite
set with `#P ≤ L * min #X #Y`. Let `0 < δ ≤ η / 16` be such that every set `Z` with
`#(Z + Z) ≤ 16 * (4 * L ^ 3) ^ 7 * #Z` is `(η / 2 / (4 * L ^ 3), 4 * δ)`-removable. If at most
`δ * #X * #Y` pairs of `X ×ˢ Y` have their sum outside `P`, then one can remove at most `η * #X`
elements from `X` and at most `η * #Y` elements from `Y` so that the sumset of the remaining sets
has at most `#P + η * min #X #Y` elements. -/
lemma exists_subset_card_sdiff_le_card_add_le_of_isRemovable (hX : X.Nonempty) (hY : Y.Nonempty)
    (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y) {δ : ℝ} (hδ : 0 < δ)
    (hδη : δ ≤ η / 16)
    (hrem : ∀ Z : Finset G, #(Z + Z) ≤ 16 * (4 * L ^ 3) ^ 7 * #Z →
      ArithmeticRemoval.IsRemovable Z (η / 2 / (4 * L ^ 3)) (4 * δ))
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hX₁c, hY₁c, hS⟩ :=
    exists_subset_card_add_le_mul_min_of_le hX hY hL hη₁ hP hδ hδη hbad
  obtain ⟨X₀, hX₀, Y₀, hY₀, hX₀d, hY₀d, hS₀⟩ :=
    Cleanup.exists_subset_card_sdiff_le_card_add_le_of_isRemovable (ρ := η / 2)
      (nonempty_of_card_le_two_mul hX hX₁c) (nonempty_of_card_le_two_mul hY hY₁c)
      (by nlinarith [one_le_pow₀ (n := 3) hL]) (by positivity) hS hrem
      (card_filter_add_notMem_le_four_mul hδ.le hX₁ hY₁ hX₁c hY₁c hbad)
  have hmin₁ : min (#X₁ : ℝ) #Y₁ ≤ min (#X : ℝ) #Y := by gcongr
  refine ⟨X₀, hX₀.trans hX₁, Y₀, hY₀.trans hY₁, ?_, ?_, ?_⟩
  · nlinarith [card_sdiff_le_add hX₁ hX₀ hX₁d hX₀d, min_le_left (#X : ℝ) #Y]
  · nlinarith [card_sdiff_le_add hY₁ hY₀ hY₁d hY₀d, min_le_right (#X : ℝ) #Y]
  · nlinarith

/-- **The almost-all Balog–Szemerédi–Gowers theorem.** Let `X` and `Y` be finite nonempty subsets of
an abelian group, let `L ≥ 1` and `0 < η ≤ 1`, and let `P` be a finite set with
`#P ≤ L * min #X #Y`. If at most `delta L η * #X * #Y` pairs of `X ×ˢ Y` have their sum outside `P`,
then one can remove at most `η * #X` elements from `X` and at most `η * #Y` elements from `Y` so
that the sumset of the remaining sets has at most `#P + η * min #X #Y` elements. -/
lemma exists_subset_card_sdiff_le_card_add_le_of_card_le (hX : X.Nonempty) (hY : Y.Nonempty)
    (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y := by
  refine exists_subset_card_sdiff_le_card_add_le_of_isRemovable hX hY hL hη hη₁ hP
    (delta_pos hL hη) (delta_le L η) ?_ hbad
  intro Z hZ
  exact (ArithmeticRemoval.isRemovable_removalConst (by positivity) hZ (by positivity)).mono
    (four_mul_delta_le L η)

/-! ### Restricted sumsets -/

/-- The restricted sumset `A +_Γ B` of a set `Γ` of pairs: the sums `a + b` with `(a, b) ∈ Γ`. -/
def restrictedSumset (Γ : Finset (G × G)) : Finset G :=
  Γ.image fun x ↦ x.1 + x.2

/-- An element lies in the restricted sumset of `Γ` when it is the sum of a pair of `Γ`. -/
@[simp]
lemma mem_restrictedSumset {Γ : Finset (G × G)} {s : G} :
    s ∈ restrictedSumset Γ ↔ ∃ a b, (a, b) ∈ Γ ∧ a + b = s := by
  simp [restrictedSumset]

/-- The restricted sumset of `Γ ⊆ A ×ˢ B` lies in `A + B`. -/
lemma restrictedSumset_subset_add {A B : Finset G} {Γ : Finset (G × G)} (hΓ : Γ ⊆ A ×ˢ B) :
    restrictedSumset Γ ⊆ A + B := by
  intro s hs
  obtain ⟨a, b, hab, rfl⟩ := mem_restrictedSumset.1 hs
  obtain ⟨ha, hb⟩ := mem_product.1 (hΓ hab)
  exact add_mem_add ha hb

/-- If `Γ ⊆ A ×ˢ B` has at least `(1 - δ) * #A * #B` pairs, then at most `δ * #A * #B` pairs of
`A ×ˢ B` have their sum outside `restrictedSumset Γ`. -/
lemma card_filter_add_notMem_restrictedSumset_le {A B : Finset G} {Γ : Finset (G × G)} {δ : ℝ}
    (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - δ) * (#A * #B) ≤ #Γ) :
    #{p ∈ A ×ˢ B | p.1 + p.2 ∉ restrictedSumset Γ} ≤ δ * (#A * #B) := by
  have hsub : {p ∈ A ×ˢ B | p.1 + p.2 ∉ restrictedSumset Γ} ⊆ (A ×ˢ B) \ Γ := by
    rintro ⟨a, b⟩ hp
    grind [mem_restrictedSumset]
  grw [hsub, cast_card_sdiff hΓ, card_product]
  push_cast
  linarith

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1** of Shao, the almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let `Γ ⊆ A ×ˢ B`
have at least `(1 - delta K ε) * N ^ 2` pairs. If `#(restrictedSumset Γ) ≤ K * N`, then there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_subset_card_add_le_card_restrictedSumset_add {A B : Finset G}
    {Γ : Finset (G × G)} {N : ℕ} {K ε : ℝ} (hA : #A = N) (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - delta K ε) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N := by
  obtain rfl | hN := N.eq_zero_or_pos
  · refine ⟨∅, empty_subset _, ∅, empty_subset _, ?_⟩
    simp
  obtain ⟨A', hA', B', hB', hAd, hBd, hS'⟩ :=
    exists_subset_card_sdiff_le_card_add_le_of_card_le (P := restrictedSumset Γ)
      (card_pos.1 (by grind)) (card_pos.1 (by grind)) hK hε hε₁ (by simpa [hA, hB] using hS)
      (card_filter_add_notMem_restrictedSumset_le hΓ (by simpa [hA, hB, sq] using hΓcard))
  refine ⟨A', hA', B', hB', ?_, ?_, ?_⟩
  · simpa [hA] using sub_mul_le_card_of_card_sdiff_le hA' hAd
  · simpa [hB] using sub_mul_le_card_of_card_sdiff_le hB' hBd
  · simpa [hA, hB] using hS'

end AlmostAllBSG
