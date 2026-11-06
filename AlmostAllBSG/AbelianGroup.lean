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

This file proves the results of Shao, *On an almost all version of the Balog–Szemerédi–Gowers
theorem*, that hold in an arbitrary abelian group: Theorem 1.1, Lemma 2.7 and Proposition 3.1.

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
* `AlmostAllBSG.exists_forall_exists_subset_card_add_le_card_restrictedSumset_add`: Theorem 1.1 of
  Shao, as stated in the paper.
* `AlmostAllBSG.exists_subset_card_add_le_pow_three_mul_div`: Lemma 2.7 of Shao.
* `AlmostAllBSG.almostAllBSG_iff_removal`: Proposition 3.1 of Shao.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`: the proportion of pairs whose sum may
lie outside `P` in `exists_subset_card_sdiff_le_card_add_le_of_card_le`. It is small enough for the
covering bound and for the sharp cleanup at the doubling `4 * L ^ 3`. The numerals are natural
numbers, so that the definition contains no proofs. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) (ArithmeticRemoval.removalConst ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))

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
  push_cast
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
lemma card_sdiff_le_add {G : Type*} [DecidableEq G] {X X₁ X₀ : Finset G} {a b : ℝ} (hX₁ : X₁ ⊆ X)
    (hX₀ : X₀ ⊆ X₁) (h₁ : #(X \ X₁) ≤ a) (h₀ : #(X₁ \ X₀) ≤ b) :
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
lemma exists_subset_card_add_le_mul_min_of_le (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L)
    (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y) {δ : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η / 16)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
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

/-- Pruning by the covering bound, with the modulus `delta L η`. -/
lemma exists_subset_card_add_le_mul_min (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, #(X \ X₁) ≤ η / 2 * #X ∧ #(Y \ Y₁) ≤ η / 2 * #Y ∧
      (#X : ℝ) ≤ 2 * #X₁ ∧ (#Y : ℝ) ≤ 2 * #Y₁ ∧ #(X₁ + Y₁) ≤ 4 * L ^ 3 * min (#X₁ : ℝ) #Y₁ :=
  exists_subset_card_add_le_mul_min_of_le hX hY hL hη₁ hP (delta_pos hL hη) (delta_le L η) hbad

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

/-- **Theorem 1.1** of Shao, as stated in the paper. For all `K ≥ 1` and `ε > 0` there is `δ > 0`
such that, for all subsets `A` and `B` of an abelian group with `#A = #B = N` and every `Γ ⊆ A ×ˢ B`
with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N`, there are `A' ⊆ A` and
`B' ⊆ B` with at least `(1 - ε) * N` elements each and
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
lemma exists_forall_exists_subset_card_add_le_card_restrictedSumset_add {K ε : ℝ} (hK : 1 ≤ K)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (A B : Finset G) (Γ : Finset (G × G)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
      (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
        ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
          #(A' + B') ≤ #(restrictedSumset Γ) + ε * N := by
  refine ⟨delta K (min ε 1), delta_pos hK (lt_min hε one_pos), ?_⟩
  intro A B Γ N hA hB hΓ hΓcard hS
  obtain ⟨A', hA', B', hB', hAc, hBc, hS'⟩ := exists_subset_card_add_le_card_restrictedSumset_add
    hA hB hK (lt_min hε one_pos) (min_le_right _ _) hΓ hΓcard hS
  grw [min_le_left ε 1] at hAc hBc hS'
  exact ⟨A', hA', B', hB', hAc, hBc, hS'⟩

/-! ### Lemma 2.7 -/

/-- The elements of `A` with at most `r` missing partners in `B` along `Γ`. -/
private noncomputable def leftRich (A B : Finset G) (Γ : Finset (G × G)) (r : ℝ) : Finset G :=
  {a ∈ A | #{b ∈ B | (a, b) ∉ Γ} ≤ r}

/-- The elements of `B` with at most `r` missing partners in `A` along `Γ`. -/
private noncomputable def rightRich (A B : Finset G) (Γ : Finset (G × G)) (r : ℝ) : Finset G :=
  {b ∈ B | #{a ∈ A | (a, b) ∉ Γ} ≤ r}

omit [AddCommGroup G] in
/-- Counting the pairs of `A ×ˢ B` missing from `Γ` one element of `A` at a time. -/
private lemma sum_card_filter_notMem_left (A B : Finset G) (Γ : Finset (G × G)) :
    ∑ a ∈ A, #{b ∈ B | (a, b) ∉ Γ} = #((A ×ˢ B) \ Γ) := by
  rw [sdiff_eq_filter, card_filter, sum_product]
  simp [card_filter]

omit [AddCommGroup G] in
/-- Counting the pairs of `A ×ˢ B` missing from `Γ` one element of `B` at a time. -/
private lemma sum_card_filter_notMem_right (A B : Finset G) (Γ : Finset (G × G)) :
    ∑ b ∈ B, #{a ∈ A | (a, b) ∉ Γ} = #((A ×ˢ B) \ Γ) := by
  rw [sdiff_eq_filter, card_filter, sum_product_right]
  simp [card_filter]

omit [AddCommGroup G] in
/-- Markov's inequality: if `∑ x ∈ X, f x ≤ δ * N ^ 2`, then at most `√δ * N` elements `x` of `X`
have `f x > √δ * N`. -/
private lemma card_sdiff_filter_le_sqrt_mul {X : Finset G} {f : G → ℕ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hN : 0 < N) (hf : ∑ x ∈ X, (f x : ℝ) ≤ δ * N ^ 2) :
    #(X \ {x ∈ X | f x ≤ √δ * N}) ≤ √δ * N := by
  have hlow : #(X \ {x ∈ X | f x ≤ √δ * N}) * (√δ * N) ≤ δ * N ^ 2 := by
    rw [← nsmul_eq_mul]
    grw [← hf, ← sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ by positivity)]
    apply card_nsmul_le_sum
    intro x hx
    simp only [mem_sdiff, mem_filter, not_and, not_le] at hx
    grind
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < √δ * N)
  nlinarith [Real.mul_self_sqrt hδ.le]

omit [AddCommGroup G] in
/-- A set `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs misses at most `δ * N ^ 2` pairs of
`A ×ˢ B`. -/
private lemma card_product_sdiff_le {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {δ : ℝ}
    (hA : #A = N) (hB : #B = N) (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) :
    #((A ×ˢ B) \ Γ) ≤ δ * N ^ 2 := by
  rw [cast_card_sdiff hΓ, card_product, hA, hB]
  push_cast
  linarith

omit [AddCommGroup G] in
/-- Few elements of `A` have many missing partners: if `Γ ⊆ A ×ˢ B` has at least `(1 - δ) * N ^ 2`
pairs, then at most `√δ * N` elements of `A` have more than `√δ * N` missing partners. -/
private lemma card_sdiff_leftRich_le {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {δ : ℝ}
    (hA : #A = N) (hB : #B = N) (hδ : 0 < δ) (hN : 0 < N) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) : #(A \ leftRich A B Γ (√δ * N)) ≤ √δ * N := by
  apply card_sdiff_filter_le_sqrt_mul hδ hN
  rw [← Nat.cast_sum, sum_card_filter_notMem_left]
  exact card_product_sdiff_le hA hB hΓ hΓcard

omit [AddCommGroup G] in
/-- Few elements of `B` have many missing partners: if `Γ ⊆ A ×ˢ B` has at least `(1 - δ) * N ^ 2`
pairs, then at most `√δ * N` elements of `B` have more than `√δ * N` missing partners. -/
private lemma card_sdiff_rightRich_le {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {δ : ℝ}
    (hA : #A = N) (hB : #B = N) (hδ : 0 < δ) (hN : 0 < N) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) : #(B \ rightRich A B Γ (√δ * N)) ≤ √δ * N := by
  apply card_sdiff_filter_le_sqrt_mul hδ hN
  rw [← Nat.cast_sum, sum_card_filter_notMem_right]
  exact card_product_sdiff_le hA hB hΓ hΓcard

omit [AddCommGroup G] [DecidableEq G] in
/-- Every element of `X` satisfies both `p` and `q`, or fails one of them. -/
private lemma card_le_card_filter_and_add (X : Finset G) (p q : G → Prop) [DecidablePred p]
    [DecidablePred q] :
    (#X : ℝ) ≤ #{x ∈ X | p x ∧ q x} + #{x ∈ X | ¬p x} + #{x ∈ X | ¬q x} := by
  classical
  norm_cast
  grw [← card_union_le, ← card_union_le]
  apply card_le_card
  intro x hx
  simp only [mem_union, mem_filter, hx, true_and]
  tauto

/-- The pairs `(a, b) ∈ A ×ˢ B'` with `(a', b)`, `(a, b)` and `(a, b')` in `Γ`. Each of them gives
the representation `a' + b' = (a' + b) + (a + b') - (a + b)` by sums along `Γ`. -/
private def goodPairs (A B' : Finset G) (Γ : Finset (G × G)) (a' b' : G) : Finset (G × G) :=
  (A ×ˢ {b ∈ B' | (a', b) ∈ Γ}).filter fun (a, b) ↦ (a, b) ∈ Γ ∧ (a, b') ∈ Γ

/-- The good pairs inject into the representations of `a' + b'` as `s₁ + s₂ - s₃` with
`s₁, s₂, s₃ ∈ restrictedSumset Γ`. -/
private lemma card_goodPairs_le (A B' : Finset G) (Γ : Finset (G × G)) (a' b' : G) :
    #(goodPairs A B' Γ a' b') ≤ #((restrictedSumset Γ ×ˢ restrictedSumset Γ ×ˢ
      restrictedSumset Γ).filter fun (s₁, s₂, s₃) ↦ s₁ + s₂ - s₃ = a' + b') := by
  apply card_le_card_of_injOn fun (a, b) ↦ (a' + b, a + b', a + b)
  · rintro ⟨a, b⟩ hp
    simp only [goodPairs, mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨-, -, hb⟩, hab, hb'⟩ := hp
    simp only [mem_coe, mem_filter, mem_product, mem_restrictedSumset]
    exact ⟨⟨⟨a', b, hb, rfl⟩, ⟨a, b', hb', rfl⟩, ⟨a, b, hab, rfl⟩⟩, by abel⟩
  · rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp_all

omit [AddCommGroup G] in
/-- The good pairs, counted one second coordinate at a time. -/
private lemma card_goodPairs (A B' : Finset G) (Γ : Finset (G × G)) (a' b' : G) :
    #(goodPairs A B' Γ a' b') = ∑ b ∈ B' with (a', b) ∈ Γ, #{a ∈ A | (a, b) ∈ Γ ∧ (a, b') ∈ Γ} := by
  rw [goodPairs, card_filter, sum_product_right]
  simp only [card_filter]

omit [AddCommGroup G] in
/-- If `a'` and `b'` have at most `r` missing partners along `Γ` and at most `r` elements of `B`
have more than `r` missing partners, then there are at least `(N - 2 * r) ^ 2` good pairs. -/
private lemma sq_le_card_goodPairs {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {r : ℝ} {a' b' : G}
    (hA : #A = N) (hB : #B = N) (hr : 2 * r ≤ N) (ha' : a' ∈ leftRich A B Γ r)
    (hb' : b' ∈ rightRich A B Γ r) (hB' : #(B \ rightRich A B Γ r) ≤ r) :
    (N - 2 * r) ^ 2 ≤ #(goodPairs A (rightRich A B Γ r) Γ a' b') := by
  obtain ⟨-, ha'⟩ := mem_filter.1 ha'
  obtain ⟨-, hb'⟩ := mem_filter.1 hb'
  have hcommon (b : G) (hb : b ∈ {b ∈ rightRich A B Γ r | (a', b) ∈ Γ}) :
      N - 2 * r ≤ #{a ∈ A | (a, b) ∈ Γ ∧ (a, b') ∈ Γ} := by
    obtain ⟨hb, -⟩ := mem_filter.1 hb
    obtain ⟨-, hb⟩ := mem_filter.1 hb
    rw [← hA]
    linarith [card_le_card_filter_and_add A (fun a ↦ (a, b) ∈ Γ) (fun a ↦ (a, b') ∈ Γ)]
  have hpartners : N - 2 * r ≤ #{b ∈ rightRich A B Γ r | (a', b) ∈ Γ} := by
    have := card_le_card_filter_and_add B (fun b ↦ #{a ∈ A | (a, b) ∉ Γ} ≤ r)
      (fun b ↦ (a', b) ∈ Γ)
    rw [hB, ← filter_filter, filter_not, ← rightRich] at this
    linarith
  rw [card_goodPairs, Nat.cast_sum, sq]
  grw [← card_nsmul_le_sum _ _ _ hcommon, nsmul_eq_mul, ← hpartners]

/-- If every element of `T` has at least `m` representations as `s₁ + s₂ - s₃` with
`s₁, s₂, s₃ ∈ S`, then `#T * m ≤ #S ^ 3`. -/
private lemma card_mul_le_card_pow_three {T S : Finset G} {m : ℝ}
    (h : ∀ z ∈ T, m ≤ #((S ×ˢ S ×ˢ S).filter fun (s₁, s₂, s₃) ↦ s₁ + s₂ - s₃ = z)) :
    #T * m ≤ #S ^ 3 := by
  rw [← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ _ _ h, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    card_filter_le, card_product, card_product]
  push_cast
  rw [pow_three]

/-- **Lemma 2.7** of Shao, a weak almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `0 < δ < 1 / 4`, and let `Γ ⊆ A ×ˢ B` have at
least `(1 - δ) * N ^ 2` pairs, with `#(restrictedSumset Γ) ≤ K * N`. Then there are `A' ⊆ A` and
`B' ⊆ B` with at least `(1 - √δ) * N` elements each and
`#(A' + B') ≤ K ^ 3 * N / (1 - 2 * √δ) ^ 2`. -/
lemma exists_subset_card_add_le_pow_three_mul_div {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ}
    {K δ : ℝ} (hA : #A = N) (hB : #B = N) (hδ : 0 < δ) (hδ₄ : δ < 1 / 4) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - √δ) * N ≤ #A' ∧ (1 - √δ) * N ≤ #B' ∧
      #(A' + B') ≤ K ^ 3 * N / (1 - 2 * √δ) ^ 2 := by
  obtain rfl | hN := N.eq_zero_or_pos
  · refine ⟨∅, empty_subset _, ∅, empty_subset _, ?_⟩
    simp
  have hA' := card_sdiff_leftRich_le hA hB hδ hN hΓ hΓcard
  have hB' := card_sdiff_rightRich_le hA hB hδ hN hΓ hΓcard
  have hsqrt : √δ < 1 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  refine ⟨leftRich A B Γ (√δ * N), filter_subset _ _, rightRich A B Γ (√δ * N), filter_subset _ _,
    ?_, ?_, ?_⟩
  · rw [← hA]
    exact sub_mul_le_card_of_card_sdiff_le (filter_subset _ _) (by rwa [hA])
  · rw [← hB]
    exact sub_mul_le_card_of_card_sdiff_le (filter_subset _ _) (by rwa [hB])
  have hcount : #(leftRich A B Γ (√δ * N) + rightRich A B Γ (√δ * N)) * (N - 2 * (√δ * N)) ^ 2 ≤
      #(restrictedSumset Γ) ^ 3 := by
    apply card_mul_le_card_pow_three
    intro z hz
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_add.1 hz
    grw [sq_le_card_goodPairs hA hB (by nlinarith) ha' hb' hB', card_goodPairs_le]
  rw [le_div_iff₀ (pow_pos (by linarith) 2)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < N ^ 2)
  linear_combination hcount + pow_le_pow_left₀ (by positivity) hS 3

/-! ### Proposition 3.1 -/

/-- The solutions of `a + b = c` with `a ∈ A`, `b ∈ B` and `c ∈ C` correspond to the pairs of
`A ×ˢ B` whose sum lies in `C`. -/
private lemma card_filter_add_eq_eq_card_filter_add_mem (A B C : Finset G) :
    #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} = #{p ∈ A ×ˢ B | p.1 + p.2 ∈ C} := by
  apply card_nbij' (fun (a, b, _) ↦ (a, b)) (fun (a, b) ↦ (a, b, a + b))
  · rintro ⟨a, b, c⟩ hx
    simp_all
  · rintro ⟨a, b⟩ hp
    simp_all
  · rintro ⟨a, b, c⟩ hx
    simp_all
  · rintro ⟨a, b⟩ -
    rfl

/-- If `a + b = c` has at most `δ * N ^ 2` solutions with `a ∈ A`, `b ∈ B` and `c ∈ C`, then at
least `(1 - δ) * N ^ 2` pairs of `A ×ˢ B` have their sum outside `C`. -/
private lemma le_card_filter_add_notMem {A B C : Finset G} {N : ℕ} {δ : ℝ} (hA : #A = N)
    (hB : #B = N) (hC : #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2) :
    (1 - δ) * N ^ 2 ≤ #{p ∈ A ×ˢ B | p.1 + p.2 ∉ C} := by
  rw [filter_not, cast_card_sdiff (filter_subset _ _), card_product, hA, hB,
    ← card_filter_add_eq_eq_card_filter_add_mem]
  push_cast
  linarith

/-- If `Γ ⊆ A ×ˢ B` has at least `(1 - δ) * N ^ 2` pairs, then `a + b = c` has at most `δ * N ^ 2`
solutions with `a ∈ A`, `b ∈ B` and `c ∈ (A + B) \ restrictedSumset Γ`. -/
private lemma card_filter_add_eq_sdiff_restrictedSumset_le {A B : Finset G} {Γ : Finset (G × G)}
    {N : ℕ} {δ : ℝ} (hA : #A = N) (hB : #B = N) (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) :
    #{x ∈ A ×ˢ B ×ˢ ((A + B) \ restrictedSumset Γ) | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2 := by
  rw [card_filter_add_eq_eq_card_filter_add_mem]
  convert card_filter_add_notMem_restrictedSumset_le hΓ (by simpa [hA, hB, sq] using hΓcard)
    using 3
  · apply filter_congr
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    simp [add_mem_add ha hb]
  · rw [hA, hB, sq]

/-- The almost-all Balog–Szemerédi–Gowers property gives the removal property: delete from `C` the
exceptional set `S` obtained for the pairs of `A ×ˢ B` whose sum misses `C`. -/
private lemma removal_of_almostAllBSG {A B : Finset G} {N : ℕ} {ε δ : ℝ} (hA : #A = N) (hB : #B = N)
    (h : ∀ Γ ⊆ A ×ˢ B, (1 - δ) * N ^ 2 ≤ #Γ → ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ S ⊆ A + B,
      (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧ #S ≤ ε * N ∧ A' + B' ⊆ restrictedSumset Γ ∪ S)
    (C : Finset G) (hC : #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * N ∧ #(B \ B') ≤ ε * N ∧
      #(C \ C') ≤ ε * N ∧ ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c := by
  obtain ⟨A', hA', B', hB', S, -, hA'c, hB'c, hS, hsub⟩ :=
    h {p ∈ A ×ˢ B | p.1 + p.2 ∉ C} (filter_subset _ _) (le_card_filter_add_notMem hA hB hC)
  refine ⟨A', hA', B', hB', C \ S, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · rw [cast_card_sdiff hA', hA]
    linarith
  · rw [cast_card_sdiff hB', hB]
    linarith
  · grw [← hS, card_le_card (by grind : C \ (C \ S) ⊆ S)]
  · rintro a ha b hb c hc rfl
    have := hsub (add_mem_add ha hb)
    grind [mem_restrictedSumset]

/-- The removal property gives the almost-all Balog–Szemerédi–Gowers property: apply it to the set
`C` of sums of `A + B` outside the restricted sumset, and let `S` be the deleted part of `C`. -/
private lemma almostAllBSG_of_removal {A B : Finset G} {N : ℕ} {ε δ : ℝ} (hA : #A = N) (hB : #B = N)
    (h : ∀ C : Finset G, #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2 →
      ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * N ∧ #(B \ B') ≤ ε * N ∧
        #(C \ C') ≤ ε * N ∧ ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c)
    (Γ : Finset (G × G)) (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ S ⊆ A + B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧ #S ≤ ε * N ∧
      A' + B' ⊆ restrictedSumset Γ ∪ S := by
  obtain ⟨A', hA', B', hB', C', -, hAd, hBd, hCd, hfree⟩ := h ((A + B) \ restrictedSumset Γ)
    (card_filter_add_eq_sdiff_restrictedSumset_le hA hB hΓ hΓcard)
  refine ⟨A', hA', B', hB', ((A + B) \ restrictedSumset Γ) \ C', sdiff_subset.trans sdiff_subset,
    ?_, ?_, hCd, ?_⟩
  · rw [← hA]
    exact sub_mul_le_card_of_card_sdiff_le hA' (by rwa [hA])
  · rw [← hB]
    exact sub_mul_le_card_of_card_sdiff_le hB' (by rwa [hB])
  · intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have := hfree a ha b hb (a + b)
    simp only [mem_union, mem_sdiff, add_mem_add (hA' ha) (hB' hb)]
    tauto

/-- **Proposition 3.1** of Shao: the almost-all Balog–Szemerédi–Gowers property of a pair of sets is
equivalent to the arithmetic removal property relative to it. Let `A` and `B` be subsets of an
abelian group with `#A = #B = N`, and let `ε` and `δ` be real numbers. The following are equivalent.
1. For every `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs there are `A' ⊆ A`, `B' ⊆ B` and
  `S ⊆ A + B` with `#A', #B' ≥ (1 - ε) * N` and `#S ≤ ε * N` such that
  `A' + B' ⊆ restrictedSumset Γ ∪ S`.
2. For every set `C`, if `a + b = c` has at most `δ * N ^ 2` solutions with `a ∈ A`, `b ∈ B` and
  `c ∈ C`, then one can remove at most `ε * N` elements from each of `A`, `B` and `C` so that no
  solution remains. -/
lemma almostAllBSG_iff_removal {A B : Finset G} {N : ℕ} {ε δ : ℝ} (hA : #A = N) (hB : #B = N) :
    (∀ Γ ⊆ A ×ˢ B, (1 - δ) * N ^ 2 ≤ #Γ → ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ S ⊆ A + B,
      (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧ #S ≤ ε * N ∧
        A' + B' ⊆ restrictedSumset Γ ∪ S) ↔
    (∀ C : Finset G, #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2 →
      ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * N ∧ #(B \ B') ≤ ε * N ∧
        #(C \ C') ≤ ε * N ∧ ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c) :=
  ⟨removal_of_almostAllBSG hA hB, almostAllBSG_of_removal hA hB⟩

end AlmostAllBSG
