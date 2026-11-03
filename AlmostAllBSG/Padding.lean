/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
import Mathlib.Algebra.Group.Pointwise.Finset.Interval
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Rify

/-!
# Padding a set of integers with an interval

This file proves the step of Proposition 5.6 of Shao that brings the doubling constant close to
`2`. Let `B₀ ⊆ [-N, N]` be a symmetric set of integers containing `-N`, with few three-term
progressions, whose sumset `B₀ + B₀` loses at most `#B₀ / 80` elements when an `ε₀` proportion of
`B₀` is removed, and with many elements close to `-N`. Then `A = B₀ ∪ [N + 1, L * N]`, for
`L = ⌈10 / ν⌉`, has `#(A + A) ≤ (2 + ν) * #A`, and the pairs of `A ×ˢ A` whose sum is twice an
element of `B₀` are few, but every `A' ⊆ A` and `B' ⊆ A` missing at most `ε * #A` elements each
have a sumset larger than the restricted sumset of the remaining pairs by more than `ε * #A`.

The restricted sumset misses `2 * a` for every `a ∈ B₀` with `a ≤ 0`, that is at least `#B₀ / 2`
elements of `B₀ + B₀`. On the other hand, the nonpositive part of `A' + B'` contains almost all of
`B₀ + B₀` by the robustness of `B₀ + B₀`, and its positive part contains almost all of
`[1, 2 * L * N]`: an element `b` of `A' ∩ B' ∩ B₀` close to `-N` gives the sums in
`[b + N + 1, b + L * N]`, and the Cauchy–Davenport theorem gives the sums in
`[2 * N + 2, 2 * L * N]`.

## Main definitions

* `AlmostAllBSG.paddedSet`: the set `B₀ ∪ [N + 1, L * N]`.
* `AlmostAllBSG.paddedPairs`: the pairs of `paddedSet B₀ N L ×ˢ paddedSet B₀ N L` other than the
  pairs of `B₀ ×ˢ B₀` whose sum is twice an element of `B₀`.

## Main statements

* `AlmostAllBSG.exists_restrictedSumset_add_lt_card_add`: the padded set and its set of pairs.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG

/-- The set `B₀ ∪ [N + 1, L * N]` of integers. -/
def paddedSet (B₀ : Finset ℤ) (N L : ℕ) : Finset ℤ :=
  B₀ ∪ Icc ((N : ℤ) + 1) (L * N)

/-- The pairs of `paddedSet B₀ N L ×ˢ paddedSet B₀ N L` other than the pairs of `B₀ ×ˢ B₀` whose
sum is twice an element of `B₀`. -/
def paddedPairs (B₀ : Finset ℤ) (N L : ℕ) : Finset (ℤ × ℤ) :=
  (paddedSet B₀ N L ×ˢ paddedSet B₀ N L) \ {p ∈ B₀ ×ˢ B₀ | p.1 + p.2 ∈ B₀.image (2 * ·)}

variable {B₀ : Finset ℤ} {N L : ℕ}

/-! ### The size of the padded set and of its set of pairs -/

/-- If `B₀ ⊆ [-N, N]` and `L ≥ 1`, then `paddedSet B₀ N L` has `#B₀ + (L - 1) * N` elements. -/
lemma card_paddedSet_add (hbound : ∀ x ∈ B₀, |x| ≤ N) (hL : 1 ≤ L) :
    #(paddedSet B₀ N L) + N = #B₀ + L * N := by
  rw [paddedSet, card_union_of_disjoint, Int.card_Icc]
  · grind [(by nlinarith : (N : ℤ) ≤ L * N)]
  · rw [disjoint_left]
    intro x hx
    simp only [mem_Icc, not_and, not_le]
    grind [abs_le]

/-- If `B₀ ⊆ [-N, N]` and `L ≥ 1`, then `paddedSet B₀ N L ⊆ [-N, L * N]`. -/
lemma paddedSet_subset_Icc (hbound : ∀ x ∈ B₀, |x| ≤ N) (hL : 1 ≤ L) :
    paddedSet B₀ N L ⊆ Icc (-N : ℤ) (L * N) := by
  intro x hx
  simp only [paddedSet, mem_union, mem_Icc] at hx ⊢
  grind [abs_le, (by nlinarith : (N : ℤ) ≤ L * N)]

/-- If at most `δ * #B₀ ^ 2` pairs of `B₀ ×ˢ B₀` have their sum in `{2 * b | b ∈ B₀}`, then
`paddedPairs B₀ N L` contains at least `(1 - δ) * #(paddedSet B₀ N L) ^ 2` pairs. -/
lemma card_paddedPairs {δ : ℝ} (hB₀ : B₀.Nonempty)
    (hprog : #{p ∈ B₀ ×ˢ B₀ | p.1 + p.2 ∈ B₀.image (2 * ·)} ≤ δ * #B₀ ^ 2) :
    (1 - δ) * #(paddedSet B₀ N L) ^ 2 ≤ #(paddedPairs B₀ N L) := by
  have hT : {p ∈ B₀ ×ˢ B₀ | p.1 + p.2 ∈ B₀.image (2 * ·)} ⊆
      paddedSet B₀ N L ×ˢ paddedSet B₀ N L :=
    (filter_subset _ _).trans (product_subset_product subset_union_left subset_union_left)
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hprog) (by positivity)
  have hB : #B₀ ≤ #(paddedSet B₀ N L) := card_le_card subset_union_left
  grw [hB] at hprog
  rw [paddedPairs, card_sdiff_of_subset hT, Nat.cast_sub (card_le_card hT), card_product]
  push_cast
  nlinarith

/-! ### The restricted sumset misses the doubles of the nonpositive elements of `B₀` -/

/-- If `B₀ ⊆ [-N, N]` and `L ≥ 1`, then the restricted sumset of `paddedPairs B₀ N L` has at most
`2 * L * N + 2 * N + 1` elements. -/
lemma card_restrictedSumset_paddedPairs_le_add (hbound : ∀ x ∈ B₀, |x| ≤ N) (hL : 1 ≤ L) :
    #(restrictedSumset (paddedPairs B₀ N L)) ≤ 2 * L * N + 2 * N + 1 := by
  rw [paddedPairs]
  grw [restrictedSumset_subset_add sdiff_subset, paddedSet_subset_Icc hbound hL,
    Icc_add_Icc_subset, Int.card_Icc]
  grind

/-- If `B₀ ⊆ [-N, N]` and `L ≥ 1`, then the nonpositive elements of the restricted sumset of
`paddedPairs B₀ N L` lie in `B₀ + B₀` and are not twice a nonpositive element of `B₀`, and its
positive elements lie in `[1, 2 * L * N]`. -/
lemma restrictedSumset_paddedPairs_subset (hbound : ∀ x ∈ B₀, |x| ≤ N) (hL : 1 ≤ L) :
    restrictedSumset (paddedPairs B₀ N L) ⊆
      ({x ∈ B₀ + B₀ | x ≤ 0} \ {x ∈ B₀ | x ≤ 0}.image (2 * ·)) ∪ Icc 1 (2 * L * N) := by
  intro s hs
  obtain ⟨x, y, hxy, rfl⟩ := mem_restrictedSumset.1 hs
  simp only [paddedPairs, paddedSet, mem_sdiff, mem_product, mem_union, mem_Icc, mem_filter,
    mem_image, Finset.mem_add] at hxy ⊢
  grind [abs_le, (by nlinarith : (N : ℤ) ≤ L * N)]

/-- A symmetric set `B₀` has at least `#B₀ / 2` nonpositive elements. -/
lemma card_le_two_mul_card_filter_nonpos (hsymm : ∀ x ∈ B₀, -x ∈ B₀) :
    #B₀ ≤ 2 * #{x ∈ B₀ | x ≤ 0} := by
  have : #{x ∈ B₀ | ¬ x ≤ 0} ≤ #{x ∈ B₀ | x ≤ 0} := by
    apply card_le_card_of_injOn (- ·) _ neg_injective.injOn
    intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    grind
  grind [card_filter_add_card_filter_not (s := B₀) (· ≤ 0)]

/-- If `B₀ ⊆ [-N, N]` and `L ≥ 1`, then the restricted sumset of `paddedPairs B₀ N L` misses one
nonpositive element of `B₀ + B₀` for each nonpositive element of `B₀`. -/
lemma card_restrictedSumset_paddedPairs_add_card_filter_le (hbound : ∀ x ∈ B₀, |x| ≤ N)
    (hL : 1 ≤ L) :
    #(restrictedSumset (paddedPairs B₀ N L)) + #{x ∈ B₀ | x ≤ 0} ≤
      #{x ∈ B₀ + B₀ | x ≤ 0} + 2 * L * N := by
  have hD : {x ∈ B₀ | x ≤ 0}.image (2 * ·) ⊆ {x ∈ B₀ + B₀ | x ≤ 0} := by
    intro x hx
    simp only [mem_image, mem_filter, Finset.mem_add] at hx ⊢
    grind
  have := card_sdiff_add_card_eq_card hD
  rw [card_image_of_injective _ (mul_right_injective₀ two_ne_zero)] at this
  grw [restrictedSumset_paddedPairs_subset hbound hL, card_union_le, Int.card_Icc]
  grind

/-! ### The positive part of a sumset of a large subset of the padded set -/

/-- The **Cauchy–Davenport theorem** in `ℤ`, also for the empty set: `2 * #s ≤ #(s + s) + 1`. -/
lemma two_mul_card_le_card_add_add_one (s : Finset ℤ) : 2 * #s ≤ #(s + s) + 1 := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · grind [cauchy_davenport_add_of_linearOrder_isCancelAdd hs hs]

/-- If `I' ⊆ [N + 1, L * N]`, then `I' + I'` misses at most `2 * #([N + 1, L * N] \ I')` elements
of `[2 * N + 2, 2 * L * N]`. -/
lemma card_Icc_sdiff_add_le {I' : Finset ℤ} (hI' : I' ⊆ Icc ((N : ℤ) + 1) (L * N)) :
    #(Icc (2 * N + 2 : ℤ) (2 * L * N) \ (I' + I')) ≤ 2 * #(Icc ((N : ℤ) + 1) (L * N) \ I') := by
  have h : I' + I' ⊆ Icc (2 * N + 2 : ℤ) (2 * L * N) := by
    grw [hI', Icc_add_Icc_subset]
    apply Icc_subset_Icc <;> linarith
  have := card_sdiff_add_card_eq_card h
  have := card_sdiff_add_card_eq_card hI'
  rw [Int.card_Icc] at *
  grind [two_mul_card_le_card_add_add_one I']

/-- If `-N ≤ b`, `L ≥ 4` and `N > 0`, then every element of `[1, 2 * L * N]` lies in
`[1, b + N]`, in `insert b I' + I'`, in `b + ([N + 1, L * N] \ I')` or in
`[2 * N + 2, 2 * L * N] \ (I' + I')`. -/
lemma Icc_subset_union (I' : Finset ℤ) {b : ℤ} (hN : 0 < N) (hL : 4 ≤ L) (hb : -N ≤ b) :
    Icc (1 : ℤ) (2 * L * N) ⊆ Icc 1 (b + N) ∪ (insert b I' + I') ∪
      (Icc ((N : ℤ) + 1) (L * N) \ I').image (b + ·) ∪
        (Icc (2 * N + 2 : ℤ) (2 * L * N) \ (I' + I')) := by
  intro s hs
  have : (4 * N : ℤ) ≤ L * N := by gcongr; exact_mod_cast hL
  have hmem : s - b ∈ Icc ((N : ℤ) + 1) (L * N) ∨ s ≤ b + N ∨ b + L * N < s := by grind
  by_cases h : s - b ∈ I'
  · grind [add_mem_add (mem_insert_self b I') h]
  · have := add_subset_add_right (t := I') (subset_insert b I')
    simp only [mem_union, mem_Icc, mem_image, mem_sdiff] at hs hmem ⊢
    grind

/-- If `I' ⊆ [N + 1, L * N]`, `-N ≤ b`, `L ≥ 4` and `N > 0`, then `insert b I' + I'` misses at
most `(b + N) + 3 * #([N + 1, L * N] \ I')` elements of `[1, 2 * L * N]`. -/
lemma two_mul_le_card_insert_add_add {I' : Finset ℤ} {b : ℤ}
    (hI' : I' ⊆ Icc ((N : ℤ) + 1) (L * N)) (hN : 0 < N) (hL : 4 ≤ L) (hb : -N ≤ b) :
    2 * L * N ≤ (#(insert b I' + I') + (b + N) + 3 * #(Icc ((N : ℤ) + 1) (L * N) \ I') : ℤ) := by
  have h := card_le_card (Icc_subset_union I' hN hL hb)
  grw [card_union_le, card_union_le, card_union_le, card_image_le, card_Icc_sdiff_add_le hI',
    Int.card_Icc, Int.card_Icc] at h
  grind

/-! ### The sumset of a large subset of the padded set -/

/-- If `B₀ ⊆ [-N, N]` and `b ∈ C ∩ B₀`, then the nonpositive elements of `C ∩ B₀ + C ∩ B₀` and the
elements of `insert b I' + I'`, for `I' = C ∩ [N + 1, L * N]`, are distinct elements of
`C + C`. -/
lemma card_filter_nonpos_add_card_insert_add_le {C : Finset ℤ} {b : ℤ}
    (hbound : ∀ x ∈ B₀, |x| ≤ N) (hbC : b ∈ C) (hbB : b ∈ B₀) :
    #{x ∈ C ∩ B₀ + C ∩ B₀ | x ≤ 0} + #(insert b (C ∩ Icc ((N : ℤ) + 1) (L * N)) +
      C ∩ Icc ((N : ℤ) + 1) (L * N)) ≤ #(C + C) := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    apply union_subset
    · grw [filter_subset, inter_subset_left]
    · grw [inter_subset_left, insert_eq_of_mem hbC]
  · rw [disjoint_left]
    intro x hx
    simp only [mem_filter, Finset.mem_add, mem_insert, mem_inter, mem_Icc] at hx ⊢
    grind [abs_le]

/-- The elements of `s` satisfying `p` are those of `t` satisfying `p` and some elements of
`s \ t`. -/
lemma card_filter_le_card_filter_add_card_sdiff (s t : Finset ℤ) (p : ℤ → Prop)
    [DecidablePred p] : #{x ∈ s | p x} ≤ #{x ∈ t | p x} + #(s \ t) := by
  grw [← card_union_le]
  apply card_le_card
  intro x
  simp only [mem_filter, mem_union, mem_sdiff]
  tauto

/-- The elements of `[N + 1, L * N]` outside `C` are elements of `paddedSet B₀ N L` outside
`C`. -/
lemma card_Icc_sdiff_inter_le (C : Finset ℤ) :
    #(Icc ((N : ℤ) + 1) (L * N) \ (C ∩ Icc ((N : ℤ) + 1) (L * N))) ≤
      #(paddedSet B₀ N L \ C) := by
  apply card_le_card
  intro x
  simp only [paddedSet, mem_sdiff, mem_inter, mem_union]
  tauto

/-- If `B₀ ⊆ [-N, N]`, `L ≥ 4`, `N > 0` and `b ∈ C ∩ B₀`, then the restricted sumset of
`paddedPairs B₀ N L` has at most `#(C + C) + #((B₀ + B₀) \ (C ∩ B₀ + C ∩ B₀)) + (b + N) +
3 * #(paddedSet B₀ N L \ C) - #{x ∈ B₀ | x ≤ 0}` elements. -/
lemma card_restrictedSumset_paddedPairs_add_card_filter_le_card_add {C : Finset ℤ} {b : ℤ}
    (hbound : ∀ x ∈ B₀, |x| ≤ N) (hN : 0 < N) (hL : 4 ≤ L) (hbC : b ∈ C) (hbB : b ∈ B₀) :
    #(restrictedSumset (paddedPairs B₀ N L)) + #{x ∈ B₀ | x ≤ 0} ≤
      (#(C + C) + #((B₀ + B₀) \ (C ∩ B₀ + C ∩ B₀)) + (b + N) +
        3 * #(paddedSet B₀ N L \ C) : ℤ) := by
  have := card_restrictedSumset_paddedPairs_add_card_filter_le hbound (L := L) (by grind)
  have := card_filter_le_card_filter_add_card_sdiff (B₀ + B₀) (C ∩ B₀ + C ∩ B₀) (· ≤ 0)
  have := two_mul_le_card_insert_add_add (inter_subset_right (s₁ := C)) hN hL (b := b)
    (by grind [abs_le])
  have := card_filter_nonpos_add_card_insert_add_le hbound hbC hbB (L := L)
  grind [card_Icc_sdiff_inter_le (B₀ := B₀) (N := N) (L := L) C]

/-- If `B₀ ⊆ [-N, N]` is symmetric, `L ≥ 4`, `N > 0`, `b ∈ C ∩ B₀` with `10 * (b + N) ≤ #B₀`, and
`C ∩ B₀ + C ∩ B₀` misses at most `#B₀ / 80` elements of `B₀ + B₀`, then `C + C` exceeds the
restricted sumset of `paddedPairs B₀ N L` by `31 / 80 * #B₀ - 3 * #(paddedSet B₀ N L \ C)`. -/
lemma card_restrictedSumset_paddedPairs_add_le_card_add {C : Finset ℤ} {b : ℤ}
    (hsymm : ∀ x ∈ B₀, -x ∈ B₀) (hbound : ∀ x ∈ B₀, |x| ≤ N) (hN : 0 < N) (hL : 4 ≤ L)
    (hbC : b ∈ C) (hbB : b ∈ B₀) (hbN : 10 * (b + N) ≤ (#B₀ : ℤ))
    (hrob : 80 * #((B₀ + B₀) \ (C ∩ B₀ + C ∩ B₀)) ≤ #B₀) :
    (#(restrictedSumset (paddedPairs B₀ N L)) : ℝ) + 31 / 80 * #B₀ ≤
      #(C + C) + 3 * #(paddedSet B₀ N L \ C) := by
  have hcore := Int.cast_le (R := ℝ) |>.2
    (card_restrictedSumset_paddedPairs_add_card_filter_le_card_add hbound hN hL hbC hbB)
  have hB := Nat.cast_le (α := ℝ) |>.2 (card_le_two_mul_card_filter_nonpos hsymm)
  push_cast at hcore hB
  rify at hbN hrob
  linarith

/-- The elements of `B₀` outside `C` are elements of `paddedSet B₀ N L` outside `C`. -/
lemma card_sdiff_inter_le_card_paddedSet_sdiff (C : Finset ℤ) :
    (#(B₀ \ (C ∩ B₀)) : ℝ) ≤ #(paddedSet B₀ N L \ C) := by
  rw [sdiff_inter_self_right]
  exact_mod_cast card_le_card (sdiff_subset_sdiff subset_union_left le_rfl)

/-- If more than `μ * #B₀` elements `b ∈ B₀` satisfy `10 * (b + N) ≤ #B₀` and at most `μ * #B₀`
elements of `paddedSet B₀ N L` lie outside `C`, then one of them lies in `C`. -/
lemma exists_mem_filter_of_card_sdiff_le {μ η : ℝ} {C : Finset ℤ}
    (hC : #(paddedSet B₀ N L \ C) ≤ η) (hη : η ≤ μ * #B₀)
    (hend : μ * #B₀ < #{b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)}) :
    ∃ b ∈ C, b ∈ B₀ ∧ 10 * (b + N) ≤ (#B₀ : ℤ) := by
  have := card_sdiff_inter_le_card_paddedSet_sdiff (N := N) (L := L) (B₀ := B₀) C
  obtain ⟨b, hb, hbC⟩ := exists_mem_notMem_of_card_lt_card (s := B₀ \ (C ∩ B₀))
    (t := {b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)})
    ((Nat.cast_lt (α := ℝ)).1 (by linarith))
  grind

/-- Under the hypotheses of `exists_restrictedSumset_add_lt_card_add`, if at most
`η ≤ min ε₀ μ * #B₀` elements of `paddedSet B₀ N L` lie outside `C`, then `C + C` exceeds the
restricted sumset of `paddedPairs B₀ N L` by `31 / 80 * #B₀ - 3 * η`. -/
lemma card_restrictedSumset_paddedPairs_add_le_card_add_of_card_sdiff_le {ε₀ μ η : ℝ}
    {C : Finset ℤ} (hsymm : ∀ x ∈ B₀, -x ∈ B₀) (hbound : ∀ x ∈ B₀, |x| ≤ N) (hN : 0 < N)
    (hL : 4 ≤ L)
    (hrobust : ∀ B' ⊆ B₀, #(B₀ \ B') ≤ ε₀ * #B₀ → 80 * #((B₀ + B₀) \ (B' + B')) ≤ #B₀)
    (hend : μ * #B₀ < #{b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)})
    (hC : #(paddedSet B₀ N L \ C) ≤ η) (hηε₀ : η ≤ ε₀ * #B₀) (hημ : η ≤ μ * #B₀) :
    (#(restrictedSumset (paddedPairs B₀ N L)) : ℝ) + 31 / 80 * #B₀ ≤ #(C + C) + 3 * η := by
  obtain ⟨b, hbC, hbB, hbN⟩ := exists_mem_filter_of_card_sdiff_le hC hημ hend
  have := card_restrictedSumset_paddedPairs_add_le_card_add hsymm hbound hN hL hbC hbB hbN
    (hrobust _ inter_subset_right
      ((card_sdiff_inter_le_card_paddedSet_sdiff C).trans (hC.trans hηε₀)))
  linarith

/-- If `A' ⊆ A` and `B' ⊆ A` have at least `(1 - ε) * #A` elements each, then at most
`2 * ε * #A` elements of `A` lie outside `A' ∩ B'`. -/
lemma card_sdiff_inter_le {α : Type*} [DecidableEq α] {A A' B' : Finset α} {ε : ℝ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ A) (hA'card : (1 - ε) * #A ≤ #A')
    (hB'card : (1 - ε) * #A ≤ #B') :
    #(A \ (A' ∩ B')) ≤ 2 * ε * #A := by
  rw [sdiff_inter_distrib_right]
  grw [card_union_le]
  rw [card_sdiff_of_subset hA', card_sdiff_of_subset hB']
  push_cast [card_le_card hA', card_le_card hB']
  linarith

/-- Under the hypotheses of `exists_restrictedSumset_add_lt_card_add`, with
`20 * ε * #(paddedSet B₀ N L) ≤ min ε₀ μ * #B₀` and `L ≥ 4`, every `A'` and `B'` in
`paddedSet B₀ N L` with at least `(1 - ε) * #(paddedSet B₀ N L)` elements each satisfy
`#(restrictedSumset (paddedPairs B₀ N L)) + ε * #(paddedSet B₀ N L) < #(A' + B')`. -/
lemma card_restrictedSumset_paddedPairs_add_lt_card_add {ε₀ μ ε : ℝ} {A' B' : Finset ℤ}
    (hsymm : ∀ x ∈ B₀, -x ∈ B₀) (hbound : ∀ x ∈ B₀, |x| ≤ N) (hN : 0 < N) (hL : 4 ≤ L)
    (hrobust : ∀ B' ⊆ B₀, #(B₀ \ B') ≤ ε₀ * #B₀ → 80 * #((B₀ + B₀) \ (B' + B')) ≤ #B₀)
    (hend : μ * #B₀ < #{b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)}) (hε : 0 < ε)
    (hεA : 20 * ε * #(paddedSet B₀ N L) ≤ min ε₀ μ * #B₀)
    (hA' : A' ⊆ paddedSet B₀ N L) (hB' : B' ⊆ paddedSet B₀ N L)
    (hA'card : (1 - ε) * #(paddedSet B₀ N L) ≤ #A')
    (hB'card : (1 - ε) * #(paddedSet B₀ N L) ≤ #B') :
    #(restrictedSumset (paddedPairs B₀ N L)) + ε * #(paddedSet B₀ N L) < #(A' + B') := by
  have hμ := mul_le_mul_of_nonneg_right (min_le_right ε₀ μ) (Nat.cast_nonneg (α := ℝ) #B₀)
  have hεA₀ : 0 ≤ ε * #(paddedSet B₀ N L) := by positivity
  have := card_restrictedSumset_paddedPairs_add_le_card_add_of_card_sdiff_le hsymm hbound hN hL
    hrobust hend (card_sdiff_inter_le hA' hB' hA'card hB'card)
    (by linarith [mul_le_mul_of_nonneg_right (min_le_left ε₀ μ) (Nat.cast_nonneg (α := ℝ) #B₀)])
    (by linarith)
  have : (#(A' ∩ B' + A' ∩ B') : ℝ) ≤ #(A' + B') := by
    exact_mod_cast card_le_card (add_subset_add inter_subset_left inter_subset_right)
  have : (#{b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)} : ℝ) ≤ #B₀ := by
    exact_mod_cast card_filter_le _ _
  linarith

/-! ### The choice `L = ⌈10 / ν⌉₊` -/

/-- If `0 < ν ≤ 1`, then `⌈10 / ν⌉₊ ≥ 10`. -/
lemma ten_le_ceil_ten_div {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : 10 ≤ ⌈10 / ν⌉₊ := by
  exact_mod_cast (le_div_self (by norm_num : (0 : ℝ) ≤ 10) hν hν₁).trans (Nat.le_ceil _)

/-- If `B₀ ⊆ [-N, N]` is nonempty and `0 < ν ≤ 1`, then the restricted sumset of
`paddedPairs B₀ N ⌈10 / ν⌉₊` has at most `(2 + ν) * #(paddedSet B₀ N ⌈10 / ν⌉₊)` elements. -/
lemma card_restrictedSumset_paddedPairs_le {ν : ℝ} (hbound : ∀ x ∈ B₀, |x| ≤ N)
    (hB₀ : B₀.Nonempty) (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    #(restrictedSumset (paddedPairs B₀ N ⌈10 / ν⌉₊)) ≤ (2 + ν) * #(paddedSet B₀ N ⌈10 / ν⌉₊) := by
  have hL : 10 ≤ ν * ⌈10 / ν⌉₊ := (div_le_iff₀' hν).1 (Nat.le_ceil _)
  have hL₁ : 1 ≤ ⌈10 / ν⌉₊ := by grind [ten_le_ceil_ten_div hν hν₁]
  have hA := card_paddedSet_add hbound hL₁
  have hR := card_restrictedSumset_paddedPairs_le_add hbound hL₁
  have hB : (1 : ℝ) ≤ #B₀ := by exact_mod_cast hB₀.card_pos
  rify at hA hR
  nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right hν₁ (Nat.cast_nonneg (α := ℝ) N)]

/-- If `B₀ ⊆ [-N, N]`, `N ≤ Λ * #B₀` and `0 < ν ≤ 1`, then
`ν * #(paddedSet B₀ N ⌈10 / ν⌉₊) ≤ 11 * (Λ + 1) * #B₀`. -/
lemma mul_card_paddedSet_le {Λ ν : ℝ} (hbound : ∀ x ∈ B₀, |x| ≤ N) (hΛ : N ≤ Λ * #B₀)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    ν * #(paddedSet B₀ N ⌈10 / ν⌉₊) ≤ 11 * (Λ + 1) * #B₀ := by
  have hL : ν * ⌈10 / ν⌉₊ ≤ 11 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 / ν)
    calc ν * ⌈10 / ν⌉₊ ≤ ν * (10 / ν + 1) := by gcongr
      _ = 10 + ν := by field_simp
      _ ≤ 11 := by linarith
  have hA := card_paddedSet_add hbound (L := ⌈10 / ν⌉₊) (by grind [ten_le_ceil_ten_div hν hν₁])
  rify at hA
  nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right hν₁ (Nat.cast_nonneg (α := ℝ) #B₀),
    mul_nonneg hν.le (Nat.cast_nonneg (α := ℝ) N)]

/-- If `B₀ ⊆ [-N, N]`, `0 < N ≤ Λ * #B₀`, `0 < ν ≤ 1`, `ε > 0` and
`240 * (Λ + 1) * ε ≤ ν * min ε₀ μ`, then
`20 * ε * #(paddedSet B₀ N ⌈10 / ν⌉₊) ≤ min ε₀ μ * #B₀`. -/
lemma twenty_mul_mul_card_paddedSet_le {Λ ε₀ μ ν ε : ℝ} (hbound : ∀ x ∈ B₀, |x| ≤ N)
    (hN : 0 < N) (hΛ : N ≤ Λ * #B₀) (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε)
    (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min ε₀ μ) :
    20 * ε * #(paddedSet B₀ N ⌈10 / ν⌉₊) ≤ min ε₀ μ * #B₀ := by
  have hΛ₀ : 0 < Λ + 1 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith [(Nat.cast_nonneg (α := ℝ) #B₀)]
  have hm : 0 ≤ min ε₀ μ := by nlinarith [mul_pos hΛ₀ hε]
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 12 * (Λ + 1))
  nlinarith [mul_le_mul_of_nonneg_left hεΛ (Nat.cast_nonneg (α := ℝ) #(paddedSet B₀ N ⌈10 / ν⌉₊)),
    mul_le_mul_of_nonneg_left (mul_card_paddedSet_le hbound hΛ hν hν₁) hm,
    mul_nonneg (mul_nonneg hm (Nat.cast_nonneg (α := ℝ) #B₀)) hΛ₀.le]

/-- **Padding with an interval.** Let `B₀` be a finite set of integers and `N > 0` with:
`B₀ = -B₀`; `-N ∈ B₀` and `|x| ≤ N` for `x ∈ B₀`, with `N ≤ Λ * #B₀`; at most `δ * #B₀ ^ 2` pairs
of `B₀ ×ˢ B₀` have their sum in `{2 * b | b ∈ B₀}`; removing at most `ε₀ * #B₀` elements from
`B₀` removes at most `#B₀ / 80` elements from `B₀ + B₀`; and more than `μ * #B₀` elements
`b ∈ B₀` satisfy `10 * (b + N) ≤ #B₀`. Let `0 < ν ≤ 1` and `ε > 0` with
`240 * (Λ + 1) * ε ≤ ν * min ε₀ μ`. Then there are a finite set `A` of integers and `Γ ⊆ A ×ˢ A`
with at least `(1 - δ) * #A ^ 2` pairs and `#(restrictedSumset Γ) ≤ (2 + ν) * #A` such that every
`A' ⊆ A` and `B' ⊆ A` with at least `(1 - ε) * #A` elements each satisfy
`#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
theorem exists_restrictedSumset_add_lt_card_add {B₀ : Finset ℤ} {N : ℕ} {Λ δ ε₀ μ ν ε : ℝ}
    (hN : 0 < N) (hsymm : ∀ x ∈ B₀, -x ∈ B₀) (hNmem : -(N : ℤ) ∈ B₀)
    (hbound : ∀ x ∈ B₀, |x| ≤ N) (hΛ : N ≤ Λ * #B₀)
    (hprog : #{p ∈ B₀ ×ˢ B₀ | p.1 + p.2 ∈ B₀.image (2 * ·)} ≤ δ * #B₀ ^ 2)
    (hrobust : ∀ B' ⊆ B₀, #(B₀ \ B') ≤ ε₀ * #B₀ → 80 * #((B₀ + B₀) \ (B' + B')) ≤ #B₀)
    (hend : μ * #B₀ < #{b ∈ B₀ | 10 * (b + N) ≤ (#B₀ : ℤ)}) (hν : 0 < ν) (hν₁ : ν ≤ 1) (hε : 0 < ε)
    (hεΛ : 240 * (Λ + 1) * ε ≤ ν * min ε₀ μ) :
    ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - δ) * #A ^ 2 ≤ #Γ ∧
      #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
      ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε) * #A ≤ #A' → (1 - ε) * #A ≤ #B' →
        #(restrictedSumset Γ) + ε * #A < #(A' + B') := by
  have hB₀ : B₀.Nonempty := ⟨_, hNmem⟩
  refine ⟨paddedSet B₀ N ⌈10 / ν⌉₊, paddedPairs B₀ N ⌈10 / ν⌉₊, sdiff_subset,
    card_paddedPairs hB₀ hprog, card_restrictedSumset_paddedPairs_le hbound hB₀ hν hν₁, ?_⟩
  intro A' hA' B' hB' hA'card hB'card
  exact card_restrictedSumset_paddedPairs_add_lt_card_add hsymm hbound hN
    (by grind [ten_le_ceil_ten_div hν hν₁]) hrobust hend hε
    (twenty_mul_mul_card_paddedSet_le hbound hN hΛ hν hν₁ hε hεΛ) hA' hB' hA'card hB'card

end AlmostAllBSG
