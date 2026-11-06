/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.ArithmeticRemoval
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Cleaning up a pair of sets almost all of whose sums are popular

Let `X` and `Y` be finite subsets of an abelian group and let `P` be a set of sums, and suppose
that all but a `δ` proportion of the pairs `(u, v) ∈ X ×ˢ Y` satisfy `u + v ∈ P`. This file gives
two ways of passing to large subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` whose whole sumset is close to `P`.

The sharp one applies when `#(X + Y)` is at most a constant multiple of `min #X #Y`. It removes
from `X`, `Y` and `(X + Y) \ P` a few elements so that no sum survives outside `P`, by the
arithmetic removal lemma applied inside a translate of `X + Y`, whose doubling is bounded by the
Plünnecke–Ruzsa inequality. It is a variant of Shao's almost-all Balog–Szemerédi–Gowers theorem
(arXiv:1811.10707, Theorem 1.1), which assumes instead that the sums of the pairs in a set
`Γ ⊆ X ×ˢ Y` of density `1 - δ` are few. Here `Γ` is the set of pairs with sum in `P`, and the
hypothesis on `#(X + Y)` is an additional one.

The crude one has no restriction on `#(X + Y)`. It only gives
`#(X₀ + Y₀) * (#X * #Y) ≤ 2 * #P ^ 3`, but it is elementary: every `z ∈ X₀ + Y₀` has many
representations as `p₁ + p₂ - p₃` with `p₁, p₂, p₃ ∈ P`.

`AlmostAllBSG.AbelianGroup` combines the two.

## Main definitions

* `AlmostAllBSG.Cleanup.badPairs X Y P`: the pairs of `X ×ˢ Y` whose sum is not in `P`.

## Main statements

* `AlmostAllBSG.Cleanup.exists_subset_card_sdiff_le_card_add_le_of_isRemovable`: the sharp
  cleanup, for any removal threshold.
* `AlmostAllBSG.Cleanup.exists_subset_card_sdiff_le_card_add_le`: the sharp cleanup, with the
  threshold of the arithmetic removal lemma.
* `AlmostAllBSG.Cleanup.exists_subset_card_sdiff_le_card_add_mul_le`: the crude cleanup.
-/

@[expose] public section

open Finset

open scoped Pointwise

namespace AlmostAllBSG.Cleanup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Translates

Translates are Mathlib's pointwise `t +ᵥ s`; only the membership criterion in the form used
throughout this file needs to be spelled out.
-/

/-- An element lies in the translate `t +ᵥ s` when its difference with `t` lies in `s`. -/
lemma mem_vadd_finset_iff_sub_mem {t a : G} {s : Finset G} : a ∈ t +ᵥ s ↔ a - t ∈ s := by
  rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]

/-- A translate of `X` sits inside the corresponding translate of `X + Y`. -/
private lemma neg_vadd_subset_left {X Y : Finset G} {u v : G} (hv : v ∈ Y) :
    (-u) +ᵥ X ⊆ (-(u + v)) +ᵥ (X + Y) := by
  intro a ha
  rw [mem_vadd_finset_iff_sub_mem] at ha ⊢
  convert add_mem_add ha hv using 1
  abel

/-- A translate of `Y` sits inside the corresponding translate of `X + Y`. -/
private lemma neg_vadd_subset_right {X Y : Finset G} {u v : G} (hu : u ∈ X) :
    (-v) +ᵥ Y ⊆ (-(u + v)) +ᵥ (X + Y) := by
  intro b hb
  rw [mem_vadd_finset_iff_sub_mem] at hb ⊢
  convert add_mem_add hu hb using 1
  abel

/-- Translating back a subset `A'` of a translate `-u +ᵥ X` deletes as many elements of `X` as
`A'` deletes from the translate. -/
private lemma card_sdiff_vadd {X A' : Finset G} (u : G) :
    #(X \ (u +ᵥ A')) = #(((-u) +ᵥ X) \ A') := by
  rw [← card_vadd_finset u ((-u +ᵥ X) \ A'), vadd_finset_sdiff, vadd_neg_vadd]

/-! ### A bound for the fourfold sumset -/

/-- The Ruzsa triangle inequality bounds the doubling of `X` by the square of `#(X + Y)`. -/
lemma card_self_add_mul_le (X Y : Finset G) : #(X + X) * #Y ≤ #(X + Y) * #(X + Y) := by
  simpa [add_comm Y X] using ruzsa_triangle_inequality_add_add_add X Y X

/-- The Plünnecke–Ruzsa inequality for the fourfold sumset, cleared of denominators. -/
private lemma card_four_nsmul_mul_le {X : Finset G} (hX : X.Nonempty) (U : Finset G) :
    #((4 : ℕ) • U) * #X ^ 3 ≤ #(X + U) ^ 4 := by
  have hpr := pluennecke_ruzsa_inequality_nsmul_add hX U 4
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hpr
  refine Nat.le_of_mul_le_mul_right ?_ hX.card_pos
  rw [mul_assoc, ← pow_succ]
  exact_mod_cast hpr

/-- The fourfold sumset `(X + Y) + (X + Y)` is controlled by `#(X + Y)`. This is the
Plünnecke–Ruzsa inequality applied to `X ∪ Y` with base `X`, together with the Ruzsa triangle
inequality. -/
lemma card_add_add_le {X : Finset G} (hX : X.Nonempty) (Y : Finset G) :
    #((X + Y) + (X + Y)) * (#X ^ 3 * #Y ^ 4) ≤ 16 * #(X + Y) ^ 8 := by
  have hXU : #(X + (X ∪ Y)) * #Y ≤ 2 * #(X + Y) ^ 2 := by
    rw [add_union]
    grw [card_union_le, add_mul, card_self_add_mul_le, (card_le_card_add_left hX : #Y ≤ #(X + Y))]
    grind
  have hsub : (X + Y) + (X + Y) ⊆ (4 : ℕ) • (X ∪ Y) := by
    rw [(by norm_num : 4 = 2 + 2), add_nsmul, two_nsmul]
    gcongr <;> simp
  rw [← mul_assoc]
  grw [card_le_card hsub, card_four_nsmul_mul_le hX, ← mul_pow, hXU]
  grind

/-- If `#(X + Y) ≤ D * min #X #Y`, then the doubling of `X + Y` is at most `16 * D ^ 7`. -/
private lemma card_add_add_le_mul {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) {D : ℝ}
    (hD : 0 ≤ D) (hS : #(X + Y) ≤ D * min (#X : ℝ) #Y) :
    #((X + Y) + (X + Y)) ≤ 16 * D ^ 7 * #(X + Y) := by
  have hS7 : (#(X + Y) : ℝ) ^ 7 ≤ D ^ 7 * (#X ^ 3 * #Y ^ 4) :=
    calc (#(X + Y) : ℝ) ^ 7 ≤ (D * min (#X : ℝ) #Y) ^ 7 := by gcongr
      _ = D ^ 7 * (min (#X : ℝ) #Y ^ 3 * min (#X : ℝ) #Y ^ 4) := by ring
      _ ≤ D ^ 7 * (#X ^ 3 * #Y ^ 4) := by gcongr <;> simp
  have h16 : (#((X + Y) + (X + Y)) : ℝ) * (#X ^ 3 * #Y ^ 4) ≤ 16 * #(X + Y) ^ 8 := by
    exact_mod_cast card_add_add_le hX Y
  refine le_of_mul_le_mul_right ?_
    (pow_pos (by exact_mod_cast (hX.add hY).card_pos : (0 : ℝ) < #(X + Y)) 7)
  nlinarith [mul_le_mul_of_nonneg_left hS7 (by positivity : (0 : ℝ) ≤ #((X + Y) + (X + Y))),
    mul_le_mul_of_nonneg_left h16 (pow_nonneg hD 7)]

/-! ### The sharp cleanup, via arithmetic removal -/

/-- The pairs of `X ×ˢ Y` whose sum misses `P`. -/
def badPairs (X Y P : Finset G) : Finset (G × G) := {p ∈ X ×ˢ Y | p.1 + p.2 ∉ P}

/-- A pair is bad when its entries lie in `X` and `Y` and its sum misses `P`. -/
lemma mk_mem_badPairs {X Y P : Finset G} {a b : G} :
    (a, b) ∈ badPairs X Y P ↔ a ∈ X ∧ b ∈ Y ∧ a + b ∉ P := by
  simp [badPairs, and_assoc]

/-- The solutions of `a + b = c` in the translated sets are exactly the bad pairs. -/
lemma card_sumTriples_neg_vadd_eq_card_badPairs (X Y P : Finset G) (u v : G) :
    #(ArithmeticRemoval.sumTriples ((-u) +ᵥ X) ((-v) +ᵥ Y) ((-(u + v)) +ᵥ ((X + Y) \ P)))
      = #(badPairs X Y P) := by
  symm
  apply card_nbij' (fun (a, b) ↦ (a - u, b - v, a + b - (u + v))) (fun (a, b, _) ↦ (a + u, b + v))
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mk_mem_badPairs] at h
    obtain ⟨ha, hb, hab⟩ := h
    simp only [mem_coe, ArithmeticRemoval.mem_sumTriples, mem_vadd_finset_iff_sub_mem,
      sub_neg_eq_add, sub_add_cancel, mem_sdiff]
    exact ⟨ha, hb, ⟨add_mem_add ha hb, hab⟩, by abel⟩
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, ArithmeticRemoval.mem_sumTriples, mem_vadd_finset_iff_sub_mem,
      sub_neg_eq_add, mem_sdiff] at h
    obtain ⟨ha, hb, ⟨-, hc⟩, rfl⟩ := h
    simp only [mem_coe, mk_mem_badPairs]
    exact ⟨ha, hb, by grind⟩
  · rintro ⟨a, b⟩ -
    simp
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, ArithmeticRemoval.mem_sumTriples] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp only [Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩

/-- If no solution of `a + b = c` survives with `a ∈ A'`, `b ∈ B'` and `c ∈ C'`, then translating
`A'` and `B'` back gives sums that lie in `P` or come from an element of the translate of
`(X + Y) \ P` deleted in `C'`. -/
private lemma vadd_add_vadd_subset {X Y P A' B' C' : Finset G} {u v : G} (hA' : A' ⊆ (-u) +ᵥ X)
    (hB' : B' ⊆ (-v) +ᵥ Y) (hfree : ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c) :
    (u +ᵥ A') + (v +ᵥ B') ⊆ P ∪ ((u + v) +ᵥ (((-(u + v)) +ᵥ ((X + Y) \ P)) \ C')) := by
  rw [vadd_add_vadd_comm]
  intro z hz
  obtain ⟨_, hw, rfl⟩ := mem_vadd_finset.1 hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hw
  have hab : (u + v) +ᵥ (a + b) ∈ X + Y := by
    rw [← vadd_add_vadd_comm]
    exact add_mem_add (mem_neg_vadd_finset_iff.1 (hA' ha)) (mem_neg_vadd_finset_iff.1 (hB' hb))
  rw [mem_union, vadd_mem_vadd_finset_iff, mem_sdiff, mem_neg_vadd_finset_iff, mem_sdiff]
  grind

/-- **The cleanup lemma**, for any removal threshold. If all but a `δ` proportion of the pairs of
`X ×ˢ Y` have their sum in `P`, if `#(X + Y)` is at most `D * min #X #Y`, and if every set `Z` with
`#(Z + Z) ≤ 16 * D ^ 7 * #Z` is `(ρ / D, δ)`-removable, then removing a `ρ`-fraction of
`min #X #Y` elements from `X` and from `Y` leaves a pair whose whole sumset exceeds `P` by at most
`ρ * min #X #Y` elements.

The proof translates `X` and `Y` by `-u` and `-v` for some `u ∈ X` and `v ∈ Y`, so that both land
in the translate `Z` of `X + Y` by `-(u + v)`, whose doubling is bounded by `card_add_add_le_mul`.
The bad pairs are the solutions of `a + b = c` with `c` in the translate of `(X + Y) \ P`, so the
removal property of `Z` deletes few elements from the three translates and destroys all of these
solutions. -/
lemma exists_subset_card_sdiff_le_card_add_le_of_isRemovable {X Y P : Finset G}
    (hX : X.Nonempty) (hY : Y.Nonempty) {D ρ δ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hS : #(X + Y) ≤ D * min (#X : ℝ) #Y)
    (hrem : ∀ Z : Finset G, #(Z + Z) ≤ 16 * D ^ 7 * #Z → ArithmeticRemoval.IsRemovable Z (ρ / D) δ)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y, #(X \ X₀) ≤ ρ * min (#X : ℝ) #Y ∧ #(Y \ Y₀) ≤ ρ * min (#X : ℝ) #Y ∧
      #(X₀ + Y₀) ≤ #P + ρ * min (#X : ℝ) #Y := by
  have hδ : 0 ≤ δ := by
    refine nonneg_of_mul_nonneg_left (b := #X * #Y) ?_ (by simp [hX.card_pos, hY.card_pos])
    grw [← hbad]
    positivity
  obtain ⟨u, hu⟩ := hX
  obtain ⟨v, hv⟩ := hY
  have hsol : #(ArithmeticRemoval.sumTriples ((-u) +ᵥ X) ((-v) +ᵥ Y)
      ((-(u + v)) +ᵥ ((X + Y) \ P))) ≤ δ * #((-(u + v)) +ᵥ (X + Y)) ^ 2 := by
    rw [card_sumTriples_neg_vadd_eq_card_badPairs, card_vadd_finset, sq]
    grw [← card_le_card_add_right ⟨v, hv⟩, ← card_le_card_add_left ⟨u, hu⟩]
    exact hbad
  have hdel : ρ / D * #((-(u + v)) +ᵥ (X + Y)) ≤ ρ * min (#X : ℝ) #Y := by
    rw [card_vadd_finset, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨A', hA', B', hB', C', -, hAdel, hBdel, hCdel, hfree⟩ :=
    hrem _
      (by simpa [vadd_add_vadd_comm] using card_add_add_le_mul ⟨u, hu⟩ ⟨v, hv⟩ (by linarith) hS)
      _ (neg_vadd_subset_left hv) _ (neg_vadd_subset_right hu) _
      (vadd_finset_subset_vadd_finset sdiff_subset) hsol
  refine ⟨u +ᵥ A', vadd_finset_subset_iff.2 hA', v +ᵥ B', vadd_finset_subset_iff.2 hB', ?_, ?_, ?_⟩
  · grw [card_sdiff_vadd, hAdel, hdel]
  · grw [card_sdiff_vadd, hBdel, hdel]
  · grw [card_le_card (vadd_add_vadd_subset (P := P) hA' hB' hfree), card_union_le]
    push_cast
    grw [card_vadd_finset, hCdel, hdel]

/-- **The cleanup lemma.** If all but a `δ` proportion of the pairs of `X ×ˢ Y` have their sum in
`P`, and if `#(X + Y)` is at most `D * min #X #Y`, then removing a `ρ`-fraction of `min #X #Y`
elements from `X` and from `Y` leaves a pair whose whole sumset exceeds `P` by at most
`ρ * min #X #Y` elements. The removal property comes from the arithmetic removal lemma. -/
lemma exists_subset_card_sdiff_le_card_add_le {X Y P : Finset G} (hX : X.Nonempty)
    (hY : Y.Nonempty) {D ρ δ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hS : #(X + Y) ≤ D * min (#X : ℝ) #Y)
    (hδ' : δ ≤ ArithmeticRemoval.removalConst (16 * D ^ 7) (ρ / D))
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y, #(X \ X₀) ≤ ρ * min (#X : ℝ) #Y ∧ #(Y \ Y₀) ≤ ρ * min (#X : ℝ) #Y ∧
      #(X₀ + Y₀) ≤ #P + ρ * min (#X : ℝ) #Y := by
  refine exists_subset_card_sdiff_le_card_add_le_of_isRemovable hX hY hD hρ hS ?_ hbad
  intro Z hZ
  exact (ArithmeticRemoval.isRemovable_removalConst (by positivity) hZ (by positivity)).mono hδ'

/-! ### The crude covering bound -/

/-- Counting the bad pairs one first coordinate at a time. -/
lemma sum_card_filter_eq_card_badPairs_left (X Y P : Finset G) :
    ∑ u ∈ X, #{w ∈ Y | u + w ∉ P} = #(badPairs X Y P) := by
  simp [badPairs, card_filter, sum_product]

/-- Counting the bad pairs one second coordinate at a time. -/
lemma sum_card_filter_eq_card_badPairs_right (X Y P : Finset G) :
    ∑ v ∈ Y, #{w ∈ X | w + v ∉ P} = #(badPairs X Y P) := by
  simp [badPairs, card_filter, sum_product_right]

omit [AddCommGroup G] in
/-- Markov's inequality for a count: if `∑ u ∈ X, f u ≤ δ * (#X * n)`, then at most `ρ * #X`
elements `u` of `X` have `f u > δ / ρ * n`. -/
private lemma card_sdiff_filter_le {X : Finset G} {f : G → ℕ} {δ ρ n : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) (hn : 0 < n) (hf : ∑ u ∈ X, (f u : ℝ) ≤ δ * (#X * n)) :
    #(X \ {u ∈ X | f u ≤ δ / ρ * n}) ≤ ρ * #X := by
  rw [← filter_not, ← mul_le_mul_iff_of_pos_right (by positivity : 0 < δ / ρ * n), ← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ (fun u ↦ (f u : ℝ)) _ fun _ _ ↦ by grind,
    sum_le_sum_of_subset_of_nonneg (filter_subset _ X) fun _ _ _ ↦ by positivity, hf]
  field_simp
  rfl

/-- The pairs `(x, y) ∈ X ×ˢ Y` such that `u + y`, `x + v` and `x + y` all lie in `P`. Each of them
gives the representation `u + v = (u + y) + (x + v) - (x + y)`. -/
private def goodPairs (X Y P : Finset G) (u v : G) : Finset (G × G) :=
  {q ∈ X ×ˢ Y | u + q.2 ∈ P ∧ q.1 + v ∈ P ∧ q.1 + q.2 ∈ P}

/-- The good pairs inject into the representations of `u + v` as `p₁ + p₂ - p₃`. -/
private lemma card_goodPairs_le (X Y P : Finset G) (u v : G) :
    #(goodPairs X Y P u v) ≤ #{t ∈ P ×ˢ P ×ˢ P | t.1 + t.2.1 - t.2.2 = u + v} := by
  apply card_le_card_of_injOn (fun (x, y) ↦ (u + y, x + v, x + y))
  · rintro ⟨x, y⟩ hq
    simp only [goodPairs, mem_coe, mem_filter, mem_product] at hq ⊢
    obtain ⟨-, hy, hx, hxy⟩ := hq
    exact ⟨⟨hy, hx, hxy⟩, by abel⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp_all

/-- A pair of `X ×ˢ Y` that is not good is bad, or has a bad partner of `u` or of `v`. -/
private lemma card_le_card_goodPairs_add (X Y P : Finset G) (u v : G) :
    #X * #Y ≤ #(goodPairs X Y P u v) + #X * #{w ∈ Y | u + w ∉ P}
      + #{w ∈ X | w + v ∉ P} * #Y + #(badPairs X Y P) := by
  have hcover : X ×ˢ Y ⊆ goodPairs X Y P u v ∪ X ×ˢ {w ∈ Y | u + w ∉ P}
      ∪ {w ∈ X | w + v ∉ P} ×ˢ Y ∪ badPairs X Y P := by
    rintro ⟨x, y⟩ hq
    simp only [mem_product] at hq
    simp only [goodPairs, mem_union, mem_filter, mem_product, mk_mem_badPairs, hq]
    tauto
  rw [← card_product, ← card_product, ← card_product]
  grw [card_le_card hcover, card_union_le, card_union_le, card_union_le]

/-- If `u` and `v` have few bad partners and there are few bad pairs, then `u + v` has at least
`#X * #Y / 2` representations as `p₁ + p₂ - p₃` with `p₁, p₂, p₃ ∈ P`. -/
private lemma card_mul_le_two_mul_card {X Y P : Finset G} {u v : G} {δ η : ℝ}
    (hδ : 8 * δ ≤ 1) (hη : 8 * η ≤ 1) (hu : #{w ∈ Y | u + w ∉ P} ≤ η * #Y)
    (hv : #{w ∈ X | w + v ∉ P} ≤ η * #X) (hbad : #(badPairs X Y P) ≤ δ * (#X * #Y)) :
    (#X : ℝ) * #Y ≤ 2 * #{t ∈ P ×ˢ P ×ˢ P | t.1 + t.2.1 - t.2.2 = u + v} := by
  have hgood : (#X : ℝ) * #Y ≤ #(goodPairs X Y P u v) + #X * #{w ∈ Y | u + w ∉ P}
      + #{w ∈ X | w + v ∉ P} * #Y + #(badPairs X Y P) := by
    exact_mod_cast card_le_card_goodPairs_add X Y P u v
  have hrepr : (#(goodPairs X Y P u v) : ℝ)
      ≤ #{t ∈ P ×ˢ P ×ˢ P | t.1 + t.2.1 - t.2.2 = u + v} := by
    exact_mod_cast card_goodPairs_le X Y P u v
  nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ #X),
    mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ #Y),
    (by positivity : (0 : ℝ) ≤ #X * #Y)]

/-- If every element of `S` has at least `m / 2` representations as `p₁ + p₂ - p₃` with
`p₁, p₂, p₃ ∈ P`, then `#S * m ≤ 2 * #P ^ 3`. -/
private lemma card_mul_le_of_forall_le {S P : Finset G} {m : ℝ}
    (h : ∀ z ∈ S, m ≤ 2 * #{t ∈ P ×ˢ P ×ˢ P | t.1 + t.2.1 - t.2.2 = z}) :
    #S * m ≤ 2 * #P ^ 3 := by
  rw [← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ _ _ h, ← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    card_filter_le]
  simp [pow_succ, mul_assoc]

/-- **The covering bound.** If all but a `δ` proportion of the pairs of `X ×ˢ Y` have their sum in
`P`, then after deleting a `ρ`-fraction of `X` and of `Y` every remaining sum has at least
`#X * #Y / 2` representations as `p₁ + p₂ - p₃` with `p₁, p₂, p₃ ∈ P`, whence the remaining sumset
has at most `2 * #P ^ 3 / (#X * #Y)` elements. The deleted elements are those with more than a
`δ / ρ` proportion of bad partners. -/
lemma exists_subset_card_sdiff_le_card_add_mul_le {X Y P : Finset G} (hX : X.Nonempty)
    (hY : Y.Nonempty) {δ ρ : ℝ} (hδ : 0 < δ) (hρ1 : ρ ≤ 1) (hδρ : 8 * δ ≤ ρ)
    (hbad : #(badPairs X Y P) ≤ δ * (#X * #Y)) :
    ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, #(X \ X₁) ≤ ρ * #X ∧ #(Y \ Y₁) ≤ ρ * #Y ∧
      (#(X₁ + Y₁) : ℝ) * (#X * #Y) ≤ 2 * #P ^ 3 := by
  have hρ : 0 < ρ := by linarith
  have hδρ' : 8 * (δ / ρ) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hρ]
    linarith
  refine ⟨{u ∈ X | #{w ∈ Y | u + w ∉ P} ≤ δ / ρ * #Y}, filter_subset _ _,
    {v ∈ Y | #{w ∈ X | w + v ∉ P} ≤ δ / ρ * #X}, filter_subset _ _,
    card_sdiff_filter_le hδ hρ (by exact_mod_cast hY.card_pos) ?_,
    card_sdiff_filter_le hδ hρ (by exact_mod_cast hX.card_pos) ?_, ?_⟩
  · rwa [← Nat.cast_sum, sum_card_filter_eq_card_badPairs_left]
  · rwa [← Nat.cast_sum, sum_card_filter_eq_card_badPairs_right, mul_comm (#Y : ℝ)]
  apply card_mul_le_of_forall_le
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
  obtain ⟨-, hu⟩ := mem_filter.1 hu
  obtain ⟨-, hv⟩ := mem_filter.1 hv
  exact card_mul_le_two_mul_card (by linarith) hδρ' hu hv hbad

end AlmostAllBSG.Cleanup
