/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
public import ArithmeticTriangleRemovalInVectorSpaces.MulticoloredSumFree.Exponent
import AlmostAllBSG.FreimanModel
import ArithmeticTriangleRemovalInVectorSpaces.DisjointTriangles.MaximalFamily

/-!
# The almost-all Balog–Szemerédi–Gowers theorem in `Fin n → ZMod p` with polynomial bounds

In `Fin n → ZMod p`, Fox and Lovász proved the arithmetic removal lemma with the polynomial
threshold `δ = (ε / 3) ^ C p`, where `C p = 1 + 1 / c p`; their theorem is
`ArithmeticTriangleRemovalInVectorSpaces.exists_subset_card_sdiff_add_le_of_card_triangles_lt`.
The property `ArithmeticRemoval.HasPolynomialRemoval p C` says that in every `Fin m → ZMod p` the
whole space is `(ε, (ε / 3) ^ C)`-removable for `0 < ε ≤ 1`, and the theorem of Fox and Lovász
gives it for `C = C p`.

From it we deduce Corollary 2.6 of Shao, the removal lemma in a set `X` of small doubling with a
polynomial threshold, by mapping `X` to a dense subset of some `Fin m → ZMod p` through a linear map
that is injective on `X` and reflects the equation `a + b = c` on `X`. The almost-all
Balog–Szemerédi–Gowers argument of `AlmostAllBSG.AbelianGroup` then gives Theorem 1.1 of Shao in
`Fin n → ZMod p` with `δ = (ε / K) ^ O_p(1)`.

## Main definitions

* `AlmostAllBSG.ArithmeticRemoval.HasPolynomialRemoval p C`: the arithmetic removal lemma in the
  spaces `Fin m → ZMod p` with threshold `(ε / 3) ^ C`.
* `AlmostAllBSG.VectorSpace.delta p C L η`: the polynomial modulus.

## Main statements

* `AlmostAllBSG.ArithmeticRemoval.hasPolynomialRemoval_C`: the removal lemma of Fox and Lovász
  (Theorem 2.4 of Shao), as `HasPolynomialRemoval p (C p)`.
* `AlmostAllBSG.ArithmeticRemoval.isRemovable_of_hasPolynomialRemoval`: Corollary 2.6 of Shao for
  any exponent `C`, and `AlmostAllBSG.ArithmeticRemoval.isRemovable_rpow_C` for `C p`.
* `AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add`: Theorem 1.1 of
  Shao in `Fin n → ZMod p`, with `δ = VectorSpace.delta p (C p) K ε`.
* `AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow`:
  Theorem 1.1 of Shao in `Fin n → ZMod p`, with `δ = (ε / K) ^ (C p * (66 + logb 2 p) + 5)`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace AlmostAllBSG

namespace ArithmeticRemoval

/-- The arithmetic removal lemma in the spaces `Fin m → ZMod p` with the polynomial threshold
`(ε / 3) ^ C`: for all `m` and `0 < ε ≤ 1`, the whole space `Fin m → ZMod p` is
`(ε, (ε / 3) ^ C)`-removable. Fox and Lovász proved it for `C = C_p` (Theorem 2.4 of Shao). The
numeral is a natural number, so that the definition contains no proofs. -/
def HasPolynomialRemoval (p : ℕ) [NeZero p] (C : ℝ) : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    IsRemovable (univ : Finset (Fin m → ZMod p)) ε ((ε / (3 : ℕ)) ^ C)

section Comap

variable {G H F : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
  [FunLike F G H]

/-- If `f` reflects the equation `a + b = c` on `X`, then the images of `A`, `B`, `C ⊆ X` carry at
most as many solutions as `A`, `B`, `C` themselves. -/
private lemma card_filter_image_le {X A B C : Finset G} (f : F) (hA : A ⊆ X) (hB : B ⊆ X)
    (hC : C ⊆ X) (hsol : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, f a + f b = f c → a + b = c) :
    #{x ∈ A.image f ×ˢ B.image f ×ˢ C.image f | x.1 + x.2.1 = x.2.2} ≤
      #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} := by
  apply card_le_card_of_surjOn (Prod.map f (Prod.map f f))
  rintro ⟨a', b', c'⟩ hx
  simp only [coe_filter, mem_product, mem_image, Set.mem_ofPred_eq] at hx
  obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, habc⟩ := hx
  exact ⟨(a, b, c), by simp [ha, hb, hc, hsol a (hA ha) b (hB hb) c (hC hc) habc], rfl⟩

omit [AddCommGroup G] [AddCommGroup H] in
/-- Pulling back a subset `A'` of the image of `A` along a map injective on `A` removes at most
`#(A.image f \ A')` elements from `A`. -/
private lemma card_sdiff_filter_le {A : Finset G} {A' : Finset H} (f : F) (hf : Set.InjOn f A) :
    #(A \ {a ∈ A | f a ∈ A'}) ≤ #(A.image f \ A') := by
  apply card_le_card_of_injOn f
  · intro a ha
    simp only [coe_sdiff, coe_filter, Set.mem_sdiff, mem_coe, Set.mem_ofPred_eq] at ha
    simp only [coe_sdiff, coe_image, Set.mem_sdiff, Set.mem_image, mem_coe]
    grind
  · exact hf.mono (by simp)

/-- Removability pulls back along a map `f` from `X` to `Y` that is injective on `X` and reflects
the equation `a + b = c` on `X`: if `Y` is `(ε', δ')`-removable, `δ * #X ^ 2 ≤ δ' * #Y ^ 2` and
`ε' * #Y ≤ ε * #X`, then `X` is `(ε, δ)`-removable. -/
lemma IsRemovable.comap [AddMonoidHomClass F G H] {X : Finset G} {Y : Finset H} {ε δ ε' δ' : ℝ}
    (f : F) (h : IsRemovable Y ε' δ') (hXY : ∀ x ∈ X, f x ∈ Y) (hf : Set.InjOn f X)
    (hsol : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, f a + f b = f c → a + b = c)
    (hδ : δ * #X ^ 2 ≤ δ' * #Y ^ 2) (hε : ε' * #Y ≤ ε * #X) : IsRemovable X ε δ := by
  intro A hA B hB C hC hcount
  obtain ⟨A', hA', B', hB', C', hC', hAd, hBd, hCd, hno⟩ :=
    h (A.image f) (image_subset_iff.2 fun a ha ↦ hXY a (hA ha))
      (B.image f) (image_subset_iff.2 fun b hb ↦ hXY b (hB hb))
      (C.image f) (image_subset_iff.2 fun c hc ↦ hXY c (hC hc))
      (by grw [card_filter_image_le f hA hB hC hsol, hcount, hδ])
  refine ⟨{a ∈ A | f a ∈ A'}, filter_subset _ _, {b ∈ B | f b ∈ B'}, filter_subset _ _,
    {c ∈ C | f c ∈ C'}, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · grw [card_sdiff_filter_le f (hf.mono hA), hAd, hε]
  · grw [card_sdiff_filter_le f (hf.mono hB), hBd, hε]
  · grw [card_sdiff_filter_le f (hf.mono hC), hCd, hε]
  intro a ha b hb c hc habc
  rw [mem_filter] at ha hb hc
  obtain ⟨-, ha⟩ := ha
  obtain ⟨-, hb⟩ := hb
  obtain ⟨-, hc⟩ := hc
  exact hno _ ha _ hb _ hc (by simp [← habc])

/-- By the Plünnecke–Ruzsa inequality, a nonempty set with `#(X + X) ≤ K * #X` has at most
`2 * K ^ 3 * #X` nonzero elements in `X + X - X` and `X - X`. -/
private lemma card_erase_union_le {X : Finset G} {K : ℝ} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ K * #X) : #(((X + X - X) ∪ (X - X)).erase 0) ≤ 2 * K ^ 3 * #X := by
  have h₁ := card_nsmul_sub_nsmul_le hX hXX 2 1
  have h₂ := card_nsmul_sub_nsmul_le hX hXX 1 1
  simp only [two_nsmul, one_nsmul, Nat.reduceAdd] at h₁ h₂
  grw [card_erase_le, card_union_le]
  push_cast
  grw [h₁, h₂, pow_le_pow_right₀ (one_le_of_card_add_le hX hXX) (by grind : 2 ≤ 3)]
  linarith

end Comap

variable {p : ℕ} [Fact p.Prime] {C : ℝ}

/-- A set `X` with `#(X + X) ≤ K * #X` in `Fin n → ZMod p` has a dense model for the equation
`a + b = c`: a linear map `f` to some `Fin m → ZMod p`, injective on `X` and reflecting `a + b = c`
on `X`, with `p ^ m ≤ 2 * p * K ^ 3 * #X`. The kernel of `f` avoids the nonzero elements of
`X + X - X` and `X - X`, which number less than `2 * K ^ 3 * #X`. -/
private lemma exists_linearMap_injOn_add_eq {n : ℕ} {X : Finset (Fin n → ZMod p)} {K : ℝ}
    (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) :
    ∃ m, ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p), Set.InjOn f X ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, f a + f b = f c → a + b = c) ∧
        p ^ m ≤ 2 * p * K ^ 3 * #X := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (x := 2 * K ^ 3 * #X)
    (by nlinarith [one_le_pow₀ (n := 3) (one_le_of_card_add_le hX hXX),
      (Nat.one_le_cast (α := ℝ)).2 hX.card_pos])
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hS : (#(((X + X - X) ∪ (X - X)).erase 0) : ℝ) < p ^ (k + 1) := by
    grw [card_erase_union_le hX hXX, ← hk']
  obtain ⟨f, hf⟩ := exists_linearMap_forall_ne_zero (notMem_erase 0 _) (by exact_mod_cast hS)
  refine ⟨k + 1, f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra h
    exact hf (x - y) (mem_erase.2 ⟨sub_ne_zero.2 h, mem_union_right _ (sub_mem_sub hx hy)⟩)
      (by simp [hxy])
  · intro a ha b hb c hc h
    by_contra h'
    exact hf (a + b - c) (mem_erase.2 ⟨sub_ne_zero.2 h',
      mem_union_left _ (sub_mem_sub (add_mem_add ha hb) hc)⟩) (by simp [h])
  · grw [pow_succ', hk]
    linarith

/-- **Corollary 2.6** of Shao. If the arithmetic removal lemma holds in the spaces
`Fin m → ZMod p` with threshold `(ε / 3) ^ C`, then every subset `X` of `Fin n → ZMod p` with
`#(X + X) ≤ K * #X`, where `K ≥ 1`, is `(ε, (ε / (6 * p * K ^ 3)) ^ C)`-removable for
`0 < ε ≤ 1`. -/
lemma isRemovable_of_hasPolynomialRemoval (hrem : HasPolynomialRemoval p C) {n : ℕ}
    {X : Finset (Fin n → ZMod p)} {K ε : ℝ} (hK : 1 ≤ K) (hXX : #(X + X) ≤ K * #X) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    IsRemovable X ε ((ε / (6 * p * K ^ 3)) ^ C) := by
  obtain rfl | hX := X.eq_empty_or_nonempty
  · intro A hA B hB Z hZ _
    refine ⟨A, subset_rfl, B, subset_rfl, Z, subset_rfl, ?_⟩
    simp_all
  obtain ⟨m, f, hinj, hsol, hm⟩ := exists_linearMap_injOn_add_eq hX hXX
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hcard : (#(univ : Finset (Fin m → ZMod p)) : ℝ) = p ^ m := by simp
  have hXm : (#X : ℝ) ≤ p ^ m := by
    rw [← hcard]
    exact_mod_cast card_le_card_of_injOn f (by simp) hinj
  have hpK : 1 ≤ 2 * p * K ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hK]
  refine (hrem m (ε / (2 * p * K ^ 3)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))).comap f (by simp) hinj hsol ?_ ?_
  · rw [hcard, Nat.cast_ofNat, (by ring : ε / (2 * p * K ^ 3) / 3 = ε / (6 * p * K ^ 3))]
    gcongr
  · grw [hcard, hm]
    field_simp
    rfl

open ArithmeticTriangleRemovalInVectorSpaces

/-- The triangles of `A ×ˢ B ×ˢ (-Z)` correspond to the solutions of `a + b = c` in
`A ×ˢ B ×ˢ Z`. -/
private lemma card_triangles_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (A B Z : Finset G) :
    #(triangles A B (-Z)) = #{x ∈ A ×ˢ B ×ˢ Z | x.1 + x.2.1 = x.2.2} := by
  apply card_nbij' (fun (a, b, c) ↦ (a, b, -c)) (fun (a, b, c) ↦ (a, b, -c))
  all_goals
    rintro ⟨a, b, c⟩
    simp only [mem_triangles, mem_neg', mem_product, coe_filter, Set.mem_ofPred_eq, mem_coe,
      neg_neg]
    grind

/-- The exponent `C p = 1 + 1 / c p` of Fox and Lovász is positive. -/
lemma C_pos : 0 < ArithmeticTriangleRemovalInVectorSpaces.C p := by
  have := c_pos (Fact.out : p.Prime).two_le
  rw [ArithmeticTriangleRemovalInVectorSpaces.C]
  positivity

/-- Deleting `-t` from `s` removes as many elements as deleting `t` from `-s`. -/
private lemma card_sdiff_neg {G : Type*} [AddGroup G] [DecidableEq G] (s t : Finset G) :
    #(s \ -t) = #(-s \ t) := by
  rw [← card_neg]
  congr 1
  ext
  simp [mem_neg']

/-- A natural number below the midpoint of `x` and `⌊x⌋₊ + 1` is at most `⌊x⌋₊`. -/
private lemma le_floor_of_le_add_floor_add_one_div_two {n : ℕ} {x : ℝ}
    (h : n ≤ (x + ⌊x⌋₊ + 1) / 2) : n ≤ ⌊x⌋₊ := by
  rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ)]
  push_cast
  linarith [Nat.lt_floor_add_one x]

/-- **The arithmetic removal lemma of Fox and Lovász** (Theorem 2.4 of Shao): the hypothesis
`HasPolynomialRemoval` holds with the exponent `C p = 1 + 1 / c p`. The removal lemma of Fox and
Lovász bounds the total number of removed elements by `ε * p ^ m` under a strict bound on the
number of triangles; since this total is a natural number, a slightly larger `ε` gives the bound
for a non-strict bound on the number of solutions. -/
lemma hasPolynomialRemoval_C :
    HasPolynomialRemoval p (ArithmeticTriangleRemovalInVectorSpaces.C p) := by
  intro m ε hε _ A _ B _ Z _ hsol
  rw [card_univ] at hsol ⊢
  set N := Fintype.card (Fin m → ZMod p)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have htri : #(triangles A B (-Z)) < ((ε * N + ⌊ε * N⌋₊ + 1) / 2 / N / 3) ^ C p * N ^ 2 := by
    rw [card_triangles_neg]
    grw [hsol]
    gcongr
    case hz => exact C_pos
    case hdb => norm_num
    rw [lt_div_iff₀ hN]
    linarith [Nat.lt_floor_add_one (ε * N)]
  obtain ⟨A', hA', B', hB', Z', hZ', hcard, hno⟩ :=
    exists_subset_card_sdiff_add_le_of_card_triangles_lt (by positivity) htri
  rw [div_mul_cancel₀ _ hN.ne'] at hcard
  have ht := le_floor_of_le_add_floor_add_one_div_two (n := #(A \ A') + #(B \ B') + #(-Z \ Z'))
    (by exact_mod_cast hcard)
  refine ⟨A', hA', B', hB', -Z', by simpa using neg_subset_neg hZ', ?_, ?_, ?_, ?_⟩
  · exact (Nat.le_floor_iff (by positivity)).1 (by grind)
  · exact (Nat.le_floor_iff (by positivity)).1 (by grind)
  · rw [card_sdiff_neg]
    exact (Nat.le_floor_iff (by positivity)).1 (by grind)
  intro a ha b hb c hc habc
  exact eq_empty_iff_forall_notMem.1 hno (a, b, -c) (mem_triangles.2 ⟨ha, hb, mem_neg'.1 hc,
    by grind⟩)

/-- **Corollary 2.6** of Shao, with the exponent `C p` of Fox and Lovász. Every subset `X` of
`Fin n → ZMod p` with `#(X + X) ≤ K * #X`, where `K ≥ 1`, is
`(ε, (ε / (6 * p * K ^ 3)) ^ C p)`-removable for `0 < ε ≤ 1`. -/
lemma isRemovable_rpow_C {n : ℕ} {X : Finset (Fin n → ZMod p)} {K ε : ℝ} (hK : 1 ≤ K)
    (hXX : #(X + X) ≤ K * #X) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    IsRemovable X ε ((ε / (6 * p * K ^ 3)) ^ ArithmeticTriangleRemovalInVectorSpaces.C p) :=
  isRemovable_of_hasPolynomialRemoval hasPolynomialRemoval_C hK hXX hε hε₁

end ArithmeticRemoval

namespace VectorSpace

/-- The polynomial almost-all Balog–Szemerédi–Gowers modulus in `Fin n → ZMod p`, given the
arithmetic removal lemma with exponent `C`. It plays the role of `delta L η` in
`AlmostAllBSG.exists_subset_card_sdiff_le_card_add_le_of_card_le`. The numerals are natural
numbers, so that the definition contains no proofs. -/
noncomputable def delta (p : ℕ) (C L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) ((η / ((48 : ℕ) * p * L ^ 3 * ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7) ^ 3)) ^ C /
    (4 : ℕ))

variable {p : ℕ} [Fact p.Prime] {C : ℝ} {n : ℕ}

/-- The polynomial modulus is positive. -/
lemma delta_pos {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) : 0 < delta p C L η := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact lt_min (by positivity) (by positivity)

/-- The binary logarithm of a prime is nonnegative. -/
private lemma logb_two_nonneg : 0 ≤ Real.logb 2 p :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast (Fact.out : p.Prime).one_le)

/-- For `0 < x ≤ 1 / 2`, `x ^ logb 2 p ≤ 1 / p`, since `(1 / 2) ^ logb 2 p = 1 / p`. -/
private lemma rpow_logb_le_one_div {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1 / 2) :
    x ^ Real.logb 2 p ≤ 1 / p := by
  have := logb_two_nonneg (p := p)
  grw [hx₁]
  rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, Real.rpow_logb two_pos (by norm_num)
    (by exact_mod_cast (Fact.out : p.Prime).pos)]

/-- The base of the power in the polynomial modulus is at least `(η / L) ^ 66 / p`. -/
private lemma pow_div_le {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) :
    (η / L) ^ 66 / p ≤ η / (48 * p * L ^ 3 * (16 * (4 * L ^ 3) ^ 7) ^ 3) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h65 : η ^ 65 * (48 * 16 ^ 3 * 4 ^ 21) ≤ 1 := by
    linarith [pow_le_pow_left₀ hη.le hη₁ 65]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h65 (by positivity : 0 ≤ η * p * L ^ 66)]

/-- The first factor of `(η / L) ^ (C * (66 + logb 2 p) + 5)` is at most the `C`-th power of the
base of the polynomial modulus. -/
private lemma rpow_le_rpow_div {L η : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hη : 0 < η)
    (hη₁ : η ≤ 1 / 2) :
    (η / L) ^ (C * (66 + Real.logb 2 p)) ≤
      (η / (48 * p * L ^ 3 * (16 * (4 * L ^ 3) ^ 7) ^ 3)) ^ C := by
  have hx : 0 < η / L := by positivity
  rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_add hx, Real.rpow_ofNat]
  refine Real.rpow_le_rpow (by positivity) ?_ hC
  grw [rpow_logb_le_one_div hx (by linarith [div_le_self hη.le hL]), ← pow_div_le hL hη hη₁]
  rw [mul_one_div]

/-- The polynomial modulus is at least a power of `η / L`: for `L ≥ 1`, `0 < η ≤ 1 / 2` and
`C ≥ 0`, `(η / L) ^ (C * (66 + logb 2 p) + 5) ≤ delta p C L η`. -/
lemma rpow_le_delta {L η : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) :
    (η / L) ^ (C * (66 + Real.logb 2 p) + 5) ≤ delta p C L η := by
  have hx : 0 < η / L := by positivity
  have hxη : η / L ≤ η := div_le_self hη.le hL
  have h₁ : (η / L) ^ (C * (66 + Real.logb 2 p)) ≤ 1 :=
    Real.rpow_le_one hx.le (by linarith) (by nlinarith [logb_two_nonneg (p := p)])
  have h₅ : (η / L) ^ 5 ≤ η / 16 := by
    nlinarith [pow_le_pow_left₀ hx.le (by linarith : η / L ≤ 1 / 2) 4]
  rw [Real.rpow_add hx, Real.rpow_ofNat, delta]
  push_cast
  refine le_min ?_ ?_
  · nlinarith [pow_pos hx 5]
  · grw [rpow_le_rpow_div (p := p) hC hL hη hη₁, h₅, div_eq_mul_one_div _ (4 : ℝ)]
    gcongr <;> linarith

/-- The polynomial modulus is at most `η / 16`. -/
lemma delta_le (p : ℕ) (C L η : ℝ) : delta p C L η ≤ η / 16 := by
  simp [delta]

/-- Four times the polynomial modulus lies below the threshold of Corollary 2.6 at the doubling
`16 * (4 * L ^ 3) ^ 7` and the deletion proportion `η / 2 / (4 * L ^ 3)`. -/
lemma four_mul_delta_le (p : ℕ) (C L η : ℝ) :
    4 * delta p C L η ≤ (η / 2 / (4 * L ^ 3) / (6 * p * (16 * (4 * L ^ 3) ^ 7) ^ 3)) ^ C := by
  rw [delta, (by ring : η / 2 / (4 * L ^ 3) / (6 * p * (16 * (4 * L ^ 3) ^ 7) ^ 3) =
    η / (48 * p * L ^ 3 * (16 * (4 * L ^ 3) ^ 7) ^ 3))]
  push_cast
  linarith [min_le_right (η / 16) ((η / (48 * p * L ^ 3 * (16 * (4 * L ^ 3) ^ 7) ^ 3)) ^ C / 4)]

/-- **The almost-all Balog–Szemerédi–Gowers theorem in `Fin n → ZMod p`, for sets of unequal
sizes.** Let `X` and `Y` be nonempty subsets of `Fin n → ZMod p`, let `L ≥ 1` and `0 < η ≤ 1`, and
let `P` be a finite set with `#P ≤ L * min #X #Y`. If at most `delta p (C p) L η * #X * #Y` pairs of
`X ×ˢ Y` have their sum outside `P`, where `C p` is the exponent of Fox and Lovász, then one can
remove at most `η * #X` elements from `X` and at most `η * #Y` elements from `Y` so that the sumset
of the remaining sets has at most `#P + η * min #X #Y` elements. -/
lemma exists_subset_card_sdiff_le_card_add_le_of_card_le {X Y P : Finset (Fin n → ZMod p)}
    {L η : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{q ∈ X ×ˢ Y | q.1 + q.2 ∉ P} ≤
      delta p (ArithmeticTriangleRemovalInVectorSpaces.C p) L η * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y := by
  refine AlmostAllBSG.exists_subset_card_sdiff_le_card_add_le_of_isRemovable hX hY hL hη hη₁ hP
    (delta_pos hL hη) (delta_le _ _ L η) ?_ hbad
  intro Z hZ
  have hL₃ : 1 ≤ 4 * L ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hL]
  exact (ArithmeticRemoval.isRemovable_rpow_C
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL₃)) hZ (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))).mono (four_mul_delta_le _ _ L η)

/-- **Theorem 1.1** of Shao in `Fin n → ZMod p`. Let `A` and `B` be subsets of `Fin n → ZMod p`
with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let `Γ ⊆ A ×ˢ B` have at least
`(1 - VectorSpace.delta p (C p) K ε) * N ^ 2` pairs, where `C p` is the exponent of Fox and
Lovász. If `#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
lemma exists_subset_card_add_le_card_restrictedSumset_add {A B : Finset (Fin n → ZMod p)}
    {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ} {K ε : ℝ} (hA : #A = N)
    (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - delta p (ArithmeticTriangleRemovalInVectorSpaces.C p) K ε) * N ^ 2 ≤ #Γ)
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

/-- **Theorem 1.1** of Shao in `Fin n → ZMod p` with `δ = (ε / K) ^ O_p(1)`. Let `A` and `B` be
subsets of `Fin n → ZMod p` with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1 / 2`, and let
`Γ ⊆ A ×ˢ B` have at least `(1 - (ε / K) ^ (C p * (66 + logb 2 p) + 5)) * N ^ 2` pairs, where `C p`
is the exponent of Fox and Lovász. If `#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and
`B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_subset_card_add_le_card_restrictedSumset_add_of_rpow
    {A B : Finset (Fin n → ZMod p)} {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ}
    {K ε : ℝ} (hA : #A = N) (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - (ε / K) ^ (ArithmeticTriangleRemovalInVectorSpaces.C p *
      (66 + Real.logb 2 p) + 5)) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N := by
  grw [rpow_le_delta ArithmeticRemoval.C_pos.le hK hε hε₁] at hΓcard
  exact exists_subset_card_add_le_card_restrictedSumset_add hA hB hK hε (by linarith) hΓ hΓcard hS

end VectorSpace

end AlmostAllBSG
