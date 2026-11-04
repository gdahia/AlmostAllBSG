/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# On an almost all version of the Balog–Szemerédi–Gowers theorem

The results of Xuancheng Shao, *On an almost all version of the Balog–Szemerédi–Gowers theorem*,
[arXiv:1811.10707](https://arxiv.org/abs/1811.10707), Discrete Analysis 2019:12, except
Corollary 1.2 on sets with `#(A + A) ≤ 3 * #A - 4`.

* Theorem 1.1 in an abelian group, with the explicit modulus `delta`, which is defined through the
  threshold `ArithmeticRemoval.removalConst` of the arithmetic removal lemma, a fixed multiple of
  Mathlib's `triangleRemovalBound`. Theorem 1.1 is also stated as in the paper.
* The ingredients of its proof: the arithmetic removal lemma in a set of small doubling
  (Corollary 2.5), the cleanup lemma, Lemma 2.7 and Proposition 3.1.
* Theorem 1.1 in `F_p^n` with `δ = (ε / K) ^ O_p(1)`, and the ingredients of its proof:
  Proposition 2.2, Theorem 2.4 and Corollary 2.6. Theorem 2.4 is the arithmetic removal lemma of
  Fox and Lovász in `F_p^n` with the threshold `(ε / 3) ^ C p`, where `C p = 1 + 1 / c p`; it is
  stated as `ArithmeticRemoval.HasPolynomialRemoval p (C p)`, and its proof comes from the
  formalization of Fox and Lovász's paper. The definitions of `c` and `C` are those of that
  formalization.
* The counterexample in `ℤ` (Propositions 5.5 and 5.6) and Theorem 1.4: in `ℤ`, the modulus cannot
  be polynomial. The predicate `IsAlmostAllBSGModulus ℤ K ε δ` says that the conclusion of
  Theorem 1.1 holds with the constants `K`, `ε` and `δ`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real
open scoped Pointwise

namespace ArithmeticTriangleRemovalInVectorSpaces

/-- The exponent `c_p` of Kleinberg, Sawin and Speyer, defined by
`p ^ (1 - c_p) = ⨅ x ∈ (0, 1), x ^ (-(p - 1) / 3) * (1 + x + ⋯ + x ^ (p - 1))`. The numeral is a
natural number, so that the definition contains no proofs. -/
noncomputable def c (p : ℕ) : ℝ :=
  1 - Real.logb p
    (⨅ x : Set.Ioo (0 : ℝ) 1, (x : ℝ) ^ (-((p : ℝ) - 1) / (3 : ℕ)) * ∑ j ∈ range p, (x : ℝ) ^ j)

/-- The exponent `C_p = 1 + 1 / c_p` of the arithmetic triangle removal lemma of Fox and Lovász
in `Fin n → ZMod p`. -/
noncomputable def C (p : ℕ) : ℝ :=
  1 + 1 / c p

end ArithmeticTriangleRemovalInVectorSpaces

namespace AlmostAllBSG

namespace ArithmeticRemoval

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The threshold below which the number of solutions of `a + b = c` must lie in the arithmetic
removal lemma, `exists_subset_card_sdiff_le_forall_add_ne'`. It is a fixed multiple of the
triangle removal bound. The numerals are natural numbers, so that the definition contains no
proofs. -/
noncomputable def removalConst (K ε : ℝ) : ℝ :=
  SimpleGraph.triangleRemovalBound (ε / ((36 : ℕ) * (1 + K) ^ 2)) / (2 : ℕ)

/-- A finite set `X` is `(ε, δ)`-removable when, for all `A`, `B`, `C ⊆ X` such that `a + b = c` has
at most `δ * #X ^ 2` solutions with `a ∈ A`, `b ∈ B`, `c ∈ C`, one can remove at most `ε * #X`
elements from each of `A`, `B` and `C` so that no solution remains. -/
def IsRemovable (X : Finset G) (ε δ : ℝ) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ X, ∀ C ⊆ X, #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * #X ^ 2 →
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * #X ∧ #(B \ B') ≤ ε * #X ∧
      #(C \ C') ≤ ε * #X ∧ ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c

/-- The arithmetic removal lemma in the spaces `Fin m → ZMod p` with the polynomial threshold
`(ε / 3) ^ C`: for all `m` and `0 < ε ≤ 1`, the whole space `Fin m → ZMod p` is
`(ε, (ε / 3) ^ C)`-removable. Fox and Lovász proved it for `C = C_p` (Theorem 2.4 of Shao). The
numeral is a natural number, so that the definition contains no proofs. -/
def HasPolynomialRemoval (p : ℕ) [NeZero p] (C : ℝ) : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    IsRemovable (univ : Finset (Fin m → ZMod p)) ε ((ε / (3 : ℕ)) ^ C)

end ArithmeticRemoval

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`: the proportion of pairs whose sum may
lie outside `P` in `exists_subset_card_sdiff_le_card_add_le_of_card_le'`. The numerals are natural
numbers, so that the definition contains no proofs. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) (ArithmeticRemoval.removalConst ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The restricted sumset `A +_Γ B` of a set `Γ` of pairs: the sums `a + b` with `(a, b) ∈ Γ`. -/
def restrictedSumset (Γ : Finset (G × G)) : Finset G :=
  Γ.image fun x ↦ x.1 + x.2

/-- The removal threshold is positive. -/
theorem ArithmeticRemoval.removalConst_pos' {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    0 < ArithmeticRemoval.removalConst K ε :=
  sorry

/-- **Corollary 2.5** of Shao, the arithmetic removal lemma in a set of small doubling. Let `X` be
a finite subset of an abelian group with `#(X + X) ≤ K * #X`, and let `A`, `B`, `C ⊆ X`. If
`a + b = c` has at most `δ * #X ^ 2` solutions with `a ∈ A`, `b ∈ B`, `c ∈ C`, where
`0 ≤ δ ≤ removalConst K ε`, then one can remove at most `ε * #X` elements from each of `A`, `B`
and `C` so that no solution remains. -/
theorem ArithmeticRemoval.exists_subset_card_sdiff_le_forall_add_ne' {X A B C : Finset G}
    {K ε δ : ℝ} (hA : A ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hK : 0 ≤ K) (hXX : #(X + X) ≤ K * #X)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ ArithmeticRemoval.removalConst K ε)
    (hsol : #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * #X ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * #X ∧ #(B \ B') ≤ ε * #X ∧ #(C \ C') ≤ ε * #X ∧
      ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c :=
  sorry

/-- **The cleanup lemma.** If all but a `δ` proportion of the pairs of `X ×ˢ Y` have their sum in
`P`, and if `#(X + Y)` is at most `D * min #X #Y`, then removing a `ρ`-fraction of `min #X #Y`
elements from `X` and from `Y` leaves a pair whose whole sumset exceeds `P` by at most
`ρ * min #X #Y` elements. -/
theorem Cleanup.exists_subset_card_sdiff_le_card_add_le' {X Y P : Finset G} (hX : X.Nonempty)
    (hY : Y.Nonempty) {D ρ δ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hS : #(X + Y) ≤ D * min (#X : ℝ) #Y)
    (hδ' : δ ≤ ArithmeticRemoval.removalConst (16 * D ^ 7) (ρ / D))
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y, #(X \ X₀) ≤ ρ * min (#X : ℝ) #Y ∧ #(Y \ Y₀) ≤ ρ * min (#X : ℝ) #Y ∧
      #(X₀ + Y₀) ≤ #P + ρ * min (#X : ℝ) #Y :=
  sorry

/-- The modulus is positive. -/
theorem delta_pos' {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) : 0 < delta L η :=
  sorry

/-- **The almost-all Balog–Szemerédi–Gowers theorem** for sets of unequal sizes. Let `X` and `Y`
be finite nonempty subsets of an abelian group, let `L ≥ 1` and `0 < η ≤ 1`, and let `P` be a
finite set with `#P ≤ L * min #X #Y`. If at most `delta L η * #X * #Y` pairs of `X ×ˢ Y` have
their sum outside `P`, then one can remove at most `η * #X` elements from `X` and at most `η * #Y`
elements from `Y` so that the sumset of the remaining sets has at most `#P + η * min #X #Y`
elements. -/
theorem exists_subset_card_sdiff_le_card_add_le_of_card_le' {X Y P : Finset G} {L η : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y :=
  sorry

/-- **Theorem 1.1** of Shao, the almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let
`Γ ⊆ A ×ˢ B` have at least `(1 - delta K ε) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_subset_card_add_le_card_restrictedSumset_add' {A B : Finset G}
    {Γ : Finset (G × G)} {N : ℕ} {K ε : ℝ} (hA : #A = N) (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - delta K ε) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-- **Theorem 1.1** of Shao, as stated in the paper. For all `K ≥ 1` and `ε > 0` there is `δ > 0`
such that, for all subsets `A` and `B` of an abelian group with `#A = #B = N` and every
`Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N`, there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each and
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_forall_exists_subset_card_add_le_card_restrictedSumset_add' {K ε : ℝ} (hK : 1 ≤ K)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (A B : Finset G) (Γ : Finset (G × G)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
      (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
        ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
          #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-- **Lemma 2.7** of Shao, a weak almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `0 < δ < 1 / 4`, and let `Γ ⊆ A ×ˢ B` have at
least `(1 - δ) * N ^ 2` pairs, with `#(restrictedSumset Γ) ≤ K * N`. Then there are `A' ⊆ A` and
`B' ⊆ B` with at least `(1 - √δ) * N` elements each and
`#(A' + B') ≤ K ^ 3 * N / (1 - 2 * √δ) ^ 2`. -/
theorem exists_subset_card_add_le_pow_three_mul_div' {A B : Finset G} {Γ : Finset (G × G)}
    {N : ℕ} {K δ : ℝ} (hA : #A = N) (hB : #B = N) (hδ : 0 < δ) (hδ₄ : δ < 1 / 4)
    (hΓ : Γ ⊆ A ×ˢ B) (hΓcard : (1 - δ) * N ^ 2 ≤ #Γ) (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - √δ) * N ≤ #A' ∧ (1 - √δ) * N ≤ #B' ∧
      #(A' + B') ≤ K ^ 3 * N / (1 - 2 * √δ) ^ 2 :=
  sorry

/-- **Proposition 3.1** of Shao: the almost-all Balog–Szemerédi–Gowers property relative to `A`
and `B` is equivalent to the arithmetic removal property relative to them. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, and let `ε` and `δ` be real numbers. The following
are equivalent.
1. For every `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs there are `A' ⊆ A`, `B' ⊆ B` and
  `S ⊆ A + B` with `#A', #B' ≥ (1 - ε) * N` and `#S ≤ ε * N` such that
  `A' + B' ⊆ restrictedSumset Γ ∪ S`.
2. For every set `C`, if `a + b = c` has at most `δ * N ^ 2` solutions with `a ∈ A`, `b ∈ B` and
  `c ∈ C`, then one can remove at most `ε * N` elements from each of `A`, `B` and `C` so that no
  solution remains. -/
theorem almostAllBSG_iff_removal' {A B : Finset G} {N : ℕ} {ε δ : ℝ} (hA : #A = N)
    (hB : #B = N) :
    (∀ Γ ⊆ A ×ˢ B, (1 - δ) * N ^ 2 ≤ #Γ → ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ S ⊆ A + B,
      (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧ #S ≤ ε * N ∧
        A' + B' ⊆ restrictedSumset Γ ∪ S) ↔
    (∀ C : Finset G, #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * N ^ 2 →
      ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * N ∧ #(B \ B') ≤ ε * N ∧
        #(C \ C') ≤ ε * N ∧ ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c) :=
  sorry

end AddCommGroup

/-! ### Vector spaces over `ZMod p` -/

namespace VectorSpace

/-- The polynomial almost-all Balog–Szemerédi–Gowers modulus in `F_p^n`, given the arithmetic
removal lemma with exponent `C`. The numerals are natural numbers, so that the definition contains
no proofs. -/
noncomputable def delta (p : ℕ) (C L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) ((η / ((48 : ℕ) * p * L ^ 3 * ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7) ^ 3)) ^ C /
    (4 : ℕ))

end VectorSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- **Proposition 2.2** of Shao. Let `X` be a nonempty subset of `Fin n → ZMod p` with
`#(X + X) ≤ K * #X`. Then for some `m` there is a linear map `f` to `Fin m → ZMod p` that is a
Freiman isomorphism of order `2` from `X` onto its image, with `p ^ m ≤ p * K ^ 4 * #X`. -/
theorem exists_isAddFreimanIso_card_le' {X : Finset (Fin n → ZMod p)} (hX : X.Nonempty) {K : ℝ}
    (hXX : #(X + X) ≤ K * #X) :
    ∃ m, ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p),
      IsAddFreimanIso 2 (X : Set (Fin n → ZMod p)) (X.image f : Set (Fin m → ZMod p)) f ∧
        (p : ℝ) ^ m ≤ p * K ^ 4 * #X :=
  sorry

/-- **Theorem 2.4** of Shao, the arithmetic removal lemma of Fox and Lovász: for all `m` and
`0 < ε ≤ 1`, the whole space `Fin m → ZMod p` is `(ε, (ε / 3) ^ C p)`-removable, where
`C p = 1 + 1 / c p`. -/
theorem ArithmeticRemoval.hasPolynomialRemoval_C' :
    ArithmeticRemoval.HasPolynomialRemoval p (ArithmeticTriangleRemovalInVectorSpaces.C p) :=
  sorry

/-- **Corollary 2.6** of Shao for any exponent `C`. If the arithmetic removal lemma holds in the
spaces `Fin m → ZMod p` with threshold `(ε / 3) ^ C`, then every subset `X` of `Fin n → ZMod p`
with `#(X + X) ≤ K * #X`, where `K ≥ 1`, is `(ε, (ε / (6 * p * K ^ 3)) ^ C)`-removable for
`0 < ε ≤ 1`. -/
theorem ArithmeticRemoval.isRemovable_of_hasPolynomialRemoval' {C : ℝ}
    (hrem : ArithmeticRemoval.HasPolynomialRemoval p C) {X : Finset (Fin n → ZMod p)} {K ε : ℝ}
    (hK : 1 ≤ K) (hXX : #(X + X) ≤ K * #X) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ArithmeticRemoval.IsRemovable X ε ((ε / (6 * p * K ^ 3)) ^ C) :=
  sorry

/-- **Corollary 2.6** of Shao. Every subset `X` of `Fin n → ZMod p` with `#(X + X) ≤ K * #X`,
where `K ≥ 1`, is `(ε, (ε / (6 * p * K ^ 3)) ^ C p)`-removable for `0 < ε ≤ 1`. -/
theorem ArithmeticRemoval.isRemovable_rpow_C' {X : Finset (Fin n → ZMod p)} {K ε : ℝ}
    (hK : 1 ≤ K) (hXX : #(X + X) ≤ K * #X) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ArithmeticRemoval.IsRemovable X ε
      ((ε / (6 * p * K ^ 3)) ^ ArithmeticTriangleRemovalInVectorSpaces.C p) :=
  sorry

/-- **Theorem 1.1** of Shao in `F_p^n`. Let `A` and `B` be subsets of `Fin n → ZMod p` with
`#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let `Γ ⊆ A ×ˢ B` have at least
`(1 - VectorSpace.delta p (C p) K ε) * N ^ 2` pairs. If `#(restrictedSumset Γ) ≤ K * N`, then
there are `A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add'
    {A B : Finset (Fin n → ZMod p)} {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ}
    {K ε : ℝ} (hA : #A = N) (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - VectorSpace.delta p (ArithmeticTriangleRemovalInVectorSpaces.C p) K ε) *
      N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-- **Theorem 1.1** of Shao in `F_p^n` with `δ = (ε / K) ^ O_p(1)`. Let `A` and `B` be subsets of
`Fin n → ZMod p` with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1 / 2`, and let `Γ ⊆ A ×ˢ B` have at
least `(1 - (ε / K) ^ (C p * (66 + logb 2 p) + 5)) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow'
    {A B : Finset (Fin n → ZMod p)} {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ}
    {K ε : ℝ} (hA : #A = N) (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - (ε / K) ^ (ArithmeticTriangleRemovalInVectorSpaces.C p *
      (66 + Real.logb 2 p) + 5)) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-! ### The integers -/

/-- The conclusion of **Theorem 1.1** of Shao holds in `G` with the constants `K`, `ε` and `δ`: for
all `A` and `B` with `#A = #B = N` and all `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and
`#(restrictedSumset Γ) ≤ K * N`, there are `A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N`
elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
def IsAlmostAllBSGModulus (G : Type*) [AddCommGroup G] [DecidableEq G] (K ε δ : ℝ) : Prop :=
  ∀ ⦃A B : Finset G⦄ ⦃Γ : Finset (G × G)⦄ ⦃N : ℕ⦄, #A = N → #B = N → Γ ⊆ A ×ˢ B →
    (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
      ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
        #(A' + B') ≤ #(restrictedSumset Γ) + ε * N

/-- **The counterexample** of Propositions 5.5 and 5.6 of Shao. For every large `d` and
`0 < ν ≤ 1` there are `A ⊆ ℤ` and `Γ ⊆ A ×ˢ A` with at least `(1 - 2 ^ (-d ^ 2 / 4)) * #A ^ 2`
pairs and `#(restrictedSumset Γ) ≤ (2 + ν) * #A`, such that every `A', B' ⊆ A` with at least
`(1 - ε) * #A` elements each, where `ε = ν / d ^ (10 * d)`, have
`#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
theorem exists_counterexample' :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - (2 : ℝ) ^ (-((d : ℝ) ^ 2 / 4))) * #A ^ 2 ≤ #Γ ∧
        #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
          ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ν / d ^ (10 * d)) * #A ≤ #A' →
            (1 - ν / d ^ (10 * d)) * #A ≤ #B' →
              #(restrictedSumset Γ) + ν / d ^ (10 * d) * #A < #(A' + B') :=
  sorry

/-- **Theorem 1.4** of Shao. In Theorem 1.1 for `G = ℤ`, the modulus `δ` cannot depend
polynomially on `ε` and `K - 2`: there is an absolute `c > 0` such that if `δ` works in Theorem 1.1
for `K > 2` and `ε > 0`, and `D = min (K - 2) 1 / ε` is large enough, then
`δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`. -/
theorem exists_forall_le_exp_of_isAlmostAllBSGModulus' :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      IsAlmostAllBSGModulus ℤ K ε δ →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2 / log (log (min (K - 2) 1 / ε)) ^ 2) :=
  sorry

end AlmostAllBSG
