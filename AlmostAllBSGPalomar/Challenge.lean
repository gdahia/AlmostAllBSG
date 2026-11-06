/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# On an almost all version of the Balog–Szemerédi–Gowers theorem

Theorems 1.1 and 1.4 of Xuancheng Shao, *On an almost all version of the Balog–Szemerédi–Gowers
theorem*, [arXiv:1811.10707](https://arxiv.org/abs/1811.10707), Discrete Analysis 2019:12.
Theorem 1.1 is stated in an abelian group with the explicit modulus `delta`, defined through a fixed
multiple `ArithmeticRemoval.removalConst` of Mathlib's `triangleRemovalBound`, and in
`Fin n → ZMod p` with a modulus that is a power of `ε / K`. Its exponent is defined through the
exponent `C p` of the arithmetic removal lemma of Fox and Lovász, as in the formalization of their
paper. Theorem 1.4 says that in `ℤ` the modulus cannot be polynomial in `ε` and `K - 2`.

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

/-- The threshold of the arithmetic removal lemma in a set of small doubling. It is a fixed
multiple of the triangle removal bound. The numerals are natural numbers, so that the definition
contains no proofs. -/
noncomputable def ArithmeticRemoval.removalConst (K ε : ℝ) : ℝ :=
  SimpleGraph.triangleRemovalBound (ε / ((36 : ℕ) * (1 + K) ^ 2)) / (2 : ℕ)

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`. The numerals are natural numbers, so
that the definition contains no proofs. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) (ArithmeticRemoval.removalConst ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))

/-- The restricted sumset `A +_Γ B` of a set `Γ` of pairs: the sums `a + b` with `(a, b) ∈ Γ`. -/
def restrictedSumset {G : Type*} [AddCommGroup G] [DecidableEq G] (Γ : Finset (G × G)) :
    Finset G :=
  Γ.image fun x ↦ x.1 + x.2

/-- **Theorem 1.1** of Shao, the almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let
`Γ ⊆ A ×ˢ B` have at least `(1 - delta K ε) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_subset_card_add_le_card_restrictedSumset_add' {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {K ε : ℝ} (hA : #A = N)
    (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - delta K ε) * N ^ 2 ≤ #Γ) (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-- **Theorem 1.1** of Shao in `F_p^n` with `δ = (ε / K) ^ O_p(1)`. Let `A` and `B` be subsets of
`Fin n → ZMod p` with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1 / 2`, and let `Γ ⊆ A ×ˢ B` have at
least `(1 - (ε / K) ^ (C p * (66 + logb 2 p) + 5)) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow' {p : ℕ}
    [Fact p.Prime] {n : ℕ} {A B : Finset (Fin n → ZMod p)}
    {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ} {K ε : ℝ} (hA : #A = N)
    (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - (ε / K) ^ (ArithmeticTriangleRemovalInVectorSpaces.C p *
      (66 + Real.logb 2 p) + 5)) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  sorry

/-- **Theorem 1.4** of Shao. In Theorem 1.1 for `G = ℤ`, the modulus `δ` cannot depend
polynomially on `ε` and `K - 2`: there is an absolute `c > 0` such that if `K > 2`, `ε > 0`,
`D = min (K - 2) 1 / ε` is large enough, and for all `A` and `B` with `#A = #B = N` and all
`Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N` there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`, then `δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`. -/
theorem exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add' :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      (∀ (A B : Finset ℤ) (Γ : Finset (ℤ × ℤ)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
        (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
          ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
            #(A' + B') ≤ #(restrictedSumset Γ) + ε * N) →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2 / log (log (min (K - 2) 1 / ε)) ^ 2) :=
  sorry

end AlmostAllBSG
