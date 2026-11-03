/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Dense Freiman models of sets of small doubling in `F_p^n`

A uniformly random linear map `(Fin n → ZMod p) → (Fin m → ZMod p)` sends a fixed nonzero vector to
`0` with probability `p ^ (-m)`. Hence a set `S` of fewer than `p ^ m` nonzero vectors avoids the
kernel of some linear map to `Fin m → ZMod p`. Applied to `S = (2 • X - 2 • X) \ {0}` with the
Plünnecke–Ruzsa bound `#(2 • X - 2 • X) ≤ K ^ 4 * #X`, this gives a Freiman isomorphism of order
`2` from a set `X` with `#(X + X) ≤ K * #X` onto a subset of `Fin m → ZMod p` of density at least
`1 / (p * K ^ 4)`. This is Proposition 2.2 of Shao, after Sisask and Ruzsa's embedding lemma.

## Main statements

* `AlmostAllBSG.exists_linearMap_forall_ne_zero`: a set of fewer than `p ^ m` nonzero vectors avoids
  the kernel of some linear map to `Fin m → ZMod p`.
* `AlmostAllBSG.exists_isAddFreimanIso_card_le`: Proposition 2.2 of Shao.
-/

@[expose] public section

open Finset Matrix
open scoped Pointwise

namespace AlmostAllBSG

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Finset G} {K : ℝ}

/-- A nonempty set with `#(X + X) ≤ K * #X` has `K ≥ 1`. -/
lemma one_le_of_card_add_le (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) : 1 ≤ K := by
  have hX' : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  have hXX' : (#X : ℝ) ≤ #(X + X) := by exact_mod_cast card_le_card_add_left hX
  nlinarith

/-- The **Plünnecke–Ruzsa inequality** with a real doubling constant: a nonempty set with
`#(X + X) ≤ K * #X` has `#(m • X - n • X) ≤ K ^ (m + n) * #X`. -/
lemma card_nsmul_sub_nsmul_le (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) (m n : ℕ) :
    #(m • X - n • X) ≤ K ^ (m + n) * #X := by
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X m n)
  push_cast at h
  grw [h, div_le_iff₀ (by exact_mod_cast hX.card_pos) |>.2 hXX]

variable {H F : Type*} [AddCommGroup H] [DecidableEq H] [FunLike F G H] [AddMonoidHomClass F G H]

/-- An additive homomorphism whose kernel meets `X + X - X - X` only in `0` is a Freiman isomorphism
of order `2` from `X` onto its image. -/
lemma isAddFreimanIso_two_of_forall_map_eq_zero (f : F)
    (hf : ∀ x ∈ X + X - X - X, f x = 0 → x = 0) :
    IsAddFreimanIso 2 (X : Set G) (X.image f : Set H) f where
  bijOn := by
    rw [coe_image]
    refine Set.InjOn.bijOn_image ?_
    intro x hx y hy hxy
    have := hf (x + x - y - x) (sub_mem_sub (sub_mem_sub (add_mem_add hx hx) hy) hx)
      (by simp [hxy])
    grind
  map_sum_eq_map_sum s t hs ht hs₂ ht₂ := by
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hs₂
    obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.1 ht₂
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    refine ⟨?_, fun h ↦ by rw [← map_add, h, map_add]⟩
    intro h
    have := hf (a + b - c - d) (sub_mem_sub (sub_mem_sub (add_mem_add (hs (by simp))
      (hs (by simp))) (ht (by simp))) (ht (by simp))) (by simp [h])
    grind

end AddCommGroup

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

/-- Multiplication by a nonzero vector `v` is a surjective additive map from matrices to vectors:
the matrix `vecMulVec w (Pi.single j (v j)⁻¹)` sends `v` to `w` when `v j ≠ 0`. -/
private lemma mulVec_addMonoidHomLeft_surjective {v : Fin n → ZMod p} (hv : v ≠ 0) :
    Function.Surjective (mulVec.addMonoidHomLeft (m := Fin m) v) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using hv
  intro w
  refine ⟨vecMulVec w (Pi.single j (v j)⁻¹), ?_⟩
  ext i
  simp [vecMulVec_mulVec, single_dotProduct, hj]

/-- The matrices that vanish at a fixed nonzero vector are a proportion `p ^ (-m)` of all
matrices. -/
private lemma card_filter_mulVec_eq_zero_mul {v : Fin n → ZMod p} (hv : v ≠ 0) :
    #{M : Matrix (Fin m) (Fin n) (ZMod p) | M *ᵥ v = 0} * p ^ m =
      Fintype.card (Matrix (Fin m) (Fin n) (ZMod p)) := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, funext_iff] using
    AddSubgroup.card_ker_mul_card_of_surjective (mulVec_addMonoidHomLeft_surjective (m := m) hv)

/-- A set `S` of fewer than `p ^ m` nonzero vectors of `Fin n → ZMod p` avoids the kernel of some
linear map `(Fin n → ZMod p) → (Fin m → ZMod p)`. The proof counts the linear maps that vanish at a
fixed nonzero vector: they are a proportion `p ^ (-m)` of all of them. -/
theorem exists_linearMap_forall_ne_zero {S : Finset (Fin n → ZMod p)} (h0 : 0 ∉ S)
    (hS : #S < p ^ m) :
    ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p), ∀ s ∈ S, f s ≠ 0 := by
  suffices ∃ M : Matrix (Fin m) (Fin n) (ZMod p), ∀ s ∈ S, M *ᵥ s ≠ 0 by
    obtain ⟨M, hM⟩ := this
    exact ⟨M.toLin', by simpa using hM⟩
  by_contra! h
  have hsub : (univ : Finset (Matrix (Fin m) (Fin n) (ZMod p))) ⊆
      S.biUnion fun s ↦ {M | M *ᵥ s = 0} := by
    intro M _
    simpa using h M
  have hcard := Nat.mul_le_mul_right (p ^ m) ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul, sum_const_nat fun s hs ↦ card_filter_mulVec_eq_zero_mul (ne_of_mem_of_not_mem hs h0),
    card_univ] at hcard
  grind [Nat.mul_lt_mul_of_pos_right hS (Fintype.card_pos (α := Matrix (Fin m) (Fin n) (ZMod p)))]

/-- **Proposition 2.2** of Shao. Let `X` be a nonempty subset of `Fin n → ZMod p` with
`#(X + X) ≤ K * #X`. Then for some `m` there is a linear map `f` to `Fin m → ZMod p` that is a
Freiman isomorphism of order `2` from `X` onto its image, with `p ^ m ≤ p * K ^ 4 * #X`. -/
theorem exists_isAddFreimanIso_card_le {X : Finset (Fin n → ZMod p)} (hX : X.Nonempty) {K : ℝ}
    (hXX : #(X + X) ≤ K * #X) :
    ∃ m, ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p),
      IsAddFreimanIso 2 (X : Set (Fin n → ZMod p)) (X.image f : Set (Fin m → ZMod p)) f ∧
        (p : ℝ) ^ m ≤ p * K ^ 4 * #X := by
  have hS : #(X + X - X - X) ≤ K ^ 4 * #X := by
    simpa [two_nsmul, sub_sub] using card_nsmul_sub_nsmul_le hX hXX 2 2
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_of_card_add_le hX hXX)) (Nat.one_le_cast.2 hX.card_pos))
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hS' : #((X + X - X - X).erase 0) < p ^ (k + 1) := by
    exact_mod_cast ((Nat.cast_le.2 card_erase_le).trans hS).trans_lt hk'
  obtain ⟨f, hf⟩ := exists_linearMap_forall_ne_zero (notMem_erase 0 (X + X - X - X)) hS'
  refine ⟨k + 1, f, isAddFreimanIso_two_of_forall_map_eq_zero f ?_, ?_⟩
  · intro x hx hfx
    by_contra h
    exact hf x (mem_erase.2 ⟨h, hx⟩) hfx
  · rw [pow_succ', mul_assoc]
    grw [hk]

end AlmostAllBSG
