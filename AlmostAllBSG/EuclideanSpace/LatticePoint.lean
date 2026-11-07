/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.EuclideanSpace.Volume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counting lattice points by volume

The points `z : Fin d → ℤ` of the integer lattice sit in `EuclideanSpace ℝ (Fin d)` through
`AlmostAllBSG.toE`. The unit cubes `z + [0, 1) ^ d` tile the space, have volume `1`, and have
diameter `√d`. Hence a set `K` whose points all lie within `√d` of a point of a finite set `S` of
lattice points has volume at most `#S`, and a set `K` containing the `√d`-neighborhoods of all the
points of `S` has volume at least `#S`.

## Main definitions

* `AlmostAllBSG.toE`: the integer lattice inside `EuclideanSpace ℝ (Fin d)`.

## Main statements

* `AlmostAllBSG.inner_toE_toE`: `toE` turns the dot product into the inner product.
* `AlmostAllBSG.volume_le_card`: a set covered by the `√d`-neighborhoods of `S` has volume at most
  `#S`.
* `AlmostAllBSG.card_le_volume`: a set containing the `√d`-neighborhoods of `S` has volume at least
  `#S`.
* `AlmostAllBSG.card_filter_dist_le_le`: at most `(2 * r + 1) ^ d` lattice points lie within `r` of
  a lattice point.
* `AlmostAllBSG.card_filter_dist_le_le_mul_unitBallVolume`: at most
  `(r + √d) ^ d * unitBallVolume d` lattice points lie within `r` of a lattice point.
-/

@[expose] public section

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

namespace AlmostAllBSG

variable {d : ℕ}

/-- The integer lattice point `z` as a point of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toE (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

/-- The coordinates of `toE z` are those of `z`. -/
@[simp]
lemma toE_apply (z : Fin d → ℤ) (i : Fin d) : toE z i = z i := rfl

/-- `toE` is additive. -/
@[simp]
lemma toE_add (z w : Fin d → ℤ) : toE (z + w) = toE z + toE w := by
  ext i
  simp

/-- `toE` commutes with subtraction. -/
@[simp]
lemma toE_sub (z w : Fin d → ℤ) : toE (z - w) = toE z - toE w := by
  ext i
  simp

/-- `toE` commutes with negation. -/
@[simp]
lemma toE_neg (z : Fin d → ℤ) : toE (-z) = -toE z := by
  ext i
  simp

/-- `toE` maps `0` to `0`. -/
@[simp]
lemma toE_zero : toE (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

/-- `toE` commutes with scalar multiplication by integers. -/
lemma toE_zsmul (n : ℤ) (z : Fin d → ℤ) : toE (n • z) = (n : ℝ) • toE z := by
  ext i
  simp

/-- `toE` is injective. -/
lemma toE_injective : Function.Injective (toE (d := d)) := by
  intro z w h
  ext i
  simpa using congrArg (· i) h

/-- The inner product of `toE z` and `toE w` is the dot product of `z` and `w`. -/
lemma inner_toE_toE (z w : Fin d → ℤ) : ⟪toE z, toE w⟫ = ((z ⬝ᵥ w : ℤ) : ℝ) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The squared norm of `toE z` is the sum of the squares of the coordinates of `z`. -/
lemma norm_toE_sq (z : Fin d → ℤ) : ‖toE z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The half-open unit cube `z + [0, 1) ^ d` with lower corner at the lattice point `z`. -/
def cube (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i ↦ Set.Ico (z i : ℝ) (z i + 1)

/-- A point lies in `cube z` when each of its coordinates lies in `[z i, z i + 1)`. -/
lemma mem_cube {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cube z ↔ ∀ i, z i ≤ x i ∧ x i < z i + 1 := by
  simp [cube]

/-- The cube `cube z` is measurable. -/
lemma measurableSet_cube (z : Fin d → ℤ) : MeasurableSet (cube z) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp _).measurable

/-- The cube `cube z` has volume `1`. -/
lemma volume_cube (z : Fin d → ℤ) : volume (cube z) = 1 := by
  rw [cube, (PiLp.volume_preserving_ofLp _).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- Every point `x` lies in the cube of the lattice point `fun i ↦ ⌊x i⌋`. -/
lemma mem_cube_floor (x : EuclideanSpace ℝ (Fin d)) : x ∈ cube fun i ↦ ⌊x i⌋ := by
  simp [mem_cube, Int.floor_le, Int.lt_floor_add_one]

/-- The only cube containing `x` is the cube of the lattice point `fun i ↦ ⌊x i⌋`. -/
lemma eq_floor_of_mem_cube {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube z) :
    z = fun i ↦ ⌊x i⌋ := by
  ext i
  exact (Int.floor_eq_iff.2 (mem_cube.1 hx i)).symm

/-- The cubes of distinct lattice points are disjoint. -/
lemma pairwiseDisjoint_cube (s : Set (Fin d → ℤ)) : s.PairwiseDisjoint cube := by
  intro z _ w _ hzw
  rw [Function.onFun_apply, Set.disjoint_left]
  intro x hz hw
  rw [eq_floor_of_mem_cube hz, eq_floor_of_mem_cube hw] at hzw
  exact hzw rfl

/-- Every point of `cube z` lies within `√d` of `toE z`. -/
lemma dist_toE_le_of_mem_cube {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube z) :
    dist x (toE z) ≤ √d := by
  rw [EuclideanSpace.dist_eq]
  gcongr
  grw [sum_le_card_nsmul _ _ 1]
  · simp
  · intro i _
    rw [toE_apply, Real.dist_eq, sq_le_one_iff_abs_le_one, abs_le]
    grind [mem_cube]

/-- **Counting by volume, upper bound for the volume.** If every point of `K` lies within `√d` of
the lattice points of `S` only, in the sense that every lattice point within `√d` of a point of `K`
belongs to `S`, then `K` has volume at most `#S`. -/
lemma volume_le_card {S : Finset (Fin d → ℤ)} {K : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x ∈ K, ∀ z : Fin d → ℤ, dist x (toE z) ≤ √d → z ∈ S) :
    volume K ≤ #S := by
  have hK : K ⊆ ⋃ z ∈ S, cube z := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨_, h x hx _ (dist_toE_le_of_mem_cube (mem_cube_floor x)), mem_cube_floor x⟩
  grw [hK, measure_biUnion_finset_le]
  simp [volume_cube]

/-- **Counting by volume, lower bound for the volume.** If `K` contains the closed `√d`-neighborhood
of every lattice point of `S`, then `K` has volume at least `#S`. -/
lemma card_le_volume {S : Finset (Fin d → ℤ)} {K : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ z ∈ S, ∀ x, dist x (toE z) ≤ √d → x ∈ K) :
    #S ≤ volume K := by
  have hS : ⋃ z ∈ S, cube z ⊆ K := by
    simp only [Set.iUnion_subset_iff]
    intro z hz x hx
    exact h z hz x (dist_toE_le_of_mem_cube hx)
  grw [← hS, measure_biUnion_finset (pairwiseDisjoint_cube _) fun z _ ↦ measurableSet_cube z]
  simp [volume_cube]

/-- At most `(2 * r + 1) ^ d` lattice points lie within distance `r ≥ 0` of a lattice point `y`. -/
lemma card_filter_dist_le_le (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    #{z ∈ S | dist (toE z) (toE y) ≤ r} ≤ (2 * r + 1) ^ d := by
  have hsub : {z ∈ S | dist (toE z) (toE y) ≤ r} ⊆
      Fintype.piFinset fun i ↦ Icc (y i - ⌊r⌋₊) (y i + ⌊r⌋₊) := by
    intro z hz
    obtain ⟨-, hz⟩ := mem_filter.1 hz
    simp only [Fintype.mem_piFinset, mem_Icc, Int.natCast_floor_eq_floor hr]
    intro i
    have h := PiLp.dist_apply_le (toE z) (toE y) i
    grw [hz, toE_apply, toE_apply, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.le_floor]
      at h
    grind [abs_le]
  have hcard (i : Fin d) : #(Icc (y i - ⌊r⌋₊) (y i + ⌊r⌋₊)) = 2 * ⌊r⌋₊ + 1 := by
    rw [Int.card_Icc]
    grind
  grw [card_le_card hsub]
  simp only [Fintype.card_piFinset, hcard, prod_const, card_univ, Fintype.card_fin]
  push_cast
  grw [Nat.floor_le hr]

/-- At most `(r + √d) ^ d * unitBallVolume d` lattice points lie within distance `r ≥ 0` of a
lattice point `y`: their `√d`-neighborhoods lie in the ball of radius `r + √d` around `toE y`. -/
lemma card_filter_dist_le_le_mul_unitBallVolume (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) {r : ℝ}
    (hr : 0 ≤ r) :
    #{z ∈ S | dist (toE z) (toE y) ≤ r} ≤ (r + √d) ^ d * unitBallVolume d := by
  have h := card_le_volume (S := {z ∈ S | dist (toE z) (toE y) ≤ r})
    (K := closedBall (toE y) (r + √d)) ?_
  · have hV := unitBallVolume_pos d
    rwa [volume_closedBall_eq _ (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  intro z hz x hx
  obtain ⟨-, hz⟩ := mem_filter.1 hz
  rw [mem_closedBall]
  linarith [dist_triangle x (toE z) (toE y)]

end AlmostAllBSG
