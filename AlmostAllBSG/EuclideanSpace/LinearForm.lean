/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.EuclideanSpace.LatticePoint

/-!
# A linear form that is injective on a large ball

For `d ≥ 3` and `M` large, there is `c : Fin d → ℤ` with `‖toE c‖` of order
`2 ^ O(d) * unitBallVolume d * M ^ (d - 1)` such that `c ⬝ᵥ w ≠ 0` for every nonzero lattice
point `w` with `‖toE w‖ ≤ 4 * M`. So `z ↦ c ⬝ᵥ z` is injective on the lattice points of the ball
of radius `2 * M`, and it is a Freiman isomorphism of order `2` on the lattice points of the ball
of radius `M`.

The proof is an averaging argument over the box `{1, …, X} ^ d`. If `c ⬝ᵥ w = 0` for a nonzero
`w`, then also `c ⬝ᵥ w' = 0` for a primitive vector `w'` no longer than `w`, one with
`l ⬝ᵥ w' = 1` for some `l`. For a primitive `w` whose largest coordinate is `m` in absolute value,
at most `4 * X ^ (d - 1) / m ≤ 4 * √d * X ^ (d - 1) / ‖toE w‖` points `c` of the box satisfy
`c ⬝ᵥ w = 0`. A dyadic decomposition and the count of lattice points in balls bound the sum of
`1 / ‖toE w‖` over the nonzero `w` with `‖toE w‖ ≤ R` by a multiple of
`unitBallVolume d * R ^ (d - 1)`. For `X` a large enough multiple of this sum, fewer than `X ^ d`
points of the box are bad.

## Main statements

* `AlmostAllBSG.exists_forall_exists_dotProduct_ne_zero`: the linear form.
-/

@[expose] public section

open Finset Filter

namespace AlmostAllBSG

variable {d : ℕ}

/-! ### Boxes and balls of lattice points -/

/-- The box `{1, …, X} ^ d` of lattice points. -/
private def latticeBox (X : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Icc 1 (X : ℤ)

/-- The nonzero lattice points `w` with `‖toE w‖ ≤ R`. -/
private noncomputable def latticeBall (R : ℕ) : Finset (Fin d → ℤ) :=
  {w ∈ Fintype.piFinset fun _ ↦ Icc (-(R : ℤ)) R | w ≠ 0 ∧ ‖toE w‖ ≤ R}

/-- Every coordinate of `w` is at most `‖toE w‖` in absolute value. -/
private lemma abs_cast_le_norm_toE (w : Fin d → ℤ) (i : Fin d) : |(w i : ℝ)| ≤ ‖toE w‖ := by
  simpa using PiLp.norm_apply_le (toE w) i

/-- A nonzero lattice point has norm at least `1`. -/
private lemma one_le_norm_toE {w : Fin d → ℤ} (hw : w ≠ 0) : 1 ≤ ‖toE w‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  grw [← abs_cast_le_norm_toE w i]
  exact_mod_cast Int.one_le_abs hi

/-- If every coordinate of `z` is at most `a` in absolute value, then `‖toE z‖ ≤ √d * a`. -/
private lemma norm_toE_le_sqrt_mul {z : Fin d → ℤ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |(z i : ℝ)| ≤ a) : ‖toE z‖ ≤ √d * a := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [norm_toE_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  grw [sum_le_card_nsmul univ _ (a ^ 2)]
  · simp
  · intro i _
    rw [← sq_abs]
    gcongr
    exact h i

/-- A lattice point lies in `latticeBall R` when it is nonzero and has norm at most `R`. -/
private lemma mem_latticeBall {R : ℕ} {w : Fin d → ℤ} :
    w ∈ latticeBall R ↔ w ≠ 0 ∧ ‖toE w‖ ≤ R := by
  rw [latticeBall, mem_filter, and_iff_right_iff_imp]
  rintro ⟨-, h⟩
  simp only [Fintype.mem_piFinset, mem_Icc, ← abs_le]
  intro i
  exact_mod_cast (abs_cast_le_norm_toE w i).trans h

/-- The box `latticeBox X` has `X ^ d` points. -/
private lemma card_latticeBox (X : ℕ) : #(latticeBox (d := d) X) = X ^ d := by
  simp [latticeBox, Fintype.card_piFinset]

/-- The points of `latticeBox X` have norm at most `√d * X`. -/
private lemma norm_toE_le_of_mem_latticeBox {X : ℕ} {c : Fin d → ℤ} (hc : c ∈ latticeBox X) :
    ‖toE c‖ ≤ √d * X := by
  apply norm_toE_le_sqrt_mul (Nat.cast_nonneg X)
  intro i
  obtain ⟨h₁, h₂⟩ := mem_Icc.1 (Fintype.mem_piFinset.1 hc i)
  rw [abs_le]
  norm_cast
  grind

/-! ### Reduction to primitive vectors -/

/-- A nonzero `w` is a multiple `g • w'`, with `g ≠ 0`, of a primitive vector `w'`, that is one
with `l ⬝ᵥ w' = 1` for some `l`. -/
private lemma exists_eq_smul_dotProduct_eq_one {w : Fin d → ℤ} (hw : w ≠ 0) :
    ∃ g : ℤ, g ≠ 0 ∧ ∃ w' l : Fin d → ℤ, w = g • w' ∧ l ⬝ᵥ w' = 1 := by
  set I := Ideal.span (Set.range w)
  set g := Submodule.IsPrincipal.generator I
  have hdvd (j : Fin d) : g ∣ w j :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (Submodule.IsPrincipal.generator_mem I)
  have hg : g ≠ 0 := by
    intro hg
    apply hw
    ext j
    exact zero_dvd_iff.1 (hg ▸ hdvd j)
  have hw' : w = g • fun j ↦ w j / g := by
    ext j
    simp [Int.mul_ediv_cancel' (hdvd j)]
  refine ⟨g, hg, fun j ↦ w j / g, l, hw', ?_⟩
  apply mul_left_cancel₀ hg
  rw [mul_one, ← smul_eq_mul, ← dotProduct_smul, ← hw']
  simpa [dotProduct] using hl

/-- If `c ⬝ᵥ w = 0` for a nonzero `w`, then `c ⬝ᵥ w' = 0` for a primitive vector `w'` with
`‖toE w'‖ ≤ ‖toE w‖`. -/
private lemma exists_dotProduct_eq_one_of_dotProduct_eq_zero {c w : Fin d → ℤ} (hw : w ≠ 0)
    (hc : c ⬝ᵥ w = 0) :
    ∃ w' l : Fin d → ℤ, l ⬝ᵥ w' = 1 ∧ ‖toE w'‖ ≤ ‖toE w‖ ∧ c ⬝ᵥ w' = 0 := by
  obtain ⟨g, hg, w', l, rfl, hl⟩ := exists_eq_smul_dotProduct_eq_one hw
  refine ⟨w', l, hl, ?_, ?_⟩
  · rw [toE_zsmul, norm_smul, Real.norm_eq_abs, ← Int.cast_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hg)
  · rw [dotProduct_smul, smul_eq_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_left hg

/-! ### The points of the box orthogonal to one primitive vector -/

/-- The lattice point obtained from `c` by adding `r * l j % m` to each coordinate `c j`, and then
setting the `i`-th coordinate to `0`. -/
private def shift (l : Fin d → ℤ) (m : ℕ) (i : Fin d) (r : ℕ) (c : Fin d → ℤ) : Fin d → ℤ :=
  Function.update (fun j ↦ c j + r * l j % m) i 0

/-- If `l ⬝ᵥ w = 1` and `c ⬝ᵥ w = 0`, then `shift l |w i| i r c ⬝ᵥ w` is congruent to `r`
modulo `|w i|`. -/
private lemma cast_shift_dotProduct {l w c : Fin d → ℤ} (hl : l ⬝ᵥ w = 1) (hc : c ⬝ᵥ w = 0)
    (i : Fin d) (r : ℕ) :
    ((shift l (w i).natAbs i r c ⬝ᵥ w : ℤ) : ZMod (w i).natAbs) = r := by
  have hwi : ((w i : ℤ) : ZMod (w i).natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  have h : ((c ⬝ᵥ w + r * (l ⬝ᵥ w) : ℤ) : ZMod (w i).natAbs) = r := by simp [hl, hc]
  rw [← h, dotProduct, dotProduct, dotProduct, mul_sum, ← sum_add_distrib]
  push_cast
  congr with j
  rcases eq_or_ne j i with rfl | hj
  · simp [shift, hwi]
  · rw [shift, Function.update_of_ne hj, Int.cast_add, ZMod.intCast_mod]
    push_cast
    ring

/-- If `l ⬝ᵥ w = 1`, then `(r, c) ↦ shift l |w i| i r c` is injective on the pairs with
`r < |w i|` and `c ⬝ᵥ w = 0`. -/
private lemma eq_of_shift_eq {l w c c' : Fin d → ℤ} (hl : l ⬝ᵥ w = 1) (hc : c ⬝ᵥ w = 0)
    (hc' : c' ⬝ᵥ w = 0) {i : Fin d} {r r' : ℕ} (hr : r < (w i).natAbs) (hr' : r' < (w i).natAbs)
    (h : shift l (w i).natAbs i r c = shift l (w i).natAbs i r' c') :
    r = r' ∧ c = c' := by
  have hrr' : r = r' := by
    rw [← ZMod.val_natCast_of_lt hr, ← ZMod.val_natCast_of_lt hr', ← cast_shift_dotProduct hl hc,
      h, cast_shift_dotProduct hl hc']
  subst hrr'
  have hoff (j : Fin d) (hj : j ≠ i) : c j = c' j := by
    simpa [shift, hj] using congrFun h j
  have hsub : c - c' = Pi.single i (c i - c' i) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, hoff j hj]
  have := congrArg (· ⬝ᵥ w) hsub
  simp only [sub_dotProduct, hc, hc', sub_zero, single_dotProduct] at this
  refine ⟨rfl, ?_⟩
  ext j
  rcases eq_or_ne j i with rfl | hj
  · exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right (by grind))
  · exact hoff j hj

/-- The lattice points with `i`-th coordinate `0` and all other coordinates in `{1, …, n}` are
`n ^ (d - 1)` in number. -/
private lemma card_piFinset_ite (i : Fin d) (n : ℕ) :
    #(Fintype.piFinset fun j ↦ if j = i then {0} else Icc 1 (n : ℤ)) = n ^ (d - 1) := by
  simp [Fintype.card_piFinset, apply_ite, prod_ite, filter_ne', card_univ]

/-- If `l ⬝ᵥ w = 1`, then for every index `i`, with `m = |w i|`, at most `(X + m) ^ (d - 1) / m`
points `c` of `latticeBox X` satisfy `c ⬝ᵥ w = 0`. -/
private lemma natAbs_mul_card_filter_dotProduct_eq_zero_le {l w : Fin d → ℤ} (hl : l ⬝ᵥ w = 1)
    (i : Fin d) (X : ℕ) :
    (w i).natAbs * #{c ∈ latticeBox X | c ⬝ᵥ w = 0} ≤ (X + (w i).natAbs) ^ (d - 1) := by
  classical
  rcases Nat.eq_zero_or_pos (w i).natAbs with h0 | hpos
  · simp [h0]
  nth_rw 1 [← card_range (w i).natAbs]
  rw [← card_product, ← card_piFinset_ite i]
  apply card_le_card_of_injOn (Function.uncurry (shift l (w i).natAbs i))
  · rintro ⟨r, c⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_filter, latticeBox,
      Fintype.mem_piFinset, mem_Icc] at h
    obtain ⟨hr, hc, -⟩ := h
    rw [mem_coe, Fintype.mem_piFinset]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp [shift]
    · simp only [shift, Function.uncurry_apply_pair, Function.update_of_ne hj, hj, ↓reduceIte,
        mem_Icc]
      have h₁ := Int.emod_nonneg (r * l j) (b := (w i).natAbs) (by grind)
      have h₂ := Int.emod_lt_of_pos (r * l j) (b := (w i).natAbs) (by grind)
      grind
  · rintro ⟨r, c⟩ h ⟨r', c'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_filter] at h h'
    obtain ⟨hr, -, hc⟩ := h
    obtain ⟨hr', -, hc'⟩ := h'
    obtain ⟨rfl, rfl⟩ := eq_of_shift_eq hl hc hc' hr hr' heq
    rfl

/-! ### Elementary inequalities -/

/-- If `n * y ≤ x` with `x, y ≥ 0`, then `(x + y) ^ n ≤ 4 * x ^ n`. -/
private lemma add_pow_le_four_mul_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ}
    (h : n * y ≤ x) : (x + y) ^ n ≤ 4 * x ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : x + y ≤ x * Real.exp (1 / n) := by
    have : y ≤ x * (1 / n) := by
      rw [mul_one_div, le_div_iff₀ hn']
      linarith
    nlinarith [Real.add_one_le_exp (1 / n)]
  have h₂ : Real.exp 1 ≤ 4 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    rw [(by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2), Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  grw [h₁, mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hn'.ne', h₂]
  linarith

/-- For `1 ≤ x ≤ 2 ^ K`, `1 / x` is at most twice the sum of `1 / 2 ^ k` over the `k ≤ K` with
`x ≤ 2 ^ k`. -/
private lemma one_div_le_two_mul_sum {x : ℝ} (hx : 1 ≤ x) {K : ℕ} (hK : x ≤ 2 ^ K) :
    1 / x ≤ 2 * ∑ k ∈ range (K + 1), if x ≤ 2 ^ k then 1 / 2 ^ k else 0 := by
  induction K with
  | zero =>
    norm_num [le_antisymm (by simpa using hK) hx]
  | succ K ih =>
    have hnonneg : 0 ≤ ∑ k ∈ range (K + 1), if x ≤ 2 ^ k then 1 / (2 : ℝ) ^ k else 0 :=
      sum_nonneg fun k _ ↦ by positivity
    rw [sum_range_succ _ (K + 1)]
    simp only [hK, ↓reduceIte, mul_add]
    by_cases h : x ≤ 2 ^ K
    · linarith [ih h, (by positivity : 0 ≤ 2 * (1 / (2 : ℝ) ^ (K + 1)))]
    · linarith [one_div_le_one_div_of_le (by positivity) (le_of_not_ge h),
        (by rw [pow_succ]; ring : 2 * (1 / (2 : ℝ) ^ (K + 1)) = 1 / 2 ^ K)]

/-- For `q ≥ 2`, `∑ k ∈ range (K + 1), q ^ k ≤ 2 * q ^ K`. -/
private lemma sum_range_pow_le {q : ℝ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ k ∈ range (K + 1), q ^ k ≤ 2 * q ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) K]

/-- In positive dimension, `4 * 2 ^ (d + 1) * 8 ^ (d - 1) = 16 ^ d`. -/
private lemma four_mul_two_pow_mul_eight_pow (hd : 1 ≤ d) :
    (4 : ℝ) * 2 ^ (d + 1) * 8 ^ (d - 1) = 16 ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by grind⟩
  rw [Nat.add_sub_cancel, (by norm_num : (16 : ℝ) = 2 * 8), mul_pow]
  ring

/-- For `b > 0` and `j < k`, `a * M ^ j ≤ b * M ^ k` for all large `M : ℕ`. -/
private lemma eventually_mul_pow_le_mul_pow (a : ℝ) {b : ℝ} (hb : 0 < b) {j k : ℕ} (hjk : j < k) :
    ∀ᶠ M : ℕ in atTop, a * M ^ j ≤ b * M ^ k := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (a / b)]
    with M hM haM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_le_iff₀ hb] at haM
  calc a * M ^ j ≤ M * b * M ^ j := by gcongr
    _ = b * M ^ (j + 1) := by ring
    _ ≤ b * M ^ k := by
      gcongr
      exact hjk

/-! ### The sum of `1 / ‖toE w‖` over a ball -/

/-- In positive dimension, the number of points of norm at most `2 ^ k` in a finite set of lattice
points, divided by `2 ^ k`, is at most
`2 ^ (d - 1) * unitBallVolume d * ((2 ^ (d - 1)) ^ k + √d ^ d * (1 / 2) ^ k)`. -/
private lemma card_filter_norm_le_mul_le (hd : 1 ≤ d) (S : Finset (Fin d → ℤ)) (k : ℕ) :
    #{w ∈ S | ‖toE w‖ ≤ 2 ^ k} * (1 / 2 ^ k) ≤
      2 ^ (d - 1) * unitBallVolume d * ((2 ^ (d - 1)) ^ k + √d ^ d * (1 / 2) ^ k) := by
  have h := card_filter_dist_le_le_mul_unitBallVolume S 0 (r := 2 ^ k) (by positivity)
  simp only [toE_zero, dist_zero_right] at h
  have := unitBallVolume_pos d
  grw [h, add_pow_le (by positivity) (by positivity)]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by grind⟩
  apply le_of_eq
  rw [Nat.add_sub_cancel, pow_succ, pow_right_comm, one_div_pow]
  field_simp

/-- For `R ≥ 1` and `d ≥ 2`, the sum of `1 / ‖toE w‖` over the nonzero lattice points `w` with
`‖toE w‖ ≤ R` is at most `2 ^ (d + 1) * unitBallVolume d * ((2 * R) ^ (d - 1) + √d ^ d)`. -/
private lemma sum_latticeBall_one_div_norm_le (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) :
    ∑ w ∈ latticeBall (d := d) R, 1 / ‖toE w‖ ≤
      2 ^ (d + 1) * unitBallVolume d * ((2 * R) ^ (d - 1) + √d ^ d) := by
  set K := Nat.log 2 R + 1
  have hRK : (R : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two R).le
  have hKR : (2 : ℝ) ^ K ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by grind : R ≠ 0)
    rw [pow_succ, mul_comm]
    exact_mod_cast (by grind : 2 * 2 ^ Nat.log 2 R ≤ 2 * R)
  calc ∑ w ∈ latticeBall R, 1 / ‖toE w‖
      ≤ ∑ w ∈ latticeBall R,
          2 * ∑ k ∈ range (K + 1), if ‖toE w‖ ≤ 2 ^ k then 1 / 2 ^ k else 0 := by
        gcongr with w hw
        obtain ⟨hw, hwR⟩ := mem_latticeBall.1 hw
        exact one_div_le_two_mul_sum (one_le_norm_toE hw) (hwR.trans hRK)
    _ = 2 * ∑ k ∈ range (K + 1),
          (#{w ∈ latticeBall R | ‖toE w‖ ≤ 2 ^ k} : ℝ) * (1 / 2 ^ k) := by
        rw [← mul_sum, sum_comm]
        congr 1
        congr with k
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * ∑ k ∈ range (K + 1),
          2 ^ (d - 1) * unitBallVolume d * ((2 ^ (d - 1)) ^ k + √d ^ d * (1 / 2) ^ k) := by
        gcongr 2 * ∑ k ∈ _, ?_ with k
        exact card_filter_norm_le_mul_le (by grind) _ k
    _ = 2 ^ d * unitBallVolume d * (∑ k ∈ range (K + 1), (2 ^ (d - 1)) ^ k +
          √d ^ d * ∑ k ∈ range (K + 1), (1 / 2) ^ k) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_assoc, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (by grind)]
    _ ≤ 2 ^ d * unitBallVolume d * (2 * (2 * R) ^ (d - 1) + √d ^ d * 2) := by
        have := unitBallVolume_pos d
        grw [sum_range_pow_le (le_self_pow₀ one_le_two (by grind)), sum_geometric_two_le,
          pow_right_comm, hKR]
    _ = 2 ^ (d + 1) * unitBallVolume d * ((2 * R) ^ (d - 1) + √d ^ d) := by ring

/-! ### The averaging argument -/

/-- If `l ⬝ᵥ w = 1` and `d * ‖toE w‖ ≤ X`, then at most `4 * √d * X ^ (d - 1) / ‖toE w‖` points
`c` of `latticeBox X` satisfy `c ⬝ᵥ w = 0`. -/
private lemma card_filter_dotProduct_eq_zero_le (hd : 1 ≤ d) {l w : Fin d → ℤ} (hl : l ⬝ᵥ w = 1)
    {X : ℕ} (hX : d * ‖toE w‖ ≤ X) :
    #{c ∈ latticeBox X | c ⬝ᵥ w = 0} ≤ 4 * √d * X ^ (d - 1) / ‖toE w‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ |(w j : ℝ)|
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hl
  have hcount : |(w i : ℝ)| * #{c ∈ latticeBox X | c ⬝ᵥ w = 0} ≤ 4 * X ^ (d - 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 (natAbs_mul_card_filter_dotProduct_eq_zero_le hl i X)
    push_cast [Nat.cast_natAbs, Int.cast_abs] at h
    grw [h]
    apply add_pow_le_four_mul_pow (Nat.cast_nonneg X) (abs_nonneg _)
    grw [Nat.sub_le d 1, abs_cast_le_norm_toE w i]
    exact hX
  rw [le_div_iff₀ (by linarith [one_le_norm_toE hw])]
  grw [norm_toE_le_sqrt_mul (abs_nonneg _) hi]
  nlinarith [Real.sqrt_nonneg d]

/-- Let `P` be a set of primitive vectors of `latticeBall R`. If `d * R ≤ X` and
`4 * √d * ∑ w ∈ latticeBall R, 1 / ‖toE w‖ < X`, then fewer than `X ^ d` points `c` of
`latticeBox X` satisfy `c ⬝ᵥ w = 0` for some `w ∈ P`. -/
private lemma card_biUnion_filter_dotProduct_eq_zero_lt (hd : 1 ≤ d) {R X : ℕ}
    {P : Finset (Fin d → ℤ)} (hPR : P ⊆ latticeBall R) (hP : ∀ w ∈ P, ∃ l, l ⬝ᵥ w = 1)
    (hX : d * R ≤ X) (hsum : 4 * √d * ∑ w ∈ latticeBall (d := d) R, 1 / ‖toE w‖ < X) :
    #(P.biUnion fun w ↦ {c ∈ latticeBox X | c ⬝ᵥ w = 0}) < X ^ d := by
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow]
  calc (#(P.biUnion fun w ↦ {c ∈ latticeBox X | c ⬝ᵥ w = 0}) : ℝ)
      ≤ ∑ w ∈ P, (#{c ∈ latticeBox X | c ⬝ᵥ w = 0} : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ w ∈ P, 4 * √d * X ^ (d - 1) / ‖toE w‖ := by
      gcongr with w hw
      obtain ⟨l, hl⟩ := hP w hw
      obtain ⟨-, hwR⟩ := mem_latticeBall.1 (hPR hw)
      apply card_filter_dotProduct_eq_zero_le hd hl
      grw [hwR]
      exact_mod_cast hX
    _ ≤ ∑ w ∈ latticeBall R, 4 * √d * X ^ (d - 1) / ‖toE w‖ :=
      sum_le_sum_of_subset_of_nonneg hPR fun _ _ _ ↦ by positivity
    _ = X ^ (d - 1) * (4 * √d * ∑ w ∈ latticeBall R, 1 / ‖toE w‖) := by
      rw [mul_sum, mul_sum]
      congr with w
      ring
    _ < X ^ (d - 1) * X := by
      have : (0 : ℝ) < X :=
        lt_of_le_of_lt (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)) hsum
      gcongr
    _ = X ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]

/-- If `d * R ≤ X` and `4 * √d * ∑ w ∈ latticeBall R, 1 / ‖toE w‖ < X`, then some `c` in
`latticeBox X` satisfies `c ⬝ᵥ w ≠ 0` for every nonzero `w` with `‖toE w‖ ≤ R`. -/
private lemma exists_mem_latticeBox_forall_dotProduct_ne_zero (hd : 1 ≤ d) {R X : ℕ}
    (hX : d * R ≤ X) (hsum : 4 * √d * ∑ w ∈ latticeBall (d := d) R, 1 / ‖toE w‖ < X) :
    ∃ c ∈ latticeBox X, ∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ R → c ⬝ᵥ w ≠ 0 := by
  classical
  have hlt := card_biUnion_filter_dotProduct_eq_zero_lt hd
    (filter_subset (fun w ↦ ∃ l, l ⬝ᵥ w = 1) _) (fun w hw ↦ (mem_filter.1 hw).2) hX hsum
  rw [← card_latticeBox] at hlt
  obtain ⟨c, hc, hcP⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, hc, ?_⟩
  intro w hw hwR hcw
  obtain ⟨w', l, hl, hw'w, hcw'⟩ := exists_dotProduct_eq_one_of_dotProduct_eq_zero hw hcw
  have hw' : w' ≠ 0 := by
    rintro rfl
    simp at hl
  apply hcP
  rw [mem_biUnion]
  exact ⟨w', mem_filter.2 ⟨mem_latticeBall.2 ⟨hw', hw'w.trans hwR⟩, l, hl⟩,
    mem_filter.2 ⟨hc, hcw'⟩⟩

/-- For `d ≥ 3` and `M` large, there is `c : Fin d → ℤ` with
`‖toE c‖ ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1)` such that `c ⬝ᵥ w ≠ 0` for every
nonzero lattice point `w` with `‖toE w‖ ≤ 4 * M`. -/
lemma exists_forall_exists_dotProduct_ne_zero (hd : 3 ≤ d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ c : Fin d → ℤ,
      (∀ w : Fin d → ℤ, w ≠ 0 → ‖toE w‖ ≤ 4 * M → c ⬝ᵥ w ≠ 0) ∧
        ‖toE c‖ ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1) := by
  have hV := unitBallVolume_pos d
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_pow_le_mul_pow (d * 4)
      (b := 4 * √d * 2 ^ (d + 1) * unitBallVolume d * 8 ^ (d - 1)) (by positivity)
      (by grind : 1 < d - 1),
    eventually_mul_pow_le_mul_pow (4 * d * 2 ^ (d + 1) * unitBallVolume d * √d ^ d + √d)
      (b := 15 * d * 16 ^ d * unitBallVolume d) (by positivity) (by grind : 0 < d - 1)]
    with M hM h₁ h₂
  rw [pow_one] at h₁
  rw [pow_zero, mul_one] at h₂
  set B := 2 ^ (d + 1) * unitBallVolume d * (8 ^ (d - 1) * M ^ (d - 1) + √d ^ d) with hB
  have hsum : ∑ w ∈ latticeBall (d := d) (4 * M), 1 / ‖toE w‖ ≤ B := by
    grw [sum_latticeBall_one_div_norm_le (by grind) (by grind : 1 ≤ 4 * M), hB]
    push_cast
    exact le_of_eq (by ring)
  have hX : d * (4 * M) ≤ ⌊4 * √d * B⌋₊ + 1 := by
    refine (Nat.le_floor ?_).trans (Nat.le_succ _)
    push_cast
    nlinarith [(by positivity : 0 ≤ 4 * √d * 2 ^ (d + 1) * unitBallVolume d * √d ^ d)]
  obtain ⟨c, hc, hgood⟩ := exists_mem_latticeBox_forall_dotProduct_ne_zero (by grind : 1 ≤ d) hX
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_lt
      (by push_cast; exact Nat.lt_floor_add_one _))
  refine ⟨c, ?_, ?_⟩
  · intro w hw hwM
    exact hgood w hw (by push_cast; exact hwM)
  grw [norm_toE_le_of_mem_latticeBox hc]
  push_cast
  grw [Nat.floor_le (by positivity)]
  calc √d * (4 * √d * B + 1)
      = d * (4 * 2 ^ (d + 1) * 8 ^ (d - 1)) * unitBallVolume d * M ^ (d - 1) +
          (4 * d * 2 ^ (d + 1) * unitBallVolume d * √d ^ d + √d) := by
        linear_combination 4 * B * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
    _ ≤ 16 ^ (d + 1) * d * unitBallVolume d * M ^ (d - 1) := by
        rw [four_mul_two_pow_mul_eight_pow (by grind), pow_succ (16 : ℝ) d]
        linarith

end AlmostAllBSG
