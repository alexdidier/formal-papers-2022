/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.Constraints

/-!
# Checks on the hypotheses and on one printed claim

* `LTVSystem.exists_leftInverse_calE`: `ℰ` has a left inverse as soon as every `E_k` has one, so the
  hypothesis of Theorems 1 and 2 holds in particular when all `E_k` are invertible.
* `scalarSystem`, `scalarSystem_regret`: a scalar system to which both theorems apply.
* `scalarSystem_optCost`, `scalarSystem_numeric_pos`: the optimal non-causal cost, the worst-case
  and the optimal regrets are positive on `scalarSystem`, and so is `σ_min` of a positive definite
  matrix.
* `scalarSystem_isTightened`: a causal controller whose system response satisfies (21), with a
  non-zero closed-loop trajectory.
* `norm_sq_epigraph_counterexample`: the equivalence `‖N‖² ≤ γ ↔ N ⪯ γ𝕀` printed after (17) of
  `arXiv:2202.13763v2` fails for `N = 2𝕀`, `γ = 2`.  The repaired form is
  `LTVSystem.epigraph_iff`.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

/-- `ℰ` has a left inverse if every `E_k` has one. -/
theorem LTVSystem.exists_leftInverse_calE {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq r] (S : LTVSystem T n m r)
    (hE : ∀ k, ∃ L : Matrix r n ℝ, L * S.E k = 1) :
    ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1 := by
  choose L hL using hE
  refine ⟨Matrix.of fun q p ↦ Sum.elim (fun i ↦ if p.1 = 0 then (1 : Matrix n n ℝ) i p.2 else 0)
    (fun q ↦ if p.1 = q.1.succ then L q.1 q.2 p.2 else 0) q, ?_⟩
  ext (i | ⟨k, i⟩) (j | ⟨l, j⟩)
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, Matrix.one_apply]
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel]
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel,
      (Fin.succ_ne_zero k).symm]
  · have h := congrFun (congrFun (hL k) i) j
    rw [Matrix.mul_apply] at h
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, h,
        Matrix.one_apply]
    · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, hkl,
        Ne.symm hkl]

/-- The scalar system `x₁ = x₀ + u₀ + w₀` with unit costs over the horizon `T = 1`. -/
@[expose] def scalarSystem : LTVSystem 1 Unit Unit Unit where
  A _ := 1
  B _ := 1
  E _ := 1
  Q _ := 1
  R _ := 1
  Q_posDef _ := PosDef.one
  R_posDef _ := PosDef.one

/-- Theorems 1 and 2 apply to the scalar system, with `ω = 1` and `P = 1`. -/
theorem scalarSystem_regret (x₀ : Unit → ℝ) :
    IsLeast (scalarSystem.sdpValues x₀ 1) (scalarSystem.optRegret x₀ 1) ∧
      ∃ v, IsLeast (scalarSystem.sdpValuesPWB x₀ 1) v ∧
        2 / Real.pi * v ≤ scalarSystem.optRegretPWB x₀ 1 ∧ scalarSystem.optRegretPWB x₀ 1 ≤ v ∧
        v ≤ scalarSystem.optRegret x₀ 1 := by
  have hE := scalarSystem.exists_leftInverse_calE fun _ ↦ ⟨1, one_mul _⟩
  obtain ⟨γ, h1, h2, -⟩ := scalarSystem.optRegret_eq_sdp one_pos hE x₀ one_pos
  obtain ⟨v, h3, -, h4, h5, h6, -⟩ := scalarSystem.optRegretPWB_sandwich one_pos hE x₀
    (P := 1) PosDef.one
  rw [h2]
  refine ⟨h1, v, h3, h4, h5, h6 1 γ (fun w hw ↦ ?_) h1⟩
  have h := hw 0
  rw [Matrix.one_mulVec] at h
  rw [dotProduct_eq_sum_blk, Fin.sum_univ_one]
  exact h

/-! ### Non-vacuity of the numeric definitions on `scalarSystem` -/

/-- The cost of `scalarSystem`: `x₀² + u₀² + (x₀ + u₀ + w₀)² + u₁²`. -/
lemma scalarSystem_cost (x₀ : Unit → ℝ) (u : Fin (1 + 1) × Unit → ℝ) (w : Fin 1 × Unit → ℝ) :
    scalarSystem.cost x₀ u w =
      x₀ () ^ 2 + u (0, ()) ^ 2 + (x₀ () + u (0, ()) + w (0, ())) ^ 2 + u (1, ()) ^ 2 := by
  simp [LTVSystem.cost, LTVSystem.signalCost, LTVSystem.state, LTVSystem.stateSeq, blk,
    Fin.sum_univ_succ, scalarSystem, dotProduct, Matrix.mulVec]
  ring

/-- The optimal non-causal cost of `scalarSystem` for `x₀ = 0` and `w₀ = 1` is `1 / 2`, attained by
`u₀ = -1/2`, `u₁ = 0`. -/
theorem scalarSystem_optCost : scalarSystem.optCost 0 (fun _ ↦ 1) = 1 / 2 := by
  have hbdd : BddBelow (Set.range fun u ↦ scalarSystem.cost 0 u fun _ ↦ 1) := ⟨0, by
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [scalarSystem_cost]
    positivity⟩
  refine le_antisymm (ciInf_le_of_le hbdd (fun p ↦ if p.1 = 0 then -1 / 2 else 0) ?_)
    (le_ciInf fun u ↦ ?_)
  · rw [scalarSystem_cost]
    norm_num
  · rw [scalarSystem_cost]
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (2 * u (0, ()) + 1), sq_nonneg (u (1, ()))]

/-- Every causal controller has regret at least `1 / 2` on `scalarSystem` for `x₀ = 0` and
`w₀ = 1`: causality forces `u₀ = 0`, so the cost is at least `x₁² = 1`. -/
lemma scalarSystem_half_le_regret {K : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ}
    (hK : K.IsBlockLowerTriangular) : 1 / 2 ≤ scalarSystem.regret K 0 fun _ ↦ 1 := by
  set x := scalarSystem.stateResponse K *ᵥ Sum.elim 0 fun _ ↦ 1 with hx
  have htraj := (scalarSystem.isTrajectory_feedback_iff hK 0 (fun _ ↦ 1) x).mpr hx
  have hx0 : x (0, ()) = 0 := congrFun htraj.1 ()
  have hK01 : K (0, ()) (1, ()) = 0 := hK 0 1 () () (by decide)
  have hu0 : (K *ᵥ x) (0, ()) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hx0, hK01]
  rw [LTVSystem.regret, ← hx, scalarSystem_cost, scalarSystem_optCost, hu0]
  simp only [Pi.zero_apply]
  nlinarith [sq_nonneg ((K *ᵥ x) (1, ()))]

lemma zero_isBlockLowerTriangular :
    (0 : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ).IsBlockLowerTriangular :=
  fun _ _ _ _ _ ↦ rfl

/-- The disturbance `w₀ = 1` lies on the sphere `‖𝐰‖² = 1` and in `𝒲¹` for `P = 1`. -/
lemma one_dotProduct_one : (fun _ ↦ 1 : Fin 1 × Unit → ℝ) ⬝ᵥ (fun _ ↦ 1) = 1 := by
  simp [dotProduct]

lemma one_mem_ellipsoid_one :
    (fun _ ↦ 1 : Fin 1 × Unit → ℝ) ∈ LTVSystem.ellipsoid 1 (1 : Matrix Unit Unit ℝ) := fun _ ↦ by
  simp [blk, dotProduct]

/-- Every causal controller has worst-case regret at least `1 / 2` over `‖𝐰‖² = 1`. -/
lemma scalarSystem_half_le_worstRegret {K : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ}
    (hK : K.IsBlockLowerTriangular) : 1 / 2 ≤ scalarSystem.worstRegret K 0 1 := by
  refine (scalarSystem_half_le_regret hK).trans (le_csSup ⟨sigmaMax (scalarSystem.gap
    (scalarSystem.response K)), ?_⟩ ⟨fun _ ↦ 1, one_dotProduct_one, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  have h := (scalarSystem.regret_le_sigmaMax hK).1 0 w
  rw [show w ⬝ᵥ w = 1 from hw] at h
  simpa using h

/-- Every causal controller has worst-case regret at least `1 / 2` over `𝒲¹` for `P = 1`. -/
lemma scalarSystem_half_le_worstRegretPWB {K : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ}
    (hK : K.IsBlockLowerTriangular) : 1 / 2 ≤ scalarSystem.worstRegretPWB K 0 1 := by
  obtain ⟨w, -, heq, hmax⟩ := scalarSystem.exists_worstPWB 0 PosDef.one hK
  rw [heq]
  calc (1 : ℝ) / 2 ≤ scalarSystem.regret K 0 fun _ ↦ 1 := scalarSystem_half_le_regret hK
    _ = scalarSystem.form (scalarSystem.response K) 0 fun _ ↦ 1 := scalarSystem.regret_eq hK 0 _
    _ ≤ scalarSystem.form (scalarSystem.response K) 0 w := hmax _ one_mem_ellipsoid_one

/-- **Non-vacuity of `optRegret`**: `Regret* ≥ 1 / 2 > 0` for `scalarSystem`, `x₀ = 0` and
`ω = 1`, so that the infimum in `LTVSystem.optRegret` does not collapse to `0`. -/
theorem scalarSystem_half_le_optRegret : 1 / 2 ≤ scalarSystem.optRegret 0 1 :=
  le_csInf ⟨_, 0, zero_isBlockLowerTriangular, rfl⟩ fun _ ⟨_, hK, h⟩ ↦
    h ▸ scalarSystem_half_le_worstRegret hK

/-- **Non-vacuity of `optRegretPWB`**: `Regret*_PWB ≥ 1 / 2 > 0` for `scalarSystem`, `x₀ = 0` and
`P = 1`. -/
theorem scalarSystem_half_le_optRegretPWB : 1 / 2 ≤ scalarSystem.optRegretPWB 0 1 :=
  le_csInf ⟨_, 0, zero_isBlockLowerTriangular, rfl⟩ fun _ ⟨_, hK, h⟩ ↦
    h ▸ scalarSystem_half_le_worstRegretPWB hK

/-- **Non-vacuity of the numeric definitions**: on `scalarSystem` with `x₀ = 0`, the optimal
non-causal cost, the worst-case regrets of every causal controller and the optimal regrets are all
positive, and so is `σ_min` of the positive definite matrix `diag(1, 2)`, for which the index
`Fintype.card ι - 1` of `sigmaMin` is not `0`. -/
theorem scalarSystem_numeric_pos :
    0 < scalarSystem.optCost 0 (fun _ ↦ 1) ∧ 0 < scalarSystem.optRegret 0 1 ∧
      0 < scalarSystem.optRegretPWB 0 1 ∧
      (∀ K : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ, K.IsBlockLowerTriangular →
        0 < scalarSystem.worstRegret K 0 1 ∧ 0 < scalarSystem.worstRegretPWB K 0 1) ∧
      0 < sigmaMin (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by rw [scalarSystem_optCost]; norm_num, by linarith [scalarSystem_half_le_optRegret],
    by linarith [scalarSystem_half_le_optRegretPWB], fun K hK ↦ ⟨?_, ?_⟩,
    sigmaMin_pos (posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num)⟩
  · linarith [scalarSystem_half_le_worstRegret hK]
  · linarith [scalarSystem_half_le_worstRegretPWB hK]

/-! ### Non-vacuity of the constraint tightening (21) -/

/-- The causal controller `u_k = -x_k / 2`. -/
@[expose] noncomputable def scalarGain : Matrix (Fin (1 + 1) × Unit) (Fin (1 + 1) × Unit) ℝ :=
  -(1 / 2 : ℝ) • 1

lemma scalarGain_isBlockLowerTriangular : scalarGain.IsBlockLowerTriangular :=
  fun σ τ _ _ h ↦ by simp [scalarGain, h.ne]

lemma scalarGain_mulVec (x : Fin (1 + 1) × Unit → ℝ) : scalarGain *ᵥ x = -(1 / 2 : ℝ) • x := by
  rw [scalarGain, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The closed-loop states `x₀ = a`, `x₁ = a / 2 + b` of `scalarSystem` under `u_k = -x_k / 2` and
`w₀ = b`. -/
@[expose] noncomputable def scalarTraj (a b : ℝ) : Fin (1 + 1) × Unit → ℝ :=
  fun p ↦ if p.1 = 0 then a else a / 2 + b

lemma scalarTraj_isTrajectory (a b : ℝ) :
    scalarSystem.IsTrajectory (fun _ ↦ a) (scalarGain *ᵥ scalarTraj a b) (fun _ ↦ b)
      (scalarTraj a b) := by
  refine ⟨rfl, fun k ↦ ?_⟩
  fin_cases k
  ext
  simp [scalarGain_mulVec, scalarTraj, blk, scalarSystem]
  ring

lemma scalarSystem_response_mulVec (a b : ℝ) :
    scalarSystem.response scalarGain *ᵥ Sum.elim (fun _ ↦ a) (fun _ ↦ b) =
      Sum.elim (scalarTraj a b) (scalarGain *ᵥ scalarTraj a b) := by
  rw [(scalarSystem.isTrajectory_feedback_iff scalarGain_isBlockLowerTriangular _ _ _).mp
    (scalarTraj_isTrajectory a b), LTVSystem.response, fromRows_mulVec, Matrix.mulVec_mulVec]

/-- **Non-vacuity of (21)**: for `scalarSystem`, `P = 1`, `H_x = H_u = 1/2`, `x₀ = 1` and the causal
controller `u_k = -x_k / 2`, every row of `H_z` satisfies (21), and for the disturbance `w₀ = 1` in
`𝒲¹` the closed loop has the non-zero states `(1, 3/2)` and inputs `(-1/2, -3/4)`, which satisfy the
constraints `H_x x_k ≤ 1` and `H_u u_k ≤ 1` by `LTVSystem.state_input_constraints`. -/
theorem scalarSystem_isTightened :
    (1 : Matrix Unit Unit ℝ).PosDef ∧ scalarGain.IsBlockLowerTriangular ∧
      (∀ i, LTVSystem.IsTightened (1 : Matrix Unit Unit ℝ) (fun _ ↦ 1)
        (scalarSystem.response scalarGain)
        (LTVSystem.constraintMatrix 1 ((1 / 2 : ℝ) • 1 : Matrix Unit Unit ℝ)
          ((1 / 2 : ℝ) • 1 : Matrix Unit Unit ℝ) i)) ∧
      (fun _ ↦ 1 : Fin 1 × Unit → ℝ) ∈ LTVSystem.ellipsoid 1 (1 : Matrix Unit Unit ℝ) ∧
      scalarSystem.IsTrajectory (fun _ ↦ 1) (scalarGain *ᵥ scalarTraj 1 1) (fun _ ↦ 1)
        (scalarTraj 1 1) ∧
      scalarTraj 1 1 ≠ 0 ∧ scalarGain *ᵥ scalarTraj 1 1 ≠ 0 := by
  have h1 := scalarSystem_response_mulVec 1 0
  have h2 := scalarSystem_response_mulVec 0 1
  set Φ := scalarSystem.response scalarGain
  have hcol1 : ∀ i, Φ i (Sum.inl ()) = Sum.elim (scalarTraj 1 0) (scalarGain *ᵥ scalarTraj 1 0) i :=
    fun i ↦ by simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h1 i
  have hcol2 : ∀ i, Φ i (Sum.inr (0, ())) =
      Sum.elim (scalarTraj 0 1) (scalarGain *ᵥ scalarTraj 0 1) i :=
    fun i ↦ by
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] using congrFun h2 i
  refine ⟨PosDef.one, scalarGain_isBlockLowerTriangular, fun i ↦ ?_, one_mem_ellipsoid_one,
    scalarTraj_isTrajectory 1 1, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases i with ⟨k, ⟨⟩⟩ | ⟨k, ⟨⟩⟩ <;> fin_cases k <;>
      simp [LTVSystem.IsTightened, LTVSystem.constraintMatrix, blkdiag, blk, mulVec, vecMul,
        dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hcol1, hcol2, scalarGain_mulVec,
        scalarTraj, EuclideanSpace.norm_eq, CFC.sqrt_one] <;> norm_num [abs_of_nonneg]
  · simpa [scalarTraj] using congrFun h (0, ())
  · simpa [scalarGain_mulVec, scalarTraj] using congrFun h (0, ())

/-- The printed equivalence `‖N‖² ≤ γ ↔ N ⪯ γ𝕀` fails for `N = 2𝕀` and `γ = 2`. -/
theorem norm_sq_epigraph_counterexample :
    let N : Matrix Unit Unit ℝ := (2 : ℝ) • 1
    N.PosSemidef ∧ ((2 : ℝ) • (1 : Matrix Unit Unit ℝ) - N).PosSemidef ∧ ¬ sigmaMax N ^ 2 ≤ 2 := by
  intro N
  have hN : N.PosSemidef := PosSemidef.one.smul zero_le_two
  refine ⟨hN, by simpa [N] using PosSemidef.zero, ?_⟩
  obtain ⟨x, hx, h⟩ := exists_dotProduct_mulVec_eq_sigmaMax hN
  have h2 : x ⬝ᵥ N *ᵥ x = 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hx, smul_eq_mul, mul_one]
  rw [← h, h2]
  norm_num

end Papers.arxiv_2202_13763
