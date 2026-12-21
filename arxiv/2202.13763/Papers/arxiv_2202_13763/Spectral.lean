/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.SubmatrixSingularValues

/-!
# Extreme singular values of a positive semidefinite matrix

The largest and smallest singular values `σ_max` and `σ_min` of `arXiv:2202.13763v2`, and the bounds
which they give for the quadratic form of a positive semidefinite matrix.

## Main declarations

* `sigmaMax`, `sigmaMin`: the largest and the smallest singular value.
* `dotProduct_mulVec_le_sigmaMax`, `exists_dotProduct_mulVec_eq_sigmaMax`,
  `sigmaMin_mul_le_dotProduct_mulVec`: the bounds, and attainment of the upper one.
* `sigmaMin_pos`: `σ_min(G) > 0` for a positive definite `G`.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest singular value `σ_max(G)`. -/
@[expose] noncomputable def sigmaMax (G : Matrix ι ι ℝ) : ℝ :=
  (toEuclideanLin G).singularValues 0

/-- The smallest singular value `σ_min(G)`. -/
@[expose] noncomputable def sigmaMin (G : Matrix ι ι ℝ) : ℝ :=
  (toEuclideanLin G).singularValues (Fintype.card ι - 1)

/-- The quadratic form of a Hermitian matrix in an orthonormal eigenbasis. -/
private lemma exists_spectral {G : Matrix ι ι ℝ} (hG : G.IsHermitian) (x : ι → ℝ) :
    ∃ c : ι → ℝ, x ⬝ᵥ G *ᵥ x = ∑ i, hG.eigenvalues i * c i ^ 2 ∧ x ⬝ᵥ x = ∑ i, c i ^ 2 := by
  have hexp : ∀ y : ι → ℝ, x ⬝ᵥ y =
      ∑ i, (⇑(hG.eigenvectorBasis i) ⬝ᵥ x) * (⇑(hG.eigenvectorBasis i) ⬝ᵥ y) := fun y ↦ by
    have h := hG.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm x y, ← h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm y]
  refine ⟨fun i ↦ ⇑(hG.eigenvectorBasis i) ⬝ᵥ x, ?_, ?_⟩
  · rw [hexp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGt : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hGt, hG.mulVec_eigenvectorBasis, smul_dotProduct,
      smul_eq_mul]
    ring
  · rw [hexp]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

private lemma eigenvalues_le_sigmaMax {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (i : ι) :
    hG.isHermitian.eigenvalues i ≤ sigmaMax G := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [sigmaMax, show (0 : ℕ) = ((⟨0, hpos⟩ : Fin (Fintype.card ι)) : ℕ) from rfl,
    hG.singularValues_eq_eigenvalues₀]
  exact hG.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma sigmaMin_le_eigenvalues {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (i : ι) :
    sigmaMin G ≤ hG.isHermitian.eigenvalues i := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [sigmaMin, show Fintype.card ι - 1 =
      ((⟨Fintype.card ι - 1, by omega⟩ : Fin (Fintype.card ι)) : ℕ) from rfl,
    hG.singularValues_eq_eigenvalues₀]
  refine hG.isHermitian.eigenvalues₀_antitone ?_
  rw [Fin.le_def]
  have := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i).isLt
  change _ ≤ Fintype.card ι - 1
  omega

/-- `xᵀ G x ≤ σ_max(G) ‖x‖²` for `G ⪰ 0`. -/
theorem dotProduct_mulVec_le_sigmaMax {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ G *ᵥ x ≤ sigmaMax G * (x ⬝ᵥ x) := by
  obtain ⟨c, h1, h2⟩ := exists_spectral hG.isHermitian x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_sigmaMax hG i) (sq_nonneg _)

/-- `σ_min(G) ‖x‖² ≤ xᵀ G x` for `G ⪰ 0`. -/
theorem sigmaMin_mul_le_dotProduct_mulVec {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x : ι → ℝ) :
    sigmaMin G * (x ⬝ᵥ x) ≤ x ⬝ᵥ G *ᵥ x := by
  obtain ⟨c, h1, h2⟩ := exists_spectral hG.isHermitian x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (sigmaMin_le_eigenvalues hG i) (sq_nonneg _)

/-- `σ_min(G) > 0` for `G ≻ 0`. -/
theorem sigmaMin_pos [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) : 0 < sigmaMin G := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  rw [sigmaMin, show Fintype.card ι - 1 =
      ((⟨Fintype.card ι - 1, by omega⟩ : Fin (Fintype.card ι)) : ℕ) from rfl,
    hG.posSemidef.singularValues_eq_eigenvalues₀]
  have h := hG.eigenvalues_pos
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨Fintype.card ι - 1, by omega⟩)
  simpa [Matrix.IsHermitian.eigenvalues] using h

/-- The bound `xᵀ G x ≤ σ_max(G) ‖x‖²` is attained at a unit vector. -/
theorem exists_dotProduct_mulVec_eq_sigmaMax [Nonempty ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) : ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ G *ᵥ x = sigmaMax G := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i : ι := e ⟨0, Fintype.card_pos⟩
  have hone : ⇑(hG.isHermitian.eigenvectorBasis i) ⬝ᵥ ⇑(hG.isHermitian.eigenvectorBasis i) =
      (1 : ℝ) := by
    have h := hG.isHermitian.eigenvectorBasis.inner_eq_one i
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hev : hG.isHermitian.eigenvalues i = sigmaMax G := by
    rw [sigmaMax, show (0 : ℕ) = ((⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) : ℕ) from rfl,
      hG.singularValues_eq_eigenvalues₀]
    change hG.isHermitian.eigenvalues₀ (e.symm (e _)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨_, hone, ?_⟩
  rw [hG.isHermitian.mulVec_eigenvectorBasis, dotProduct_smul, hone, hev, smul_eq_mul, mul_one]

end Papers.arxiv_2202_13763
