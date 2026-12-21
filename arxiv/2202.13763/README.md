# A System Level Approach to Regret Optimal Control (`arXiv:2202.13763v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A System Level Approach to Regret Optimal Control* (`arXiv:2202.13763v2`)
by Alexandre Didier, Jerome Sieber, and Melanie N. Zeilinger.

The paper considers a linear time-varying system $x_{k+1} = A_k x_k + B_k u_k + E_k w_k$ with a
quadratic cost over a finite horizon $T$. The dynamic regret of a causal controller is its cost minus
the best cost achievable with knowledge of all disturbances. The paper shows that the controller
with the least worst-case regret is the solution of a semidefinite program (SDP), both for
disturbances of bounded energy (Theorem 1) and, up to the factor $2/\pi$, for disturbances which are
bounded at every time step (Theorem 2).

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2202.13763v2>
- **Authors:** Alexandre Didier, Jerome Sieber, Melanie N. Zeilinger
- **License of the paper:** [arXiv.org non-exclusive license to distribute 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)
  (`arXiv-1.0`). The contributor of this package states that they hold the rights to the paper.
- **License of this formalization:** Apache-2.0

## Main Results

Line numbers refer to the LaTeX source `root.tex` of v2, and equation numbers to the compiled PDF.
All declarations are in the namespace `Papers.arxiv_2202_13763`.

| Source result | `root.tex` | Lean declaration | File |
| :--- | :--- | :--- | :--- |
| Dynamics (1), cost (2) | 119–138 | `LTVSystem`, `LTVSystem.IsTrajectory`, `LTVSystem.cost` | [`System.lean`](Papers/arxiv_2202_13763/System.lean) |
| Optimal non-causal input and cost, (4)–(6) | 144, 157–171 | `LTVSystem.isLeast_cost`, `LTVSystem.optCost_eq`, `LTVSystem.woodbury` | [`NonCausal.lean`](Papers/arxiv_2202_13763/NonCausal.lean) |
| Closed loop and system response, (7) and (8) | 183–194 | `LTVSystem.isTrajectory_feedback_iff`, `LTVSystem.response` | [`Response.lean`](Papers/arxiv_2202_13763/Response.lean) |
| Affine constraint (9), recovery $\mathcal{K} = \Phi_u\Phi_x^{-1}$ | 196–199 | `LTVSystem.isSystemResponse_response`, `LTVSystem.exists_controller` | [`Response.lean`](Papers/arxiv_2202_13763/Response.lean) |
| Regret as a quadratic form, (10) and (11) | 207–224 | `LTVSystem.regret_eq`, `LTVSystem.gap_posSemidef`, `LTVSystem.exists_sphere_ge` | [`NonCausal.lean`](Papers/arxiv_2202_13763/NonCausal.lean), [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| Strong duality and Schur complement, (14) | 246–271 | `LTVSystem.exists_multiplier_iff`, `LTVSystem.lmi_posSemidef_iff` | [`LMI.lean`](Papers/arxiv_2202_13763/LMI.lean) |
| **Theorem 1**, with the tightness (15) | 227–277 | `LTVSystem.optRegret_eq_sdp` | [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| **Corollary 1**, with its tightness | 280–297 | `LTVSystem.regret_le_sigmaMax` | [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| Sandwich of $\gamma^*/(\omega + \lVert x_0\rVert^2)$ | 297 | `LTVSystem.sigmaMin_le_sdp_div_le_sigmaMax` | [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| Case $x_0 = 0$ | 297 | `LTVSystem.regret_le_of_initial_zero` | [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| Epigraph form of (17) | 305–311 | `LTVSystem.epigraph_iff` | [`Regret.lean`](Papers/arxiv_2202_13763/Regret.lean) |
| **Lemma 1** (Ye; Ben-Tal and Nemirovski) | 332–346 | `two_div_pi_mul_dual_le` | [`QuadraticRelaxation.lean`](Papers/arxiv_2202_13763/QuadraticRelaxation.lean) |
| **Theorem 2** | 348–372 | `LTVSystem.optRegretPWB_sandwich` | [`Pointwise.lean`](Papers/arxiv_2202_13763/Pointwise.lean) |
| State and input constraints, (21) | 374–389 | `LTVSystem.constraint_le_one`, `LTVSystem.state_input_constraints` | [`Constraints.lean`](Papers/arxiv_2202_13763/Constraints.lean) |
| Remark 2 (regret bound under extra constraints) | 390–392 | `LTVSystem.regret_le_of_isFeasiblePWB` | [`Pointwise.lean`](Papers/arxiv_2202_13763/Pointwise.lean) |

Lemma 1 is cited in the paper without proof. Here it is proved in full, by Gaussian sign rounding.

`scalarSystem_regret` in [`Examples.lean`](Papers/arxiv_2202_13763/Examples.lean) applies Theorems 1
and 2 to the scalar system $x_1 = x_0 + u_0 + w_0$, so their hypotheses can be satisfied. On the
same system, `scalarSystem_optCost` computes $J^*(0, 1) = 1/2$, and `scalarSystem_numeric_pos` shows
that the optimal non-causal cost, the worst-case regrets of every causal controller and both optimal
regrets are positive for $x_0 = 0$ (at least $1/2$), and that
$\sigma_{\min}(\operatorname{diag}(1, 2)) > 0$, an instance of `sigmaMin_pos`
($\sigma_{\min}(G) > 0$ for every positive definite $G$), so that none of these infima and suprema
collapses to $0$. `scalarSystem_isTightened` gives a controller, $u_k = -x_k/2$, whose system
response satisfies (21) for $H_x = H_u = 1/2$, $P = 1$ and $x_0 = 1$, with a non-zero closed-loop
state and input sequence.

### Not formalized

- Remark 1 on regret bounds which are sublinear in $T$. It rests on the infinite-horizon problem
  solved in another paper.
- The comparisons with $\mathcal{H}_\infty$ synthesis and with disturbance feedback, and the comment
  on polytopic disturbances (line 373), which are made without a precise statement.
- The numerical example of Section V.

## Formalization Notes

### How the statements are read

- **Minimum over $\mathbf{u}$ in (3) and (18).** The minimum is taken over causal linear controllers
  $\mathbf{u} = \mathcal{K}\mathbf{x}$ with $\mathcal{K}$ block lower triangular, as in Section III-B.
  A minimum over fixed input sequences would be a different problem.
- **System responses.** $\Phi$ in (9), (12) and (19) ranges over *causal* operators, as stated in
  Section III-B. The SDPs do not print this constraint.
- **Minima and maxima.** `optRegret` and `optRegretPWB` are defined as an infimum of suprema.
  The theorems prove that the minima, including those of both SDPs, are attained.
- **Inverse of $\Phi_x$.** $\Phi_x$ is square only if $r = n$. In general $\Phi_x^{-1}$ is read as a
  left inverse, and the theorems prove that it is two-sided if $r = n$. The paper's requirement that
  $\mathcal{E}$ is left invertible is a hypothesis of Theorems 1 and 2. It holds if every $E_k$ is
  left invertible (`LTVSystem.exists_leftInverse_calE`).

### Discrepancies in the source

1. **Sign and $\mathcal{E}$ in (7)** (lines 183–188). The paper prints
   $\mathbf{x} = (\mathbb{I} - \mathcal{Z}(\mathcal{A} - \mathcal{B}\mathcal{K}))^{-1}\boldsymbol\delta$.
   With $\mathbf{u} = \mathcal{K}\mathbf{x}$ and the dynamics (1), the closed loop is
   $\mathbf{x} = (\mathbb{I} - \mathcal{Z}(\mathcal{A} + \mathcal{B}\mathcal{K}))^{-1}\mathcal{E}\boldsymbol\delta$.
   This is the form consistent with the constraint (9), and it is the one proved in
   `LTVSystem.isTrajectory_feedback_iff`.
2. **Norm in the epigraph form of (17)** (line 311). The paper states that
   $\lVert N\rVert^2 \le \gamma$ is equivalent to $N \preceq \gamma\mathbb{I}$ for
   $N = \Phi^\top C\Phi - O$. For positive semidefinite matrices this fails at $N = 2\mathbb{I}$,
   $\gamma = 2$ (`norm_sq_epigraph_counterexample`). The equivalence holds for $\lVert N\rVert \le \gamma$,
   without the square (`LTVSystem.epigraph_iff`). Minimising the norm or its square gives the same
   $\Phi$, so the resulting controller is not affected.
3. **Case $x_0 = 0$** (line 297). The bound $\text{Regret} \le \gamma^* \lVert \mathbf{w}\rVert^2$
   is the case $\omega = 1$. For general $\omega > 0$ the bound is
   $(\gamma^*/\omega)\lVert \mathbf{w}\rVert^2$ (`LTVSystem.regret_le_of_initial_zero`).
4. **Range of $\omega$** (line 143). The paper allows $\omega \in \mathbb{R}$. The proof of Theorem 1
   uses $\mathbf{w} = 0$ as a strictly feasible point, which requires $\omega > 0$. This is a
   hypothesis here.
5. **Trivial disturbances.** Maximising over $\lVert \mathbf{w}\rVert^2 = \omega > 0$ requires
   $T \ge 1$ and $r \ge 1$. These are hypotheses of Theorem 1. Theorem 2 needs only $T \ge 1$.
6. **Dimensions** (lines 194, 218, 323–324). The paper gives $\Phi^w$, $O_2$, $O_3$ and $P$ dimensions
   with $n$ in place of the disturbance dimension $r$. Here $w_k \in \mathbb{R}^r$ and
   $P \in \mathbb{R}^{r \times r}$ throughout.
