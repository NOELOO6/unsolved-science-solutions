# FORM-20696: Regularized (Ridge, Lasso, and Elastic-Net) Mixtures of Multiple Regression Equations

## Statement & Problem Context

In *The mixture of multiple regression equations: open problems* (*Matematychni Studii* **63**(2), 2025, pp. 221–224, `doi:10.30970/ms.63.2.221-224`), T. Ya. Yeleyko and O. A. Yarova study mixtures of regime-specific ordinary least squares (OLS) regression equations
$$Y = \sum_{r=1}^k p_r Y_r + \varepsilon, \qquad p_r = \frac{n_r}{n} \ge 0, \quad \sum_{r=1}^k p_r = 1,$$
and pose the following open problems (p. 224):

> *Open Problems.* Extend the construction and mathematical theory of mixtures of multiple regression equations beyond OLS to the three primary shrinkage and variable-selection estimators: **Ridge regression**, **Lasso regression**, and the **Elastic Net**.

This solution provides a complete, Lean 4 kernel-verified (`leanchecker` rechecked, complete kernel-checked proofs, standard axioms only) mathematical theory of Ridge, Lasso, and Elastic-Net mixtures of multiple regression equations, together with an exact rational audit of Proposition 1 and the 3-regime profit benchmark in Yeleyko & Yarova (2025).

## Method & Main Theorems

All results are formalized in [RegularizedRegressionMixtures.lean](RegularizedRegressionMixtures.lean) under a unified Elastic-Net objective
$$L_{X,y}^{\lambda_1,\lambda_2}(\beta) = \frac{1}{2}\|y - X\beta\|_2^2 + \lambda_1\|\beta\|_1 + \frac{\lambda_2}{2}\|\beta\|_2^2$$
recovering OLS ($\lambda_1=\lambda_2=0$), Ridge ($\lambda_1=0,\lambda_2>0$), Lasso ($\lambda_1>0,\lambda_2=0$), and Elastic Net ($\lambda_1>0,\lambda_2>0$):

1. **Unified KKT Optimality & Global Uniqueness (`elasticNet_kkt_iff_global_min`, `elasticNet_excess_lower_bound`, `elasticNet_unique_minimizer`):**
   - Exact first-order subgradient KKT equivalence and quadratic excess lower bound $L(\beta') - L(\beta) \ge \frac{1}{2}\|X(\beta'-\beta)\|_2^2 + \frac{\lambda_2}{2}\|\beta'-\beta\|_2^2$.
   - Global uniqueness of every Ridge and Elastic-Net regime estimator whenever $\lambda_2 > 0$, even under rank-deficient or high-dimensional (`m > n`) regime designs.
2. **Closed-Form Ridge Existence, Positive Definiteness, & Commutativity (`ridgeGram_det_ne_zero`, `ridgeEst_is_unique_min`, `ridge_commutes_with_mixture`):**
   - Proves $X^T X + \lambda_2 I_m$ is strictly positive definite and invertible for all $\lambda_2 > 0$, yielding $\hat{\beta}_{\text{Ridge}}(X,\lambda_2,y) = (X^T X + \lambda_2 I_m)^{-1} X^T y$.
   - Proves **exact commutativity** on a shared design $X$: $\sum_r p_r \hat{\beta}_{\text{Ridge}}(X,\lambda_2,y^{(r)}) = \hat{\beta}_{\text{Ridge}}(X,\lambda_2,\sum_r p_r y^{(r)})$.
3. **Exact Soft-Thresholding, Universal Zero-Sparsity Threshold, & Zou–Hastie Grouping (`ortho_elasticNet_exact_solution`, `elasticNet_zero_iff_below_threshold`, `elasticNet_grouping_bound`, `mixture_grouping_bound`):**
   - Proves exact closed-form coordinatewise soft-thresholding $\hat{\beta}_j = S_{\lambda_1}((X^T y)_j)/(c+\lambda_2)$ for orthogonal designs $X^T X = c I_m$.
   - Proves the universal zero-solution criterion $\hat{\beta} = 0 \iff \|X^T y\|_\infty \le \lambda_1$ and its mixture vanishing corollary `mixture_vanishes_above_max_threshold`.
   - Proves the general Zou–Hastie correlated-predictor grouping bound $|\hat{\beta}_{j_1} - \hat{\beta}_{j_2}| \le \frac{1}{\lambda_2}\|y\|_2 \|X_{:,j_1} - X_{:,j_2}\|_2$ and lifts it to Elastic-Net mixtures.
4. **Structural Laws & Exact Commutativity Dichotomy (`mixture_support_subset`, `mixture_l1_le`, `mixture_sqNorm_le`, `block_disjoint_mixture_formula`, `lasso_noncommutativity_witness`, `elasticNet_noncommutativity_witness`, `ridge_heterogeneous_noncommutativity`, `lasso_collinear_nonunique_vs_elasticNet_unique`):**
   - Proves support union containment, $\ell_1$ and $\ell_2^2$ norm contraction, and exact block-disjoint decoupling $\hat{\beta}_{\text{mix},j} = p_{\text{owner}(j)} \hat{\beta}^{(\text{owner}(j))}_j$.
   - Establishes **strict non-commutativity** of two-stage mixing vs. pooled estimation for Lasso ($\frac{1}{2} \neq 0$), Elastic Net ($\frac{1}{4} \neq 0$), and heterogeneous-Gram Ridge ($\frac{13}{20} \neq \frac{5}{7}$).
   - Proves the exact collinearity separation: on $X=[1,1], y=[2], \lambda_1=1$, Lasso admits a continuum of minimizers $\{(\theta, 1-\theta) : \theta \in [0,1]\}$ while Elastic Net ($\lambda_2=1$) uniquely selects $(\frac{1}{3}, \frac{1}{3})$.
5. **Statistical Variance Correction, Hoerl–Kennard MSE Dominance, & Benchmark Audit (`mixture_error_variance_bounds`, `ridge_mixture_mse_strictly_dominates_ols`, `yeleyko_yarova_2025_example_audit`):**
   - Proves $1/k \le \sum_r p_r^2 \le 1$ with **strict inequality $< 1$** for every non-degenerate mixture, correcting Proposition 1's claim that $\varepsilon = \sum p_r \varepsilon_r \sim N(0,1)$ when $\varepsilon_r \stackrel{\text{i.i.d.}}{\sim} N(0,1)$.
   - Proves the general Hoerl–Kennard existence theorem: for every orthogonal $k$-regime mixture with noise variance $\sigma^2 > 0$, there exists an explicit $\lambda_2^* > 0$ such that for all $\lambda_2 \in (0, \lambda_2^*)$, the Ridge mixture strictly dominates the OLS mixture in total MSE.
   - Audits Yeleyko & Yarova's 3-regime profit example (pp. 223–224): $\sum p_r^2 = \frac{19}{50} = 0.38 < 1$, and the exact $X_1$ mixture coefficient is $+27/20 = +1.35$ (not $-1.35$ as printed on p. 224).

## Limitations & Scope

- The closed-form soft-thresholding formula (`ortho_elasticNet_exact_solution`) and the explicit Hoerl–Kennard MSE dominance proof (`ridge_mixture_mse_strictly_dominates_ols`) are proved for orthogonal regime designs $X^{(r)T} X^{(r)} = c_r I_m$; general non-orthogonal designs still enjoy our full KKT characterization, global uniqueness ($\lambda_2 > 0$), closed-form Ridge normal equation (`ridgeEst`), exact zero-threshold, and Zou–Hastie grouping bounds.
- This formalization addresses linear multiple regression mixtures with known regime partition weights $p_r$ as formulated in Proposition 1 and p. 224 of Yeleyko & Yarova (2025); nonlinear regression mixtures with unknown latent mixing concentrations (Maiboroda et al., Ref. [1–3]) and finite-sample asymptotic normality of random-design Lasso/Elastic-Net mixtures remain natural directions for subsequent empirical and theoretical work.

## Reproduction

Run the exact rational Python verification suite (pure stdlib):
```bash
python3 solutions/FORM-20696/regularized-regression-mixtures/check.py
```

Verify the Lean 4 formalization with full compilation and `leanchecker` kernel recheck:
```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck solutions/FORM-20696/regularized-regression-mixtures/RegularizedRegressionMixtures.lean
```

## References

1. T. Ya. Yeleyko and O. A. Yarova, *The mixture of multiple regression equations: open problems*, Matematychni Studii **63**(2) (2025), 221–224. `https://doi.org/10.30970/ms.63.2.221-224`
2. A. E. Hoerl and R. W. Kennard, *Ridge regression: biased estimation for nonorthogonal problems*, Technometrics **12**(1) (1970), 55–67.
3. R. Tibshirani, *Regression shrinkage and selection via the lasso*, J. Roy. Stat. Soc. Ser. B **58**(1) (1996), 267–288.
4. H. Zou and T. Hastie, *Regularization and variable selection via the elastic net*, J. Roy. Stat. Soc. Ser. B **67**(2) (2005), 301–320.
