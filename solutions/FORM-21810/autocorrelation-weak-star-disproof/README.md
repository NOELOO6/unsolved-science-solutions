# Complete Disproof of Conjecture 4.1 (and Definition 4.2 Ill-Posedness + Besicovitch Repair) of Terauds (2013) (`FORM-21810`)

## Problem Statement

In her 2013 paper *The Inverse Problem of Pure Point Diffraction — Examples and Open Questions* (*Journal of Statistical Physics* **152** (2013), 954–968; `arXiv:1303.3260v2`), Venta Terauds investigated how to extend the definition of autocorrelation $\mu \circledast \widetilde{\mu}$ from translation-bounded measures to tempered distributions via weak-$\ast$ limits in $\mathcal{S}(\mathbb{R}^d)'$. To ensure consistency with the classical volume-averaged autocorrelation
$$\mu \circledast \widetilde{\mu} := \lim_{R \to \infty} \frac{\mu|_{B_R} * \widetilde{\mu|_{B_R}}}{\lambda(B_R)}, \qquad B_R := \{x \in \mathbb{R}^d : \|x\|_2 \le R\},$$
Terauds posed **Conjecture 4.1** (Section 4, p. 14):

> **Conjecture 4.1.** *Let $\{\mu_n\} \subseteq \mathcal{S}(\mathbb{R}^d)'$ be a sequence of uniformly translation bounded measures, each possessing a natural autocorrelation, such that the weak-$\ast$ limit, $\mu$, of $\{\mu_n\}$ in $\mathcal{S}(\mathbb{R}^d)'$ is also a translation bounded measure. Then for all $f \in \mathcal{S}(\mathbb{R}^d)$,*
> $$(\mu \circledast \widetilde{\mu})(f) = \lim_{n \to \infty} (\mu_n \circledast \widetilde{\mu_n})(f).$$

She then proposed **Definition 4.2** (p. 15) defining the autocorrelation of a weak-$\ast$ limit tempered distribution $T = \lim_{n \to \infty} \mu_n$ by $(T \circledast \widetilde{T})(f) := \lim_{n \to \infty} (\mu_n \circledast \widetilde{\mu_n})(f)$.

We **completely disprove Conjecture 4.1 in every dimension $d \ge 1$** — and prove that **Definition 4.2 is ill-defined** — across three distinct, increasingly stringent counterexample classes, and simultaneously establish a **quantitative positive repair theorem** identifying the exact topology (Besicovitch $B^1$ / uniform $L^\infty$ convergence) in which autocorrelation is continuous. All results are completely formalized and machine-checked in Lean 4.36 with zero `sorry` and standard axioms only.

---

## Proof Method

All theorems are proved directly against Mathlib's genuine Schwartz space $\mathcal{S}(E, \mathbb{R})$, standard Lebesgue measure `volume`, and closed Euclidean balls $B_R = \mathrm{closedBall}(0, R)$ (`AutocorrelationWeakStarDisproof.lean`).

### 1. Master Fubini–Shift Identity (`volumeAvgAutocorr_withDensity`)

For any finite-dimensional real inner product space $E$, any bounded nonnegative measurable density $g : E \to [0, M]$, any $R > 0$, and any continuous integrable $f : E \to \mathbb{R}$ (in particular every $f \in \mathcal{S}(E, \mathbb{R})$), Fubini's theorem on the compact product $B_R \times B_R$ followed by translation invariance $x \mapsto z + y$ and a second Fubini swap yields the exact representation:
$$\mathrm{volumeAvgAutocorr}(g\,\lambda, R, f) = \int_E f(z) \left(\frac{1}{\lambda(B_R)} \int_{B_R} \mathbf{1}_{B_R}(z + y)\, g(z + y)\, g(y)\, dy\right) dz.$$

### 2. Disproof of Conjecture 4.1 & Ill-Posedness of Definition 4.2 in Every Dimension $d \ge 1$ (`conjecture41_disproof_all_dimensions`, `definition42_ill_defined_all_dimensions`)

On $E = \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) for any $d \ge 1$, set
$$\mu_n := \bigl(1 + \mathbf{1}_{\|x\|_2 \ge n}\bigr)\,\lambda_{\mathbb{R}^d}, \qquad \mu := \lambda_{\mathbb{R}^d}.$$
- **Uniform translation boundedness:** $\mu_n(t + K) \le 2\,\lambda_{\mathbb{R}^d}(K)$ for all compact $K$, $t \in \mathbb{R}^d$, and $n \in \mathbb{N}$.
- **Weak-$\ast$ limit in $\mathcal{S}(\mathbb{R}^d)'$:** For every $x \in \mathbb{R}^d$, $1 + \mathbf{1}_{\|x\|_2 \ge n} = 1$ for all $n > \|x\|_2$; by Dominated Convergence against $2|f(x)| \in L^1$, $\mu_n(f) \to \lambda_{\mathbb{R}^d}(f)$ for all $f \in \mathcal{S}(\mathbb{R}^d)$.
- **Exact natural autocorrelations:** For every $z \in \mathbb{R}^d$ and $R \ge \|z\|_2$, $B_{R - \|z\|_2} \subseteq B_R \cap (B_R - z) \subseteq B_R$, so scaling of Haar measure gives $(1 - \|z\|_2/R)^d \le \frac{\lambda(B_R \cap (B_R - z))}{\lambda(B_R)} \le 1 \to 1$, yielding $\lambda_{\mathbb{R}^d} \circledast \widetilde{\lambda_{\mathbb{R}^d}} = \lambda_{\mathbb{R}^d}$. For $\mu_n$, the defect from the constant density $2$ is supported inside the fixed ball $B_n$ of finite volume, contributing at most $6\,\lambda(B_n)/\lambda(B_R) = O(R^{-d}) \to 0$; Dominated Convergence gives $\mu_n \circledast \widetilde{\mu_n} = 4\,\lambda_{\mathbb{R}^d}$ identically for every $n \in \mathbb{N}$.
- **Discrepancy & ill-posedness:** Taking the explicit smooth compactly supported bump function $\varphi \in \mathcal{S}(\mathbb{R}^d)$ with $\varphi \ge 0$, $\varphi|_{B_{1/8}} \equiv 1$, and $\mathrm{supp}(\varphi) = B_{1/4}$ (`witnessSchwartz`), we have $\int \varphi > 0$, hence
  $$\lim_{n \to \infty} (\mu_n \circledast \widetilde{\mu_n})(\varphi) = 4 \int \varphi \neq \int \varphi = (\mu \circledast \widetilde{\mu})(\varphi).$$
  Comparing $\mu_n$ with the constant sequence $\nu_n \equiv \lambda_{\mathbb{R}^d}$ (both converging weak-$\ast$ to $\lambda_{\mathbb{R}^d}$) proves Definition 4.2 is ill-defined in every dimension $d \ge 1$.

### 3. Strictly Positive $C^\infty$ Periodic Pure-Point-Diffractive Counterexample (`conjecture41_disproof_smooth_periodic_1d`)

To rule out the objection that Conjecture 4.1 fails only because a defect is pushed to spatial infinity, consider on $\mathbb{R}$ the strictly positive, $C^\infty$, $2\pi(n + 1)$-periodic measures
$$\mu_n := \left(2 - \cos\!\left(\frac{x}{n + 1}\right)\right) dx.$$
Each $\mu_n$ is strictly bounded between $1\,dx$ and $3\,dx$ (uniformly translation bounded, locally uniformly convergent to $\lambda$, and pure-point diffractive with a 3-point Bragg spectrum $\{0, \pm \frac{1}{2\pi(n+1)}\}$). Expanding the product of cosines via the product-to-sum identity and integrating over $[a, b] = [-R, R] \cap [-R - z, R - z]$ via the Fundamental Theorem of Calculus proves
$$\mu_n \circledast \widetilde{\mu_n} = \left(4 + \frac{1}{2}\cos\!\left(\frac{z}{n + 1}\right)\right) dz \xrightarrow{n \to \infty} \frac{9}{2}\,\lambda \neq \lambda = \lambda \circledast \widetilde{\lambda}.$$

### 4. Purely Atomic Unweighted Delone-Set Dirac Comb Counterexample (`conjecture41_disproof_delone_dirac_comb_1d`)

To confirm that Conjecture 4.1 also fails for the physical crystal/quasicrystal models (unweighted Delone-set Dirac combs) motivating Terauds (2013), consider on $\mathbb{R}$:
$$\mu_n := \delta_{\mathbb{Z}} + \sum_{|k| \ge n} \delta_{k + 1/2}, \qquad \mu := \delta_{\mathbb{Z}}.$$
Every $\mu_n$ is supported on a Delone set (packing radius $1/2$, covering radius $1$) and satisfies $\mu_n \le \delta_{\frac{1}{2}\mathbb{Z}}$ (uniformly translation bounded). Using Schwartz rapid decay ($\sum_{j \in \mathbb{Z}} |f(j/2)| < \infty$), $\mu_n \to \delta_{\mathbb{Z}}$ weak-$\ast$ in $\mathcal{S}(\mathbb{R})'$. Exact finite pair-difference reindexing proves $\delta_{\mathbb{Z}} \circledast \widetilde{\delta_{\mathbb{Z}}} = \delta_{\mathbb{Z}}$ and $\delta_{\frac{1}{2}\mathbb{Z}} \circledast \widetilde{\delta_{\frac{1}{2}\mathbb{Z}}} = 2\,\delta_{\frac{1}{2}\mathbb{Z}}$, while the finite defect of at most $2n$ points between $\mu_n$ and $\delta_{\frac{1}{2}\mathbb{Z}}$ vanishes at rate $O(R^{-1})$, yielding $\mu_n \circledast \widetilde{\mu_n} = 2\,\delta_{\frac{1}{2}\mathbb{Z}}$ for all $n$. On the bump function $\varphi \in \mathcal{S}(\mathbb{R})$ supported in $(-1/4, 1/4)$ with $\varphi(0) = 1$,
$$(\mu_n \circledast \widetilde{\mu_n})(\varphi) = 2 \neq 1 = (\delta_{\mathbb{Z}} \circledast \widetilde{\delta_{\mathbb{Z}}})(\varphi).$$

### 5. Quantitative Positive Repair Theorem (`volumeAvgAutocorr_besicovitch_bound`, `besicovitch_autocorr_continuity_repair`, `uniform_autocorr_continuity_repair`)

Applying the triangle inequality and translation invariance to the Master Fubini–Shift Identity proves the exact quantitative estimate in every dimension $d \ge 1$:
$$\bigl|\mathrm{volumeAvgAutocorr}(g_1\,\lambda, R, f) - \mathrm{volumeAvgAutocorr}(g_2\,\lambda, R, f)\bigr| \le 2 M \|f\|_{L^1} \cdot \frac{1}{\lambda(B_R)} \int_{B_R} |g_1(x) - g_2(x)|\,dx.$$
Taking $R \to \infty$ proves that autocorrelation IS weak-$\ast$ continuous whenever uniformly bounded densities converge in the **Besicovitch $B^1$ seminorm** (and in particular under uniform $L^\infty$ convergence). All three counterexamples fail Conjecture 4.1 precisely because weak-$\ast$ convergence in $\mathcal{S}'$ is strictly local and allows non-vanishing Besicovitch $B^1$ distance ($1$ in both continuous families, and density $1$ in the Delone family), directly explaining why subsequent work by Strungaru & Terauds (2016) replaced weak-$\ast$ limits by uniform-topology convergence on $\mathcal{S}'_\infty$.

---

## Limitations and Scope

- **Completely resolved in this submission:** **Conjecture 4.1** of Terauds (2013) is completely disproved in every dimension $d \ge 1$ (`conjecture41_disproof_all_dimensions`), along with strengthened 1D disproofs for strictly positive $C^\infty$ periodic finite-spectrum measures (`conjecture41_disproof_smooth_periodic_1d`) and purely atomic unweighted Delone-set Dirac combs (`conjecture41_disproof_delone_dirac_comb_1d`). **Definition 4.2** is proved ill-defined in every dimension $d \ge 1$ (`definition42_ill_defined_all_dimensions`), and a quantitative positive repair is proved for Besicovitch $B^1$ and uniform $L^\infty$ convergence in every dimension $d \ge 1$ (`besicovitch_autocorr_continuity_repair`, `uniform_autocorr_continuity_repair`).
- **Scope of the positive repair theorem:** Our positive repair theorem is formalized for absolutely continuous translation-bounded measures with uniformly bounded nonnegative densities $g_n, g \in L^\infty(\mathbb{R}^d)$; extending the quantitative Besicovitch stability inequality to general signed Radon measures or translation-bounded tempered distributions (as in Strungaru & Terauds 2016) requires working with smoothed convolutions $\mu_n * \psi$ and is outside the scope of this formalization.
- **Broad conceptual question NOT claimed solved:** Terauds (2013) also closes (p. 16) by echoing Bombieri and Taylor's open-ended conceptual question *"which distributions of matter diffract?"* — characterizing the complete class of all tempered distributions possessing a diffraction measure remains an open program beyond Conjecture 4.1 and Definition 4.2.

---

## Verification and Reproduction

- **Lean 4.36 formal proof:** [`AutocorrelationWeakStarDisproof.lean`](AutocorrelationWeakStarDisproof.lean) — complete machine-checked proof of all five main theorems (`conjecture41_disproof_all_dimensions`, `definition42_ill_defined_all_dimensions`, `conjecture41_disproof_smooth_periodic_1d`, `conjecture41_disproof_delone_dirac_comb_1d`, `volumeAvgAutocorr_besicovitch_bound`, `besicovitch_autocorr_continuity_repair`, and `uniform_autocorr_continuity_repair`), with zero `sorry`, zero custom axioms, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Python verification script:** [`check.py`](check.py) — exact `fractions.Fraction` verification of the finite pair-difference reindexing and Delone-comb discrepancy ($2 \neq 1$), plus numerical checks of the $d$-dimensional ball ratios, periodic trigonometric autocorrelation decomposition ($9/2 \neq 1$), and Besicovitch $B^1$ stability bound.

To reproduce all verification checks:

```bash
python3 solutions/FORM-21810/autocorrelation-weak-star-disproof/check.py
python3 tools/lean_check.py --require-compile --require-kernel-recheck solutions/FORM-21810/autocorrelation-weak-star-disproof/AutocorrelationWeakStarDisproof.lean
```

---

## References

1. V. Terauds, *The Inverse Problem of Pure Point Diffraction — Examples and Open Questions*, Journal of Statistical Physics **152** (2013), 954–968. Preprint: [`arXiv:1303.3260v2`](https://arxiv.org/abs/1303.3260)
2. N. Strungaru and V. Terauds, *Diffraction Theory and Almost Periodic Distributions*, Journal of Statistical Physics **164** (2016), 1183–1216. Preprint: [`arXiv:1603.04796`](https://arxiv.org/abs/1603.04796)
3. A. Hof, *On diffraction by aperiodic structures*, Communications in Mathematical Physics **169** (1995), 25–43.
4. D. Lenz and R. V. Moody, *Stationary processes with pure point diffraction*, Ergodic Theory and Dynamical Systems **37** (2017), 2597–2642. Preprint: `arXiv:1111.3617`
5. M. Baake and U. Grimm, *Aperiodic Order. Vol. 1: A Mathematical Invitation*, Cambridge University Press, Cambridge, 2013.
