# Recurrence and return probabilities for the Csáki–Földes walk

From $(x,j)\in\mathbb Z^2$ the walk steps to each vertical neighbor with probability $p_j$ and each horizontal neighbor with probability $1/2-p_j$. Assume $0<p_j\le1/2$ and some $p_j<1/2$. Define

$$
h_j=\frac1{2p_j}-1,\qquad \mu_j=\frac1{p_j}=2+2h_j,\qquad
H(r)=\sum_{|j|\le r}h_j .
$$

Write $u_n=\Pr_0(X_{2n}=0)$. These results address the numbered questions in [Csáki and Földes, *Entropy* 26 (2024), 1082](https://doi.org/10.3390/e26121082).

| Question | Result |
| --- | --- |
| 1. Recurrence | Necessary and sufficient series criterion for every sequence of layers, including arbitrarily small vertical probabilities. The proposed converse to (6) fails even for monotone logarithmic weights. |
| 3. Comb returns | A first-excursion proof gives the backbone constant $\sqrt2/\Gamma(1/4)$ for $n^{3/4}u_n$. The exact generating function corrects a factor of two in display (23). The return equivalent below covers all finite combs and all summable horizontal weights. |
| 4–5. Alternating bound (iii) | Given $\sum_{|j|\le r}\mu_j=O(r)$, (iii) holds exactly when at least one layer allows horizontal motion. This includes the hypotheses preceding (iii) in Theorem 15. |
| 6–9. Return constants | Finite one-sided Cesàro means suffice. A formula covers equal positive means, unequal means and a zero mean on either side. It explains the factor two for the half-plane half-comb. |

### The recurrence criterion

The walk is recurrent if and only if

$$
\sum_{r:\,r\ge1,\ H(r)>0}\frac1{\sqrt{rH(r)}}=\infty .
$$

Only finitely many initial radii can have zero horizontal weight. In the excluded case of zero weight everywhere the walk stays on its vertical line and is recurrent. The criterion requires neither a positive lower bound on $p_j$ nor regularity of $H$. For example take $h_j=(\log(2+|j|))^\beta$, $\beta>0$. Then $H(r)\asymp r(\log r)^\beta$ and recurrence holds exactly for $\beta\le2$. The square cutset series (6) in the source is comparable to $\sum 1/[r(\log r)^\beta]$. Every $1<\beta\le2$ therefore disproves its proposed converse.

### Return probabilities

If the one-sided limits $a_\pm=\lim_{r\to\infty}r^{-1}\sum_{j=1}^r h_{\pm j}$ exist and are finite, and $a_++a_->0$, then

$$
u_n\sim \frac{\mu_0}{2\pi(\sqrt{a_+}+\sqrt{a_-})}\frac1n .
$$

In the source notation $a_\pm=\gamma_{1,2}-1$. At equal positive means this recovers the periodic and periodic-like theorems under a single Cesàro hypothesis. For the standard square lattice $(a_+,a_-,\mu_0)=(1,1,4)$ the coefficient is $1/\pi$. For the half-plane half-comb it is $(1,0,4)$, giving $2/\pi$. The two half-line conductances add. Removing horizontal motion from one side removes its leading contribution.

If instead $0<H=\sum_jh_j<\infty$, then

$$
u_n\sim \frac{\mu_0}{2^{3/2}\sqrt H\,\Gamma(1/4)}\,n^{-3/4}.
$$

Finite combs have $H=A_K$ in the source notation. In particular, the observation level enters through its reversible weight $\mu_0$. An infinite set of active layers with summable weights is allowed. The two displayed return equivalents leave room for other behavior when both Cesàro means vanish and $H=\infty$.

## Horizontal Fourier transform and vertical energy

The reversible measure is $\mu_j$ at every vertex of height $j$. Edge conductances equal one vertically and $h_j$ horizontally. Kill the walk on reaching $|j|=M+1$. The chance of leaving this finite set of heights in a bounded number of steps has a positive uniform lower bound for each fixed $M$, by following a vertical path. Thus the killed Green series converges for $0\le z\le1$. Horizontal Fourier transformation of $I-zP$ gives $z\,\mathrm{diag}(\mu)^{-1}A$, where

$$
A=-\Delta_D+\mathrm{diag}(\lambda h_j+s\mu_j),\qquad
\lambda=2(1-\cos\theta),\qquad s=z^{-1}-1 .
$$

Here $-\Delta_D$ has diagonal 2 and adjacent entries $-1$, with the two exterior voltages held at zero. Write $q_j=\lambda h_j+s\mu_j$. The diagonal inverse $g_M(q)=(A^{-1})_{00}$ is the reciprocal of the minimum of

$$
\mathcal E_q(f)=\sum_j|f(j+1)-f(j)|^2+\sum_j q_j|f(j)|^2,\qquad f(0)=1.
$$

Indeed the normalized zero-column of $A^{-1}$ minimizes the energy by completing the square around it. The minimizer is real. Enlarging the strip increases $g_M$ to $g$, the reciprocal of the infimum over finitely supported profiles. Fourier inversion and monotone exhaustion give

$$
G(z)=\sum_{n\ge0}u_n z^{2n}
=\frac{\mu_0(1+s)}{2\pi}\int_{-\pi}^{\pi}g(\lambda h+s\mu)\,d\theta . \tag{1}
$$

This also holds with extended values at $s=0$. All odd-time return probabilities vanish by lattice parity. Irreducibility follows by moving vertically to an active layer, so divergence of $G(1)$ is equivalent to recurrence.

For $s=0$ and $\lambda>0$, set $R=\min\{r\ge1:\lambda r H(r)\ge1\}$. For a profile of energy $E$, Cauchy–Schwarz gives $|f(j)-1|^2\le |j|E$. If $E<1/(4R)$, then $f(j)>1/2$ on $[-R,R]$, forcing $E\ge\lambda H(R)/4\ge1/(4R)$. Conversely for $R\ge2$ the tent $(1-|j|/R)_+$ has gradient energy $2/R$ and potential energy at most $\lambda H(R-1)<1/(R-1)\le2/R$. Consequently

$$
R/4\le g(\lambda h)\le4R\qquad(R\ge2).
$$

For $R=1$ the same upper bound suffices. For small $|\theta|$, $R\ge2$ because $h_j$ is finite at each site. For $r\ge1$ the event $R>r$ is exactly $\lambda r H(r)<1$. Integrate the identity $R=1+\sum_{r\ge1}{\bf1}_{R>r}$. Since $\lambda\asymp\theta^2$ on $[-\pi,\pi]$, the measure of the $r$th set is comparable to $\min(1,(rH(r))^{-1/2})$, with measure $2\pi$ when $H(r)=0$. This proves the criterion through (1). Working first with finite strips avoids any assumption of globally bounded conductances.

The same estimates give the size of the Green function killed at height $M+1$. Replace $R$ by $\min(R,M+1)$. If the boundary is reached before the mass threshold, a path from 0 to a zero boundary gives $E\ge1/(M+1)$, and the same tent inside the boundary gives the opposite inequality. Hence, for fixed layers and $M$ tending to infinity, the truncated Green function is comparable to $1+\sum_{r\le M,\,H(r)>0}(rH(r))^{-1/2}$. The constants can absorb the initial radii and the bounded-away-from-zero frequencies. In particular the critical logarithm-squared example has growth comparable to $\log\log M$.

## Verification and references

[Return asymptotics and the comb normalization](RETURNS.md) · [The alternating condition for the vertical chain](PARITY.md)

The Lean certificate proves the finite path voltage inequality, the weighted threshold lower bound, the exact series-resistor completion of squares and the one-layer bound used at the negative spectral edge. The analytic passage to the infinite walk, homogenization and Tauberian arguments are proved in the manuscripts. The Python checker compares 972 exact rational strip inverses with direct matrix inversion, checks ten return probabilities by exact enumeration and checks 28 scaled resolvents in explicitly solvable media.

- [Csáki and Földes, source and numbering of the questions](https://doi.org/10.3390/e26121082)
- [Csáki, Földes and Révész, earlier recurrence and transience results](https://arxiv.org/abs/1501.02966)
- [Csáki and Földes, periodic-like return theorem](https://arxiv.org/abs/2302.10041)
- [Csáki and Földes, half-plane half-comb return theorem](https://arxiv.org/abs/2009.11767)
- [Bertacchi and Zucca, original comb Green function](https://arxiv.org/abs/math/0008042)
- [Brémont, recurrence criteria for stratified walks under uniform transition hypotheses](https://perso.math.u-pem.fr/bremont.julien/julien_fichiers/Fichiers/stratif.pdf)
- [Tourigny, continued fractions for discrete strings](https://arxiv.org/abs/1101.2989)
- [Catalog audit identifying the unspecified collection of targets](https://github.com/Okidoki9903/unsolved-science/pull/1998)
