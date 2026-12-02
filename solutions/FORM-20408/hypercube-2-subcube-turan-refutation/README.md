# Negative Resolution of Baber and Talbot's Question 1.2 on Hypercube 2-Subcube Turán Densities

**Problem ID:** `FORM-20408`  
**Source:** R. Baber and J. Talbot, *"Turán problems in the hypercube"*, Section 1 of *A collection of open problems in celebration of Imre Leader's 60th birthday* (eds. D. Ellis and R. Johnson), `arXiv:2310.18163v1` (October 2023), pp. 3–4, **Question 1.2**.

---

## 1. Problem Statement

Let $Q_n$ be the $n$-dimensional hypercube with vertex set $\{0, 1\}^n$. For $0 \le k \le n$, a **$k$-subcube** of $Q_n$ is a sequence $s \in \{0, 1, *\}^n$ having exactly $k$ coordinates equal to $*$ (its *flip-bits*); let $Q_n^k$ denote the set of all $k$-subcubes of $Q_n$, so $|Q_n^k| = \binom{n}{k} 2^{n-k}$. A $d$-subcube $s_d \in Q_n^d$ *contains* a $k$-subcube $s_k \in Q_n^k$ if $s_k(i) = s_d(i)$ for every non-flip-bit $i$ of $s_d$. A subset $S \subseteq Q_n^k$ is **$Q_n^d$-free** if every $s_d \in Q_n^d$ contains at least one $k$-subcube $s_k \notin S$. Define the extremal number and Turán density:
$$\operatorname{ex}_k(n, d) := \max \{ |S| : S \subseteq Q_n^k \text{ is } Q_n^d\text{-free} \}, \qquad \pi_k(d) := \lim_{n \to \infty} \frac{\operatorname{ex}_k(n, d)}{|Q_n^k|}.$$

In Section 1 of Ellis–Johnson (`arXiv:2310.18163v1`, pp. 3–4), Baber and Talbot present two lower-bound constructions for $k = 2$:
1. A balanced-partition construction $D_2^{d+1}$ yielding $\pi_2(d+1) \ge 1 - \frac{1}{d^2}$ (for $d + 1 = 3m + 2$, this gives $1 - \frac{1}{(3m+1)^2}$).
2. A triple-segment modular construction $C_2^{3m+2}$ yielding $\pi_2(3m+2) \ge 1 - \frac{1}{(m+1)^3}$, which beats $D_2^{3m+2}$ for all $m \ge 7$.

They ask (Question 1.2, p. 4):
> **Question 1.2 (Baber–Talbot, 2023).** *The second construction is larger for $m \ge 7$ but it would be interesting to know if there are other constructions that beat both of these. Is $\pi_2(3m + 2) = 1 - \frac{1}{(m + 1)^3}$ for $m \ge 7$?*

---

## 2. Main Result and Method

We answer **Question 1.2 in the negative for every single $m \ge 7$** (and in fact beat $C_2^{3m+2}$ for every $m \ge 1$, and beat both $C_2^{3m+2}$ and $D_2^{3m+2}$ simultaneously for every $m \ge 3$) by a unified two-interval modular construction that combines positional partitioning with asymmetric three-segment modular constraints and drops all cross-interval pairs.

### Theorem (Two-Interval Asymmetric Modular Construction)

For every integer $d \ge 3$, set
$$T := \left\lceil \frac{d}{2} \right\rceil = \left\lfloor \frac{d + 1}{2} \right\rfloor, \qquad a := \left\lfloor \frac{T}{2} \right\rfloor, \qquad b := T - a = \left\lceil \frac{T}{2} \right\rceil, \qquad c := d + 1 - T.$$
Then:
1. **Existence of the Turán density (`tendsto_turanDensity`):** For all $0 \le k \le d$, the sequence $n \mapsto \operatorname{ex}_k(n, d) / |Q_n^k|$ is monotone non-increasing for $n \ge d$, so the limit $\pi_k(d)$ exists.
2. **Exact finite-$n$ lower bound (`twoInterval_exDensity_ge`):** For every $n \ge d \ge 3$, there exists an explicit $Q_n^d$-free family $S_{n, d} \subseteq Q_n^2$ such that
   $$\frac{\operatorname{ex}_2(n, d)}{|Q_n^2|} \ge \frac{|S_{n, d}|}{|Q_n^2|} \ge 1 - \frac{1}{2 a b c}, \qquad \text{hence} \qquad \pi_2(d) \ge 1 - \frac{1}{2 a b c}.$$
3. **Refutation of Baber–Talbot Question 1.2 for all $m \ge 7$ (`baber_talbot_question_1_2_disproved`):** For every integer $m \ge 1$ and $d = 3m + 2$, we have $2 a b c > (m + 1)^3$ (with $\frac{2 a b c}{(m+1)^3} \to \frac{27}{16} = 1.6875$), and for every $m \ge 3$ we also have $2 a b c > (3m + 1)^2$. Consequently:
   $$\pi_2(3m + 2) \ge 1 - \frac{1}{2 a b c} > 1 - \frac{1}{(m + 1)^3} \qquad \text{for all } m \ge 1,$$
   and
   $$\pi_2(3m + 2) > \max\!\left(1 - \frac{1}{(m + 1)^3},\; 1 - \frac{1}{(3m + 1)^2}\right) \qquad \text{for all } m \ge 3.$$
   In particular, at the threshold $m = 7$ ($d = 23$, $T = 12$, $(a, b, c) = (6, 6, 12)$):
   $$\pi_2(23) \ge \frac{863}{864} > \frac{511}{512} = 1 - \frac{1}{8^3} > \frac{483}{484} = 1 - \frac{1}{22^2}.$$

### Proof Overview

Partition the coordinate set $\{0, \dots, n - 1\}$ into two contiguous halves $I_1 = \{0, \dots, h - 1\}$ and $I_2 = \{h, \dots, n - 1\}$ where $h = \lfloor n / 2 \rfloor$. For any length $L \in \mathbb{N}$ and modulus $M \ge 1$, the $M$ residue classes of Hamming weight modulo $M$ partition $\{0, 1\}^L$, so by the pigeonhole principle there exists a least-populated residue $r^*(L, M) \in \{0, \dots, M - 1\}$ with
$$M \cdot \left|\{x \in \{0, 1\}^L : \operatorname{wt}(x) \equiv r^*(L, M) \pmod M\}\right| \le 2^L.$$

For a $2$-subcube $s \in Q_n^2$ with flip-bits $i < j$, let $L_0 = i$, $L_1 = j - i - 1$, $L_2 = n - 1 - j$ be the lengths of the three non-flip-bit segments, and let $w_0(s), w_1(s), w_2(s)$ be the corresponding sums of $1$-bits. Declare $s$ **forbidden** ($s \notin S_{n, d}$) if and only if:
- **Left half ($j < h$):** $w_0(s) \equiv r^*(L_0, a) \pmod a$, $w_1(s) \equiv r^*(L_1, b) \pmod b$, and $w_2(s) \equiv r^*(L_2, c) \pmod c$; or
- **Right half ($h \le i$):** $w_0(s) \equiv r^*(L_0, c) \pmod c$, $w_1(s) \equiv r^*(L_1, b) \pmod b$, and $w_2(s) \equiv r^*(L_2, a) \pmod a$.

Every $2$-subcube with one flip-bit in $I_1$ and one in $I_2$ ($i < h \le j$) is unconditionally retained in $S_{n, d}$.

1. **$Q_n^d$-freeness:** Let $t \in Q_n^d$ have sorted flip-bits $f_0 < f_1 < \dots < f_{d-1}$. Since $k_1 + k_2 = d < 2T$, either $k_1 \ge T$ (so $f_{T-1} < h$) or $k_2 \ge T$ (so $h \le f_{d - T} = f_{c - 1}$).
   - If $f_{T-1} < h$, select flip-bits $i = f_{a-1}$ and $j = f_{T-1}$ (both in $I_1$). The remaining $d - 2$ flip-bits of $t$ split into $a - 1$ before $i$, $b - 1$ between $i$ and $j$, and $c - 1$ after $j$. Assigning $0, \dots, a-1$ (resp. $b-1$, $c-1$) of them to $1$ hits any desired residue modulo $(a, b, c)$, in particular $(r^*(L_0, a), r^*(L_1, b), r^*(L_2, c))$, producing a $2$-subcube $s \subseteq t$ outside $S_{n, d}$.
   - If $h \le f_{c-1}$, symmetrically select $i = f_{c-1}$ and $j = f_{c + b - 1} = f_{d - a}$ (both in $I_2$), leaving $(c - 1, b - 1, a - 1)$ free flip-bits in the three segments, hitting $(r^*(L_0, c), r^*(L_1, b), r^*(L_2, a))$.
2. **Exact finite-$n$ density bound (zero asymptotic error):** For every fixed pair $(i, j)$ with $j < h$ or $h \le i$, the forbidden $2$-subcubes with flip-bits $(i, j)$ form a Cartesian product of three minimum-size residue classes, so their count is at most $\frac{2^{L_0}}{a}\frac{2^{L_1}}{b}\frac{2^{L_2}}{c} = \frac{2^{n-2}}{a b c}$. Summing over all $\binom{h}{2} + \binom{n-h}{2}$ intra-half pairs and using the elementary exact inequality
   $$2\left(\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2}\right) \le \binom{n}{2} \qquad (\forall n \ge 2)$$
   yields $2 a b c \cdot |Q_n^2 \setminus S_{n, d}| \le \binom{n}{2} 2^{n-2} = |Q_n^2|$, hence $|S_{n, d}| / |Q_n^2| \ge 1 - \frac{1}{2abc}$ for every finite $n \ge d$.
3. **Strict improvement over $C_2^{3m+2}$ and $D_2^{3m+2}$:** Reducing $m$ modulo $4$ gives explicit positive cubics showing $2abc > (m+1)^3$ for all $m \ge 1$ and $2abc > (3m+1)^2$ for all $m \ge 3$, establishing $\pi_2(3m+2) \ge 1 - \frac{1}{2abc} > 1 - \frac{1}{(m+1)^3}$ for all $m \ge 1$ (and hence refuting Question 1.2 for every $m \ge 7$).

---

## 3. Limitations and Scope

- **Scope within `arXiv:2310.18163v1`:** The source document is a 14-chapter collection of open problems in combinatorics compiled for Imre Leader's 60th birthday. This work strictly addresses **Section 1, Question 1.2** (Baber and Talbot, p. 4) on $\pi_2(3m+2)$. Conjecture 1.1 ($\pi_k(3) = 3/4$ for $0 \le k \le 2$) and the problems in Sections 2–14 remain open and are not claimed here.
- **Exact value of $\pi_2(3m+2)$:** Our construction establishes the new strict lower bound $\pi_2(3m+2) \ge 1 - \frac{1}{2abc} = 1 - \frac{16 + o(1)}{27 (m+1)^3}$, which disproves the conjectured equality $\pi_2(3m+2) = 1 - \frac{1}{(m+1)^3}$ for every $m \ge 7$ (and beats both $C_2^{3m+2}$ and $D_2^{3m+2}$ for all $m \ge 3$). Determining the exact value of $\pi_2(3m+2)$ (and matching upper bounds) remains open.

---

## 4. Verification and Reproduction

The entire proof is formally verified in Lean 4.36 with Mathlib (complete kernel-checked proofs using standard axioms only) in `HypercubeSubcubeTuranRefutation.lean`, and independently checked via exhaustive finite-$n$ enumeration and exact rational arithmetic in `check.py`.

### Reproduction Commands

```bash
# 1. Exact Python verification (exhaustive Q_n^d-freeness checks & exact bounds m=1..500)
python3 check.py

# 2. Lean 4 compilation and independent kernel recheck
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-20408/hypercube-2-subcube-turan-refutation/HypercubeSubcubeTuranRefutation.lean
```

### Summary of Formalized Theorems (`HypercubeSubcubeTuranRefutation.lean`)

| Theorem | Formal Statement |
|---|---|
| `exDensity_shift_antitone` | For $0 \le k \le d$, $m \mapsto \operatorname{ex}_k(m + d, d) / |Q_{m+d}^k|$ is antitone. |
| `tendsto_turanDensity` | The limit $\pi_k(d) = \lim_{n \to \infty} \operatorname{ex}_k(n, d) / |Q_n^k|$ exists. |
| `twoIntervalSet_free` | The explicit family $S_{n, d} \subseteq Q_n^2$ is $Q_n^d$-free for all $n \ge d \ge 3$. |
| `twoIntervalSet_forbidden_bound` | $2 a b c \cdot |Q_n^2 \setminus S_{n, d}| \le |Q_n^2|$, hence $|S_{n, d}| / |Q_n^2| \ge 1 - \frac{1}{2abc}$ for all $n \ge d \ge 3$. |
| `turanDensity_twoInterval_lower_bound` | $\pi_2(d) \ge 1 - \frac{1}{2 a b c}$ for every $d \ge 3$. |
| `baber_talbot_question_1_2_disproved` | For every $m \ge 1$, $\pi_2(3m+2) \ge 1 - \frac{1}{2abc} > 1 - \frac{1}{(m+1)^3}$ (refuting Question 1.2 for every $m \ge 7$); for every $m \ge 3$, $\pi_2(3m+2) > \max(1 - \frac{1}{(m+1)^3}, 1 - \frac{1}{(3m+1)^2})$; at $m = 7$, $\pi_2(23) \ge 863/864 > 511/512 > 483/484$. |

---

## 5. References

1. R. Baber and J. Talbot, *"Turán problems in the hypercube"*, Section 1 of D. Ellis and R. Johnson (eds.), *A collection of open problems in celebration of Imre Leader's 60th birthday*, `arXiv:2310.18163v1` (2023), pp. 3–4.
2. R. Baber, *"Turán densities of hypercubes"*, `arXiv:1201.3587` (2012).
3. P. Erdős, *"Some problems in graph theory, combinatorial analysis and combinatorial number theory"*, in *Graph Theory and Combinatorics* (B. Bollobás, ed.), Academic Press, 1984, pp. 1–17.
4. E. A. Kostochka, *"Piercing the edges of the $n$-dimensional unit cube"*, *Diskret. Analiz* **28** (1976), 55–64.
