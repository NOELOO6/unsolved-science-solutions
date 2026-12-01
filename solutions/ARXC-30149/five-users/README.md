# Exact Optimality of Recursive Splitting for Five Anonymous Users on a Slotted Capture Channel

## Abstract

We prove that Michael J. Neely's recursive splitting protocol is globally optimal for five initially anonymous users contending on a slotted multiple-access channel until a single user transmits successfully. In [arXiv:2110.09638](https://arxiv.org/pdf/2110.09638), Neely conjectured that recursive splitting minimizes the expected time to first capture for every population size $N$, established optimality for $N \in \{1, 2, 3, 4, 6\}$, and singled out $N = 5$ as unresolved. We close the $N = 5$ case by proving the matching converse over **all** admissible adaptive protocols—including protocols with arbitrary history dependence, full retention of all earlier cohorts, and persistent independent private randomness per user.

The optimal expected time to capture is Neely's achievable value $z_5 \approx 2.155752$ slots (reported by Neely as $2.15575$), attained at a unique algebraic transmission probability $p_5^* \approx 0.238639$ (reported by Neely as $0.238640$). Along the way, we determine the exact optimal value of the two-cohort state of sizes $(2, 3)$ to be $z_3 \approx 1.787955$, proving that allowing both cohorts to transmit simultaneously cannot improve upon silencing the pair and running the optimal three-user protocol on the triple.

The proof combines three ingredients: (i) an analysis-only conditioning argument on the full finite history matrix of past actions, which preserves per-user independence and within-cohort symmetry for arbitrary persistent private randomness; (ii) a three-level potential function and optional-stopping bound reducing global optimality to a single two-variable Bellman inequality on $[0, 1]^2$; and (iii) an exact rational Bernstein-polynomial certification of that inequality over three strips of $[0, 1]$, verified in pure Python (`fractions.Fraction`) alongside Lean 4 algebraic reductions. This solution is **merged** on Unsolved Science as the sole resolution of `ARXC-30149` ([PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354), merged 30 November 2026). The general conjecture for $N \ge 7$ remains open.

---

## 1. Introduction and Status Across Population Sizes

Consider $N$ initially indistinguishable (anonymous) users sharing a slotted multiple-access channel. At each discrete slot $t = 1, 2, \dots$, every user independently decides whether to transmit ($1$) or remain silent ($0$) based on the common public feedback from previous slots and its own persistent private random tape (independent across users). The process terminates at the first slot $T$ in which **exactly one** user transmits; the objective is to minimize $\mathbb{E}[T]$.

Neely [1] studied this capture problem and conjectured that recursive splitting—where symmetric users transmit with a common probability, restart on $0$ or $N$ transmitters, immediately succeed on $1$ transmitter, isolate a known singleton on $N - 1$ transmitters, and otherwise discard one side of a nontrivial split to recurse on a smaller cohort—achieves the global infimum of $\mathbb{E}[T]$ for every $N \ge 1$.

| Population size $N$ | Optimal expected slots | Status | Attribution |
| :---: | :---: | :--- | :--- |
| $N = 1$ | $1$ | Proved optimal | Neely [1] |
| $N = 2$ | $2$ | Proved optimal | Neely [1] |
| $N = 3$ | $z_3 \approx 1.787955$ | Proved optimal | Neely [1] |
| $N = 4$ | $z_4$ | Proved optimal | Neely [1] |
| $N = 5$ | $z_5 \approx 2.155752$ | **Proved optimal** | **This work** ([Unsolved Science PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354), merged 2026-11-30) |
| $N = 6$ | $z_6$ | Proved optimal | Neely [1] |
| $N \ge 7$ | Conjectured $z_N$ | Open | Neely [1] |

For $N = 5$, the sole obstruction left open by Neely was whether an adaptive protocol reaching a split into two cohorts of sizes $2$ and $3$ could beat $z_3$ by letting *both* cohorts transmit simultaneously with distinct probabilities $(p, q) \in (0, 1)^2$ instead of silencing the pair.

**Main Theorem.** *Every admissible protocol for $N = 5$ initially anonymous users—allowing arbitrary memory, time-dependent rules, full retention of all prior cohorts, persistent independent private randomness per user, and any public feedback determined by past user actions—satisfies $\mathbb{E}[T] \ge z_5$, matching Neely's recursive splitting protocol. Moreover, starting from two distinguishable anonymous cohorts of sizes $2$ and $3$, the exact minimum expected number of slots to first capture over all admissible protocols is $z_3$.*

---

## 2. Three-User Value and the Two-Cohort $(2, 3)$ Bellman Inequality

Let $z := z_3$ denote the optimal expected capture time for three initially anonymous users, proved optimal and attained by recursive splitting in [1]. When three symmetric users each transmit independently with probability $q \in (0, 1)$, let

$$A(q) := q^3 + (1 - q)^3, \qquad S(q) := 3q(1 - q)^2$$

denote the probabilities of a uniform outcome ($0$ or $3$ transmitters, causing a restart) and of immediate capture ($1$ transmitter), respectively. On the complementary event of $2$ transmitters—which has probability $3q^2(1-q) = 1 - A(q) - S(q)$—the unique silent user is publicly identified and transmits alone on the next slot for remaining cost $1$. Solving $z = 1 + A(q) z + (1 - A(q) - S(q))$ gives the exact three-user value

$$z = \inf_{0 < q < 1} \frac{2 - A(q) - S(q)}{1 - A(q)}.$$

Evaluating this ratio at the rational point $q = 103/250$ yields the exact rational upper bound

$$1 \le z \le Z := \frac{20{,}303{,}569}{11{,}355{,}750} \approx 1.7879549127,$$

which lies within $5.2 \times 10^{-9}$ of the exact algebraic value $z_3 \approx 1.7879549076$. Rearranging the defining infimum and extending to $q \in \{0, 1\}$ by continuity gives the base inequality

$$2 - z + (z - 1) A(q) - S(q) \ge 0 \qquad \text{for all } q \in [0, 1].$$

Now consider a two-cohort state consisting of a cohort of $2$ users transmitting independently with probability $p \in [0, 1]$ and a cohort of $3$ users transmitting independently with probability $q \in [0, 1]$. Define

$$Q(p, q) := \big(p^2 + (1 - p)^2\big) A(q), \qquad S_*(p, q) := 2p(1 - p)(1 - q)^3 + (1 - p)^2 S(q).$$

Here $Q(p, q)$ is the probability that **neither cohort splits** (so the total number of transmitters lies in $\{0, 2, 3, 5\}$ and the $(2, 3)$ partition persists), while $S_*(p, q)$ is the probability of **immediate capture** (exactly $1$ transmitter overall). Because these events correspond to disjoint transmitter counts, they are mutually exclusive, and $0 \le Q(p, q) \le 1$.

### Lemma 1 (Exact Two-Cohort Drift Inequality)

*For all $(p, q) \in [0, 1]^2$, the two-cohort Bellman drift function satisfies*

$$F(p, q, z) := 2 - z + (z - 1) Q(p, q) - S_*(p, q) \ge 0.$$

**Proof.** We partition the domain $[0, 1]^2$ into three strips in $q$, separated at $q_1 := 81/200$ and $q_2 := 9/20$.

#### Step 1: Monotonicity in $z$ and the Outer Strips

Because $Q(p, q) \le 1$ and $z \le Z$, the identity

$$F(p, q, z) - F(p, q, Z) = (Z - z)\big(1 - Q(p, q)\big) \ge 0$$

(proved in [CohortBound.lean](CohortBound.lean), theorem `rational_upper_suffices`) shows that $F(p, q, Z) \ge 0$ implies $F(p, q, z) \ge 0$ everywhere on $[0, 1]^2$.

For fixed $Z$, $F(p, q, Z)$ is a bivariate polynomial of bidegree at most $(2, 3)$ in $(p, q)$. On any subrectangle $[a, b] \times [c, d] \subseteq [0, 1]^2$, write $F(p, q, Z)$ in the tensor-product Bernstein basis of bidegree $(2, 3)$:

$$F(p, q, Z) = \sum_{i=0}^{2} \sum_{j=0}^{3} c_{ij}\, B_{i,2}\!\left(\frac{p - a}{b - a}\right) B_{j,3}\!\left(\frac{q - c}{d - c}\right), \qquad B_{k,n}(u) := \binom{n}{k} u^k (1 - u)^{n - k}.$$

Because $B_{i,2}(u) \ge 0$ and $B_{j,3}(v) \ge 0$ sum to $1$ on $[0, 1]$, positivity of all $12$ Bernstein coefficients $c_{ij}$ certifies $F(p, q, Z) \ge \min_{i,j} c_{ij} > 0$ throughout the entire rectangle, including all points strictly between sample nodes.

Moreover, a univariate polynomial $P$ of degree at most $2$ (resp. $3$) on $[0, 1]$ is uniquely determined by its equidistant samples $(s_0, s_1, s_2) = (P(0), P(1/2), P(1))$ (resp. $(s_0, s_1, s_2, s_3) = (P(0), P(1/3), P(2/3), P(1))$), with exact Bernstein control coefficients

$$(c_0, c_1, c_2) = \left(s_0,\; 2s_1 - \frac{s_0 + s_2}{2},\; s_2\right),$$

$$(c_0, c_1, c_2, c_3) = \left(s_0,\; \frac{2v - w}{18},\; \frac{2w - v}{18},\; s_3\right), \quad v := 27s_1 - 8s_0 - s_3,\quad w := 27s_2 - s_0 - 8s_3.$$

Applying this exact rational transform row-by-row and then column-by-column in [check_drift.py](check_drift.py) certifies both outer strips with zero floating-point arithmetic:
- **Left strip ($q \in [0, 81/200]$):** a cover by $11$ dyadic subrectangles has every tensor Bernstein coefficient at least $\frac{2{,}493{,}951{,}983}{11{,}628{,}288{,}000{,}000} \approx 2.145 \times 10^{-4} > 0$.
- **Right strip ($q \in [9/20, 1]$):** the single rectangle $[0, 1] \times [9/20, 1]$ already has all $12$ tensor Bernstein coefficients at least $\frac{6{,}630{,}221}{1{,}009{,}400{,}000} \approx 6.568 \times 10^{-3} > 0$.

#### Step 2: Central Strip via Exact $p$-Factorization

Near the optimal three-user probability $q_3^* \approx 0.411972 \in [81/200, 9/20]$, the function $F(0, q, z)$ touches zero, so $F(p, q, Z)$ takes slightly negative values near $(0, q_3^*)$ and cannot be bounded directly at $Z$. Instead, define the edge polynomial

$$D(q, z) := -2(z - 1) A(q) - 2(1 - q)^3 + 2 S(q).$$

Direct algebraic expansion (verified in [CohortBound.lean](CohortBound.lean), theorem `central_identity`) gives the exact factorization

$$F(p, q, z) - F(0, q, z) = p\big[(1 - p) D(q, z) + p S(q)\big].$$

Because $F(0, q, z) = 2 - z + (z - 1) A(q) - S(q) \ge 0$ for all $q \in [0, 1]$ and $S(q) \ge 0$, it suffices (`central_bound` in [CohortBound.lean](CohortBound.lean)) to verify $D(q, z) \ge 0$ on $[81/200, 9/20]$. Since $A(q) \ge 0$ and $z \le Z$, we have $D(q, z) \ge D(q, Z)$. On $[81/200, 9/20]$, the four degree-$3$ Bernstein coefficients of $D(q, Z)$ are all strictly positive, with minimum $\frac{133{,}190{,}747}{56{,}778{,}750{,}000} \approx 2.346 \times 10^{-3} > 0$ ([check_drift.py](check_drift.py)).

| Region in $q$ | Certified quantity | Subdivisions | Exact rational Bernstein lower bound | Decimal bound |
| :--- | :---: | :---: | ---: | ---: |
| $[0, 81/200]$ | $F(p, q, Z)$ | $11$ rectangles | $2{,}493{,}951{,}983 / 11{,}628{,}288{,}000{,}000$ | $2.145 \times 10^{-4}$ |
| $[81/200, 9/20]$ | $D(q, Z)$ | $1$ interval | $133{,}190{,}747 / 56{,}778{,}750{,}000$ | $2.346 \times 10^{-3}$ |
| $[9/20, 1]$ | $F(p, q, Z)$ | $1$ rectangle | $6{,}630{,}221 / 1{,}009{,}400{,}000$ | $6.568 \times 10^{-3}$ |

Combining all three strips proves $F(p, q, z) \ge 0$ on $[0, 1]^2$. $\square$

---

## 3. From One Slot to Arbitrary Adaptive Protocols

### Achievability of $z_5$

For five initially anonymous users executing a symmetric first-slot transmission with probability $p \in (0, 1)$:
- $0$ or $5$ transmitters (probability $p^5 + (1 - p)^5$): all users act identically, so the protocol restarts from the five-user state;
- $1$ transmitter (probability $5p(1 - p)^4$): capture occurs immediately (remaining cost $0$);
- $2$ or $3$ transmitters (probability $10p^2(1 - p)^3 + 10p^3(1 - p)^2$): the users split into cohorts of sizes $2$ and $3$; silencing the pair and running the optimal three-user protocol on the triple achieves remaining expected time $z_3$;
- $4$ transmitters (probability $5p^4(1 - p)$): the unique silent user is isolated and transmits alone on the next slot (remaining cost $1$).

Solving the resulting fixed-point equation yields Neely's achievable expected time

$$z_5 := \inf_{0 < p < 1} \frac{1 + z_3\big[10p^2(1 - p)^3 + 10p^3(1 - p)^2\big] + 5p^4(1 - p)}{1 - p^5 - (1 - p)^5}.$$

Because the objective is continuous on $(0, 1)$ and diverges to $+\infty$ as $p \to 0^+$ or $p \to 1^-$, the infimum is attained at an interior point $p_5^* \in (0, 1)$.

### Lemma 2 (Action-Matrix Conditioning Preserves Independence and Cohort Symmetry)

*Fix any admissible protocol for five initially anonymous users with independent, identically distributed persistent private random tapes $(\omega_1, \dots, \omega_5)$ and any public feedback rule determined by past actions. For any slot $t \ge 0$ and any finite binary action matrix $M \in \{0, 1\}^{5 \times t}$ having positive probability prior to first capture, conditional on the event $\mathcal{E}_M$ that the first $t$ slots produce action matrix $M$:*

1. *The five private random tapes $(\omega_1, \dots, \omega_5)$ remain mutually independent.*
2. *Any two users whose rows in $M$ are identical have the same conditional law for their private tape, and therefore transmit in slot $t + 1$ independently with the same conditional probability.*

**Proof.** Fixing the full action matrix $M \in \{0, 1\}^{5 \times t}$ deterministically fixes the entire sequence of public feedback symbols $(y_1, \dots, y_t)$ observed by all users through slot $t$. Under any protocol, user $i$'s action in slot $s \le t$ is a deterministic function of $(\omega_i, y_1, \dots, y_{s-1})$. Consequently, the event $\mathcal{E}_M$ factors as an intersection of five separate conditions, one on each private tape:

$$\mathcal{E}_M = \bigcap_{i=1}^{5} \big\{\omega_i \in \Omega_i(M)\big\},$$

where $\Omega_i(M)$ is the set of tape realizations that produce row $i$ of $M$ when fed the deterministic feedback sequence $(y_1, \dots, y_t)$. Since the unconditional law of $(\omega_1, \dots, \omega_5)$ is a product of five identical marginals, conditioning on a product event $\prod_{i=1}^5 \Omega_i(M)$ of positive probability yields a product conditional law whose $i$-th marginal depends only on $\Omega_i(M)$—and hence only on row $i$ of $M$. In particular, users with identical action rows have identically distributed, mutually independent conditional actions in slot $t + 1$. Note that this conditioning is purely an analytical tool and grants the users no additional observations. $\square$

### Theorem 1 (Global Optimality for Five Users and Exact $(2, 3)$ Value)

*Every admissible protocol starting from five initially anonymous users satisfies $\mathbb{E}[T] \ge z_5$, and every admissible protocol starting from two distinguishable cohorts of sizes $2$ and $3$ satisfies $\mathbb{E}[T] \ge z_3$.*

**Proof.** At each time $t \ge 0$, if capture has not yet occurred ($T > t$), partition the five users into cohorts according to equality of their past action rows in the realized matrix $M_t \in \{0, 1\}^{5 \times t}$. Define a bounded adapted potential $V_t$ by:
- $V_t = 0$ if capture has already occurred ($T \le t$);
- $V_t = z_5$ if $T > t$ and the cohort partition is $\{5\}$ (all rows identical);
- $V_t = z_3$ if $T > t$ and the cohort partition is $\{2, 3\}$;
- $V_t = 1$ for every other live cohort partition (namely $\{4, 1\}$, $\{3, 1, 1\}$, $\{2, 2, 1\}$, $\{2, 1, 1, 1\}$, or $\{1, 1, 1, 1, 1\}$).

We verify the one-slot supermartingale / Bellman inequality

$$V_t \le 1 + \mathbb{E}[V_{t+1} \mid M_t]$$

on every live history matrix $M_t$ of positive probability (i.e., with $T > t$):

**Case 1: Single cohort $\{5\}$ ($V_t = z_5$).** By Lemma 2, all five users transmit independently in slot $t + 1$ with a common conditional probability $p \in [0, 1]$. If $p \in (0, 1)$, the resulting next-slot partition is $\{5\}$ on $0$ or $5$ transmitters, capture ($V_{t+1} = 0$) on $1$ transmitter, $\{2, 3\}$ on $2$ or $3$ transmitters, and $\{4, 1\}$ ($V_{t+1} = 1$) on $4$ transmitters. Rearranging the defining infimum for $z_5$ yields

$$z_5 \le 1 + \big(p^5 + (1 - p)^5\big) z_5 + \big(10p^2(1 - p)^3 + 10p^3(1 - p)^2\big) z_3 + 5p^4(1 - p) = 1 + \mathbb{E}[V_{t+1} \mid M_t].$$

At the endpoints $p \in \{0, 1\}$, no split occurs and $V_{t+1} = z_5$, so $z_5 \le 1 + z_5$ holds trivially.

**Case 2: Two cohorts $\{2, 3\}$ ($V_t = z_3$).** By Lemma 2, the pair transmits independently with conditional probability $p \in [0, 1]$ and the triple independently with conditional probability $q \in [0, 1]$, mutually independently across all five users. If neither cohort splits (probability $Q(p, q)$), the partition remains $\{2, 3\}$ and $V_{t+1} = z_3$; if exactly one user transmits (probability $S_*(p, q)$), capture occurs and $V_{t+1} = 0$; on every remaining outcome (probability $1 - Q(p, q) - S_*(p, q)$), at least one cohort splits strictly, refining $\{2, 3\}$ to a strictly finer partition with potential $V_{t+1} = 1$. Thus the required inequality is

$$z_3 \le 1 + Q(p, q) z_3 + \big(1 - Q(p, q) - S_*(p, q)\big),$$

which is algebraically equivalent to $F(p, q, z_3) \ge 0$ (verified in [CohortBound.lean](CohortBound.lean), theorem `bellman_bound`), proved for all $(p, q) \in [0, 1]^2$ in Lemma 1.

**Case 3: All other live partitions ($V_t = 1$).** Since $V_{t+1} \ge 0$, the inequality $1 \le 1 + \mathbb{E}[V_{t+1} \mid M_t]$ holds immediately.

Consequently, on the event $\{T > t\}$, we have $V_t \le \mathbf{1}_{T > t} + \mathbb{E}[V_{t+1} \mid M_t]$, while on $\{T \le t\}$ both sides vanish. Taking expectations and telescoping over $t = 0, 1, \dots, L - 1$ yields, for every integer $L \ge 1$,

$$\mathbb{E}[V_0] \le \sum_{t=0}^{L-1} \mathbb{P}(T > t) + \mathbb{E}[V_L \mathbf{1}_{T > L}] = \mathbb{E}[\min(T, L)] + \mathbb{E}[V_L \mathbf{1}_{T > L}].$$

If $\mathbb{E}[T] = \infty$, the desired lower bound holds trivially. If $\mathbb{E}[T] < \infty$, then $\mathbb{P}(T > L) \to 0$ as $L \to \infty$, and because $0 \le V_L \le \max(z_5, z_3, 1) = z_5$, we have $\mathbb{E}[V_L \mathbf{1}_{T > L}] \le z_5 \mathbb{P}(T > L) \to 0$. By monotone convergence, $\mathbb{E}[\min(T, L)] \to \mathbb{E}[T]$, yielding $\mathbb{E}[T] \ge \mathbb{E}[V_0]$.

Starting from five anonymous users gives $V_0 = z_5$, proving $\mathbb{E}[T] \ge z_5$. Starting from two distinguishable cohorts of sizes $2$ and $3$ gives $V_0 = z_3$, proving $\mathbb{E}[T] \ge z_3$ (matching achievability by silencing the pair). $\square$

---

## 4. Algebraic Specification and Uniqueness of the Optimal Probabilities

Both $z_3$ and $z_5$ are uniquely specified algebraic numbers whose optimizing transmission probabilities are unique interior roots.

### Three Users

Substituting the odds variable $u := q / (1 - q) \in (0, \infty)$ into $(2 - A(q) - S(q)) / (1 - A(q))$ gives the rational function

$$R_3(u) = \frac{1 + 3u + 6u^2 + u^3}{3u + 3u^2}.$$

Differentiating, the numerator of $R_3'(u)$ is

$$3\big(u^4 + 2u^3 + 3u^2 - 2u - 1\big).$$

Its coefficient sequence $(+1, +2, +3, -2, -1)$ exhibits exactly one sign change, and it evaluates to $-1 < 0$ at $u = 0$ and tends to $+\infty$ as $u \to \infty$. By Descartes' rule of signs, $R_3(u)$ has a unique positive critical point $u_3^* \approx 0.7005983367$, giving the unique optimal probability $q_3^* = u_3^* / (1 + u_3^*) \approx 0.4119716700$ and exact optimal value $z_3 = R_3(u_3^*) \approx 1.7879549076$.

### Five Users

Substituting $t := p / (1 - p) \in (0, \infty)$ into the five-user objective gives

$$R_5(t; z) = \frac{N(t; z)}{D(t)} := \frac{1 + 5t + 10(1 + z)t^2 + 10(1 + z)t^3 + 10t^4 + t^5}{5t + 10t^2 + 10t^3 + 5t^4}.$$

Swapping $p \leftrightarrow 1 - p$ (equivalently $t \leftrightarrow 1/t$) preserves both the denominator $1 - p^5 - (1 - p)^5$ and the middle term $10p^2(1 - p)^3 + 10p^3(1 - p)^2$, whereas the four-transmitter penalty $5p^4(1 - p)$ is strictly smaller for $p < 1/2$ than for $1 - p > 1/2$. Therefore every global minimizer satisfies $0 < p < 1/2$, i.e., $0 < t < 1$.

To prove uniqueness on $(0, 1)$, let $H(t; z) := N'(t; z) D(t) - N(t; z) D'(t)$ be the derivative numerator of $R_5(t; z)$, and apply the Möbius bijection $t = v / (1 + v)$ mapping $v \in (0, \infty)$ onto $t \in (0, 1)$. The cleared polynomial

$$P(v; z) := (1 + v)^8 H\!\left(\frac{v}{1 + v};\, z\right) = \sum_{k=0}^{8} c_k(z)\, v^k$$

has coefficients $c_k(z)$ that are affine functions of $z$:

| Degree $k$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $c_k(1)$ | $-5$ | $-60$ | $-260$ | $-500$ | $-275$ | $+540$ | $+1080$ | $+780$ | $+225$ |
| $c_k(2)$ | $-5$ | $-60$ | $-210$ | $-100$ | $+975$ | $+2440$ | $+2480$ | $+1180$ | $+225$ |
| Sign on $z \in [1, 2]$ | $-$ | $-$ | $-$ | $-$ | varies | $+$ | $+$ | $+$ | $+$ |

For every $z \in [1, 2]$ (in particular for $z = z_3 \in [1, Z]$), coefficients $c_0, c_1, c_2, c_3$ are strictly negative while $c_5, c_6, c_7, c_8$ are strictly positive. Regardless of the sign of $c_4(z)$, the sequence $(c_0(z), \dots, c_8(z))$ has **exactly one** sign change. By Descartes' rule of signs, $P(v; z_3)$ has a unique positive root $v_5^*$, hence $R_5(t; z_3)$ has a unique critical point on $(0, 1)$, where its derivative changes sign from negative to positive.

Numerically, this unique algebraic optimizer is $t_5^* \approx 0.3134378717$, corresponding to

$$p_5^* = \frac{t_5^*}{1 + t_5^*} \approx 0.2386392828, \qquad z_5 = R_5(t_5^*; z_3) \approx 2.1557516247,$$

matching Neely's reported values $p \approx 0.238640$ and $z_5 \approx 2.15575$ and establishing their global optimality over all admissible protocols.

---

## 5. Verification Breakdown and Reproducing the Certificates

| Component | Verification method | Scope and artifacts |
| :--- | :--- | :--- |
| Algebraic drift identities & Bellman reduction | **Lean 4 (Mathlib)** | [CohortBound.lean](CohortBound.lean): `central_identity`, `central_bound`, `rational_upper_suffices`, `bellman_bound`. |
| Positivity of $D(q, Z)$ and $F(p, q, Z)$ on all 3 strips | **Exact rational Python** (`fractions.Fraction`) | [check_drift.py](check_drift.py): zero floating-point arithmetic; certifies central interval ($1$ cubic), left strip ($11$ rectangles), and right strip ($1$ rectangle). |
| Action-matrix conditioning, optional stopping, Descartes uniqueness | **Analytic proof** | Sections 3–4 above. |
| Population sizes $N \ge 7$ | **Open** | Outside the scope of this work; Neely's general conjecture for $N \ge 7$ remains open. |

To replay the exact rational Bernstein certificate using only the Python 3 standard library:

```sh
python3 check_drift.py
```

Observed output:

```text
Middle strip edge lower bound: 133190747/56778750000
q in [0,81/200]: 11 rectangles, lower bound 2493951983/11628288000000
q in [9/20,1]: 1 rectangles, lower bound 6630221/1009400000
```

---

## References

1. M. J. Neely, *Repeated Games, Optimal Channel Capture, and Open Problems for Slotted Multiple Access* (introduction and §§IV–V), [arXiv:2110.09638](https://arxiv.org/pdf/2110.09638).
2. Unsolved Science submission and merged resolution of `ARXC-30149` (merged 30 November 2026), [PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354).
3. Local verification artifacts in this directory: [CohortBound.lean](CohortBound.lean) and [check_drift.py](check_drift.py).
