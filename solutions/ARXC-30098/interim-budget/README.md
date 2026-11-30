# Optimal deterministic budget-balanced mechanisms under Bayesian incentives

Conitzer asks for the complexity of deterministic welfare maximization and lists variants that substitute Bayes–Nash incentives, interim participation, or weak budget balance. For every combination the welfare-threshold decision problem is strongly NP-complete. The same two-agent instance works for all eight combinations. Its types are independent and uniform, the seller has only two types, and all utilities are polynomially bounded integers. The upper bound even allows deficit in individual profiles if the expected budget balances. [Problem statement](https://arxiv.org/abs/2610.08795)

The proof uses the independent-set construction underlying the earlier dominant-strategy submission. The new step is to bound **interim** payments by combining the buyer's ability to imitate an edge report with the low-cost seller's ability to imitate a high-cost seller. Neither inequality requires pointwise incentives or participation. A large welfare gap ensures that this aggregated constraint still recovers the integer independence number. The dominant-strategy, ex-post participation case was already solved. [Conitzer's proof](https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_vince.pdf) · [O'Donnell and ChatGPT proof](https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_ryan_plus_chatgpt.pdf) · [Earlier catalog reduction](https://github.com/Okidoki9903/unsolved-science/pull/802)

## Instance and optimum

Let a simple graph have $n$ vertices, $e$ edges, and independence number $\alpha$. Set $D=4(n+e+1)$. There is a no-trade outcome and one trade outcome per vertex. The buyer has one type per vertex and edge. A vertex type values its own outcome at $2D$. An edge type values either endpoint at $D+1$. All other values are zero. The seller has two equally likely costs, $L=D$ and $H=2D-1$, incurred on any trade. Both agents value no trade at zero. Multiply expected welfare by $2(n+e)$, the number of equally likely profiles. In these units the optimum is

$$
Dn+e+\alpha.
$$

Under weak budget balance, subtract burned money from gross welfare as in the source. The upper bound below applies to gross welfare and the lower bound burns zero. All transfers may have arbitrary rational signs and magnitudes.

## An attainable menu

Choose an independent set $I$. For a low-cost seller, offer each vertex outcome at price $H$ if its vertex lies in $I$, and $L$ otherwise. A vertex buyer receives its own outcome. Each edge buyer receives an endpoint outside $I$, which exists by independence. For a high-cost seller only vertices in $I$ are offered, at price $H$. Only their own vertex types trade. Every other buyer gets no trade for zero. All payments go from the buyer to the seller.

For each seller report the buyer receives a utility-maximizing menu choice, so truthful reporting is dominant and participation holds ex post. Against any buyer report, the seller either faces the same trade and price for both reports, or faces only a low-report trade at $L$, or gets no trade either way. Truthfulness is dominant for the seller, too. Gross welfare is $Dn+e+|I|$. Choosing a maximum independent set proves the lower bound for every variant.

## Upper bound under the weakest requirements

Consider a deterministic allocation reaching gross welfare at least $Dn+e$. The sum of the unconstrained profilewise maxima is $Dn+e+n$. Missing a low-cost vertex's own trade loses at least $D$ against this sum. Serving a low edge at a non-endpoint loses $D+1$, serving a high edge at any endpoint loses $D-2$, and assigning a wrong high-cost vertex outcome (or a non-endpoint high edge outcome) loses at least $2D-1$. All exceed $n$. Thus every low vertex trades correctly, every low edge trades at an endpoint or takes no trade, and only the corresponding vertex buyers can trade at high cost. This step uses welfare alone. In particular, transfers at a no-trade profile may be nonzero.

Let $s$ be the number of high-cost sales and $q$ the number of low-cost sales. Call a vertex exposed if some low-cost edge receives its outcome. Write $p$ for the number of unexposed vertices and $h$ for the number of low-cost edges left unserved. Then $q=n+e-h$. Among the unexposed vertices every internal edge was unserved. Removing one endpoint of each such edge leaves an independent set, hence $p-h\le\alpha$.

For a buyer type $i$ let $P_i$ be its **sum of charges** over the two seller types. Let $R_L,R_H$ be the seller's sums of receipts over buyer types. Independence and uniformity give the following inequalities directly from interim expectations after clearing their denominators.

1. High-cost seller participation requires $R_H\ge Hs$. Low-cost seller incentive compatibility requires $R_L-Lq\ge R_H-Ls$. Thus total seller receipts are at least $Lq+(2H-L)s$.
2. An edge buyer's interim participation bounds its charge by $L+1$ if served, and by zero otherwise. A vertex buyer $v$ that is served at high cost has indicator $s_v=1$ and otherwise $s_v=0$. Its interim participation bounds its charge by $2D(1+s_v)$.
3. For an exposed vertex choose an edge $j$ whose low-cost allocation is $v$. If the vertex reports $j$, it receives $v$ at low cost and no trade at high cost. Buyer incentive compatibility gives $2D(1+s_v)-P_v\ge 2D-P_j$. Consequently $P_v\le L+1+2D s_v$.

Summing gives total buyer charges at most $Lq+Dp+n+e+2Ds$. Expected no-deficit requires these charges to cover total seller receipts. With $L=D$ and $H=2D-1$, cancellation gives

$$
D(s-p)\le n+e+2s\le3n+e<D.
$$

Integrality therefore forces $s\le p$. Gross welfare is $Dn+e-h+s\le Dn+e+\alpha$. This proves the claimed optimum. Extra agents with one type and zero intrinsic utility can be added for any fixed larger agent count. Their interim participation requires nonnegative total transfers to them, so the same aggregate payment bound applies.

The reduction recovers an independent-set decision threshold by adding the known baseline and dividing by the polynomial number of profiles. All numerical inputs have polynomial magnitude. For fixed agent count a deterministic outcome table has polynomial size. Once guessed, all incentive, participation, budget and welfare tests are a rational linear feasibility problem of polynomial size, establishing membership in NP. As a further consequence there is no fully polynomial-time approximation scheme unless P=NP. Such a scheme with inverse-polynomial relative error below the inverse of twice the unnormalized upper bound would distinguish adjacent integer optimum values on these instances.

## Independent checks

[InterimBudget.lean](InterimBudget.lean) proves the seller receipt inequality, the exposed buyer charge inequality, their combination, integral rounding, and the final welfare bound. The graph construction and mechanism-to-inequality steps are proved above.

Run `python3 check.py`. For five graphs the checker searches **all** deterministic outcome tables that could reach the baseline, pruning only with the sum of unconstrained remaining profile maxima. For each fixed table, interim buyer IC has the form $P_i\le P_j+v_i(i)-v_i(j)$, where $v_i(j)$ sums gross utilities from reporting $j$. Individual rationality gives $P_i\le v_i(i)$. Shortest paths from these upper bounds give the simultaneously greatest feasible charges, or detect infeasibility via a negative cycle. Apply the same algorithm to seller *charges*. Expected no-deficit is feasible exactly when the two maximal totals sum to a nonnegative number, since any per-type expected charges can be implemented in this relaxed model. The checker independently calculates the graph independence number and tests the lower-bound menu against every unilateral deviation at every profile.
