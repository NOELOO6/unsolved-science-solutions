# The degree-six coefficient

With the notation and lattice-volume lemma of the [main proof](README.md),
$$N_6(t)\sim \frac{19159}{10}t^5.$$
The body $K_6$ has 16 vertices and 29 facets. Its volume times $5!$ is 229,908. The new point in this calculation is that a divisor first encountered at one generator may have a lower pure power encountered earlier. Keeping two global inequalities on pure powers suffices to account for this effect.

## Lower bound from support patterns

The six squarefree thresholds $T_1,\ldots,T_6$ already belong to $K_6$. To describe the ten additional points, number the variable roles of an exponent shape $\lambda$ starting at zero. Encode a role set by its binary mask. Given a list $U$ of maximal unqualified sets, call a set $S$ qualified if it is contained in none of them. The five coordinates of the proposed lower point count, by degree, the divisors of $x^\lambda$ having qualified support.

| Shape | Maximal unqualified masks | Profile in degrees 1 through 5 |
| --- | --- | --- |
| 4,1,1 | 1,2,4 | 0,3,3,3,3 |
| 3,1,1,1 | 1,2,4,8 | 0,6,7,7,4 |
| 4,1,1 | 2,4 | 1,4,4,4,3 |
| 3,1,1,1 | 2,4,8 | 1,7,8,7,4 |
| 5,1 | 0 | 2,2,2,2,2 |
| 4,2 | 0 | 2,3,3,3,2 |
| 3,3 | 0 | 2,3,4,3,2 |
| 4,1,1 | 0 | 3,4,4,4,3 |
| 2,2,2 | 0 | 3,6,7,6,3 |
| 3,1,1,1 | 0 | 4,7,8,7,4 |

Here is a realization in the limit. Use a word with one independent $q$-valued coordinate for each $u\in U$. For role $i$ use a variable labeled by $i$ and by the subword on those $u$ missing $i$. For each full word take the product of its role variables with the prescribed exponents. Since every $u$ misses some role, all $q^{|U|}$ monomials are distinct, and they all have degree six. For a fixed exponent subvector with support $S$, the resulting divisors have $q^v$ distinct labels, where $v$ is the number of $u$ that fail to contain $S$. Varying the exponent subvector gives disjoint sets of labeled monomials. After division by the type and passage to the limit, precisely the qualified supports contribute one each. Thus the convex hull of these 16 points lies in $K_6$.

## Upper bound with pure-power corrections

Let $p_j$ count the variables whose $j$th pure power occurs in a given ideal. Globally $p_1-p_2\ge0$ and $p_3-p_4\ge0$. Compute the primitive integral supporting forms $(L,b)$ of the proposed lower hull, oriented so $L(v)+b\le0$ inside. For each of its 29 facets, choose nonnegative integers $\alpha,\beta$ as listed in the `CORRECTIONS` table of `degree6.py`; all 18 omitted entries are zero.

For every exponent partition of six and every upward-closed filter of its divisor box, the certificate checks
$$L(\Delta h)+b+\alpha(\Delta p_1-\Delta p_2)+\beta(\Delta p_3-\Delta p_4)\le0.$$
Here $\Delta h$ is the degree-count vector of the filter and $\Delta p_j$ is its number of pure powers of degree $j$. Sum over the successive generators of an arbitrary ideal as in the main proof. The constant becomes $tb$ and the corrections telescope to nonnegative global quantities. Therefore $L(h/t)+b\le0$ for every facet. This places $K_6$ inside the lower hull.

**Finite verification.** The checker computes the actual supporting forms and volume by incrementally triangulating this five-dimensional hull in exact integer and rational arithmetic. For each supporting form and each of the eleven exponent partitions, maximizing the corrected weight of an upward filter is a maximum-closure problem. Join a source to each positive-weight divisor with capacity its weight, and each negative-weight divisor to a sink with capacity its absolute weight. Join every divisor to each immediate multiple with capacity $W+1$, where $W$ is the total positive weight. A minimum cut has capacity at most $W$ and hence its source side is upward closed. For any such cut its capacity is $W$ minus the selected weight. Thus $W$ minus a maximum flow gives the exact maximum weight. The implementation uses integral augmenting paths until the sink is unreachable and checks all 319 resulting inequalities. This certifies the upper bound without enumerating the filters of a six-element Boolean lattice.

Run `python3 degree6.py`. The construction, the global correction signs and the semigroup argument explain why the finite certificate determines the leading coefficient.
