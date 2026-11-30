# Two questions about unique occurrences in permutation intervals

In the classical permutation pattern poset, $a\le b$ means a subsequence of $b$ has the same relative order as $a$. The interval contains distinct permutations. Occurrences count index sets, so several occurrences can represent one interval element. Write $\mu$ for the Möbius function and $\Delta(a,b)$ for the order complex of the **open** interval.

**Results.** For every integer $u\ge1$, the magnitude of $\mu(a,b)$ is unbounded on pairs with exactly $u$ occurrences of $a$ in $b$. There are also pairs with one occurrence and $\mu=1$ whose open interval fails to have the homotopy type of a sphere. These give negative answers to Question 29 and Question 31(3) of Burstein, Jelínek, Jelínková and Steingrímsson, restated in §§5.1–5.2 of the catalog source. [Questions 29 and 31](https://arxiv.org/abs/1102.1611) · [Catalog source](https://arxiv.org/abs/1210.7320)

## A multiplicative example

Take the following ordinary permutations, written as lists to allow entries above nine.

```text
a = [6,2,5,1,3,4]
b = [14,5,2,8,11,7,9,10,3,12,1,6,13,4]
```

Among the $\binom{14}{6}$ position sets, exactly one realizes $a$, at positions $1,4,5,6,7,8$. The interval has 180 elements. Here are the two ingredients needed to verify the Möbius calculation by rank.

| Relative rank | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Elements | 1 | 3 | 9 | 26 | 52 | 52 | 28 | 8 | 1 |
| Sum of $\mu(a,x)$ | 1 | −3 | 5 | −10 | 26 | −36 | 22 | −8 | **3** |

Start with $\mu(a,a)=1$. At each higher element take the negative sum of the values at its **distinct** proper subpatterns that contain $a$. The code below implements this recurrence in two ways. For example, the sums through rank seven add to $-3$, giving the last value.

Let $a^{\oplus r}$ and $b^{\oplus r}$ be direct sums of $r$ copies, so later blocks have larger values. Every intermediate element of $[a,b]$ starts with its largest letter. Indeed its occurrence of $a$ inside $b$ must use the first letter of $b$. Hence every such element is sum-indecomposable. Each copy of $a$ in a direct-sum embedding lies in one upper block. Two disjoint copies cannot use the same upper block because $a$ occurs there exactly once. Consequently the $r$ copies occupy their respective blocks and the complete lower pattern has one occurrence. Every intermediate word is a direct sum of $r$ elements of $[a,b]$. Unique decomposition at sum cuts and the same block argument for comparisons identify the interval with $[a,b]^r$. In the comparison argument, each source factor contains a copy of $a$ and each target factor embeds into $b$, so two source factors cannot land in one target factor.

The Möbius function of a product is the product of the Möbius functions. The defining sums over rectangular principal ideals factor, giving this identity directly. The resulting endpoints therefore have exactly one occurrence and Möbius value $3^r$.

**Every prescribed multiplicity.** The following padding argument allows mixed factors. For a finite list of nonempty intervals $[s_i,t_i]$, choose $N>\max_i |t_i|$, and put $H(w)=I_N\ominus w$, where the increasing prefix of length $N$ lies above every letter of $w$. An increasing subsequence of length $N$ cannot cross this skew cut or fit on the right, so it must be exactly the full prefix. Hence $[H(s_i),H(t_i)]$ is order-isomorphic to $[s_i,t_i]$, preserving endpoint occurrence counts. Every intermediate element is sum-indecomposable because it has a nonempty high prefix and a nonempty low suffix. In the direct sum of the padded intervals, each source factor therefore stays inside one target factor and uses its whole increasing marker. Distinct factors occupy distinct targets in order. This proves the product isomorphism for the mixed intervals and multiplies their occurrence counts.

For $u\ge2$, append the factor $[D_{u-1},D_u]$ to $r$ copies of the first interval before padding, with $D_j$ decreasing of length $j$. This rank-one interval has $u$ occurrences and Möbius value $-1$. The product has exactly $u$ occurrences and Möbius value $-3^r$.

## A unique occurrence whose order complex is not a sphere

```text
s = [1,3,4,5,2]
t = [7,10,1,3,4,5,2,9,12,6,11,8]
```

The unique occurrence is at positions $3,4,5,6,7$. There are 76 interval elements. The sums of $\mu(s,x)$ by rank are $1,-2,2,-3,8,-11,4,1$. In particular the reduced Euler characteristic of $\Delta(s,t)$ is $\mu(s,t)=1$.

Here is a short topological obstruction using a single flag. Keep the unique occurrence and choose a subset of the seven optional letters. Standardization sends this Boolean lattice to $[s,t]$, preserving rank and order. The order complex of the proper Boolean lattice is the barycentric subdivision of the boundary of a 6-simplex. Over $\mathbb F_2$, the sum of its maximal simplices is a 5-cycle. Its image under the induced simplicial map is a cycle. One of its target simplices has coefficient one, as the following flag shows. At each step delete the indicated **one-based position in the current word** and standardize.

| Current word | Position |
| --- | ---: |
| 7 10 1 3 4 5 2 9 12 6 11 8 | 1 |
| 9 1 3 4 5 2 8 11 6 10 7 | 7 |
| 8 1 3 4 5 2 10 6 9 7 | 7 |
| 8 1 3 4 5 2 6 9 7 | 7 |
| 7 1 3 4 5 2 8 6 | 7 |
| 7 1 3 4 5 2 6 | 1 |
| 1 3 4 5 2 6 | 6 |

The final word is $s$. In each row exactly one single-letter deletion gives the next word. Reading from the fixed top word therefore gives exactly one lift of the entire flag. The six interior words specify the target 5-simplex. There are no 6-simplices since the rank difference is seven. The image cycle is thus nonzero in reduced $H_5$. A sphere with nonzero $H_5$ must have dimension five, but a 5-sphere has reduced Euler characteristic $-1$. This proves the obstruction.

As a separate check, direct enumeration of all chains and reduction of the ordinary simplicial boundary matrices over $\mathbb F_2$ give the following values. The first map in the boundary row is the augmentation.

| Dimension | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Simplices | 74 | 886 | 3,786 | 7,229 | 6,331 | 2,074 |
| Boundary rank | 1 | 73 | 813 | 2,973 | 4,256 | 2,073 |
| Reduced Betti number | 0 | 0 | 0 | 0 | **2** | **1** |

## Reproducing the results

Run `python3 check.py` and `python3 homology.py`. The first enumerates ordinary one-letter deletions of actual permutations. The second builds the order complex and reduces its boundary columns by exact binary elimination. The mathematical obstruction above needs only the flag and Euler characteristic.

`OccurrenceBound.lean` checks the ordinary occurrence counts, the unique deletion flag, the finite Möbius equations and the integer sum identity used for products. Its table checks use a different encoding. Keep all mandatory letters and encode the remaining selected letters by their relative value ranks, which side of the position cut they occupy, and which side of the value cut they occupy. In the first example the eight optional values in zero-based relative ranks are $4,1,2,6,0,5,7,3$. The cuts follow two positions and six values. The mandatory leading maximum and five middle positions give exactly these comparisons. In the second the seven optional ranks are $1,4,3,6,0,5,2$. The position cut follows two positions, and all optional values are above the mandatory block. Two masks specify the same ordinary permutation exactly when these keys agree: the unique occurrence identifies the mandatory entries, and the keys record all pairwise comparisons involving optional letters. For any representative mask, its submasks exhaust the interval below it because every occurrence of an intermediate pattern must retain the mandatory letters. The finite certificates verify each representative's key, uniqueness among representatives, and the Möbius recurrence for every mask. The product isomorphism and simplicial cycle argument are given above.

The registry previously accepted unbowedgod’s negative answer to the separate purity question, 31(2), and aghilliotti’s finite census of separable extrema. The supplied checker also reproduces the nonzero-subcomplex facets from the former. The two questions answered here concern unrestricted permutations. [Accepted purity result](https://github.com/Okidoki9903/unsolved-science/pull/618) · [Accepted separable census](https://github.com/Okidoki9903/unsolved-science/pull/640)
