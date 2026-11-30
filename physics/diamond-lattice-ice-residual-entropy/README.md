# Residual entropy of cubic ice

How many proton arrangements obey the ice rule on a large diamond lattice? Orient each bond towards the oxygen holding its proton. Each oxygen must have two incoming and two outgoing bonds. If a periodic sample with $N$ oxygens has $Z_N$ allowed arrangements, the quantity of interest is $w=\lim Z_N^{1/N}$. Its natural logarithm is the residual entropy per molecule in units of Boltzmann's constant.

**Result.** The following interval holds for the diamond lattice in the proposal.

$$1.506717705\ \leq\ w\ \leq\ 1.52769873835.$$

The new lower endpoint counts loops that may touch at vertices. The previous lower bound from simple polygon counts was $1.5053744189$. The upper endpoint is equation (4) of Chen and Ran. The exact value remains open. [Previous lower bound](https://arxiv.org/abs/2611.29726) · [Upper bound and even-subgraph expansion](https://arxiv.org/abs/2608.07613)

## From ice configurations to a gas of loops

On a finite four-regular torus, Nagle's positive expansion gives

$$Z_N=(3/2)^N\sum_{F\text{ even}}3^{-n_2(F)}.$$

Here $F$ is any set of edges inducing even degrees, and $n_j$ counts its vertices of degree $j$. Write $m=|F|=n_2+2n_4$. At each vertex of degree two, join the two occupied edges. At each vertex of degree four, choose one of the three pairings, or join all four edges and choose one of six colors. Each resolved object receives weight $3^{-m}$. Its nine possible states per four-valent vertex recover exactly $3^{-n_2}$ after summation. [Chen and Ran, Appendix C.1](https://arxiv.org/abs/2608.07613)

Follow the joins to their connected components. Different components may meet at a vertex but have disjoint edge sets. Conversely, a family of components with disjoint edges and their internal resolutions determines the original resolved object. Wherever two components meet, their respective two edges force the pairing. Thus each connected even support $H$ may be used with activity $k(H)3^{-|H|}$, where $k(H)$ counts its connected resolutions. Retaining any collection of these positive terms gives a lower bound.

| Support | Connected resolutions and weight |
|---|---|
| Simple polygon | All joins are forced. The activity is $3^{-m}$. |
| Two polygons meeting at exactly one vertex | One of the nine local choices separates the lobes. The activity is $8\cdot3^{-m}$. |
| Four internally disjoint paths between two junctions | Of 81 joint states, only the three pairs of identical pairings disconnect the support. It has three decompositions into two simple polygons. We keep each eligible decomposition as a label of activity $26\cdot3^{-m}$. Labels on the same support share edges, and their summed activity is at most $78\cdot3^{-m}$. |
| A chain of three polygons | Each outer polygon meets the central polygon at one vertex. The two contacts are distinct and the outer polygons are disjoint. At each contact eight choices connect the outer polygon to the rest. The activity is $64\cdot3^{-m}$. |

## A lower bound for the finite partition function

Call two objects neighbors if they share an edge. For a fixed object $i$ with activity $z_i$, put $L_i=\sum_{j\sim i,\,j\ne i}z_j$. Assign every object an independent uniform priority in $[0,1]$ and insert them in increasing order. At each insertion, the partition function is multiplied by $1+z_i P$, where $P$ is the probability that the earlier configuration avoids all neighbors of $i$. Removing each earlier neighbor $j$ decreases the partition function by a factor of at most $1+z_j$. Hence $P\geq\exp(-\sum z_j)$, where the sum is over earlier neighbors. Conditional on the priority $t$ of $i$, that sum has expectation $tL_i$. Convexity of $x\mapsto\log(1+z_i e^{-x})$ and summation over insertions give

$$\log\big(Z_N/(3/2)^N\big)\ \geq\ \sum_i\int_0^1\log(1+z_i e^{-tL_i})\,dt.$$

For each species let $c$ be its number of objects per lattice vertex, $m$ its number of edges, $h$ its four-valent vertices and $z$ its activity. The total activities through one edge and one unordered pair of incident edges, respectively, are

$$E=\frac12\sum cmz,\qquad W=\frac16\sum c(m+4h)z.$$

There are $2N$ edges and $6N$ incident edge pairs. An object contains $m-2h$ degree-two vertices and $h$ four-valent vertices, hence $m+4h$ incident pairs. The diamond lattice and these species are transitive on edges and on incident pairs. Signed coordinate permutations preserving the four tetrahedral directions act as their full permutation group, and $x\mapsto(1,1,1)-x$ exchanges the two lattice classes.

Fix a spanning tree on the $m$ edges of one object $i$, using only links between incident edges. The common edges with any neighbor induce a nonempty forest in this tree, so their number minus their internal tree links is at least one. Sum against each object's activity. The self contribution is exactly $z_i$. Consequently

$$L_i\ \leq\ B_i=mE-(m-1)W-z_i.$$

## Enumeration and exact arithmetic

The checker explores self-avoiding polygons by depth-first search on the diamond lattice. Every polygon of length at most 18 through a vertex lies within graph distance nine of it. Fix two distinct incident branches as the first and last. Six choices of the unordered pair recover every rooted polygon exactly once. Dividing by the length gives the number per site. These enumerations reproduce Clisby's published counts through length 18. The stronger endpoint also uses his tabulated counts for lengths 20 to 34. [Guttmann and Jensen, diamond-lattice table, Appendix Table 12](https://bpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/appendixstandalone.pdf)

For two polygons of lengths $i\leq j\leq18$ with $i+j\leq32$, use complementary branch pairs at their common root. A disjoint pair of off-root vertex masks gives a figure eight. A single off-root intersection gives four internally disjoint paths: a common edge would have to connect the two common vertices, impossible since the root branches are disjoint. Multiply by six for differing lengths and by three for equal lengths. Divide by two for a four-path label, as it has two possible common roots. For chains, enumerate central polygons through length 12, outer polygons through length 10 and total length through 28. The code explicitly checks every forbidden intersection. Six central branch pairs and two choices of the rooted contact give multiplicity three. The central polygon is uniquely determined by the support. For all sufficiently large tori the enumeration and incidence counts agree exactly with the infinite lattice, since all retained supports have bounded size. We may therefore take the thermodynamic limit. [Existence of the limit](https://arxiv.org/abs/2409.18012)

For rational evaluation, use $\log(1+u)\geq u-u^2/2$ and the degree-seven Taylor lower bound for $e^{-tB}$ on $tB\geq0$. Thus the per-site logarithmic gain is at least

$$s=\sum_i c_i\left[z_i\sum_{j=0}^7\frac{(-B_i)^j}{(j+1)!}-z_i^2/2\right].$$

The checker verifies $B_i\geq0$ and $s>0$. It then rounds $(3/2)\sum_{j=0}^7s^j/j!$ down to nine decimal places. All arithmetic for the bound is rational. Running the same proof using only polygons generated locally already gives **1.506597627**, independently of the published high-order counts.

## Reproduce

Run `python3 -I run.py` with the Python standard library. The last output line contains the rational interval in the LeftToSolve certified-claim format. [Executable certificate](run.py) · [Machine-readable claim](claim.json)
