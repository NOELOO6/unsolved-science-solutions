# Three voter types with any prescribed number of shift-minimal winning types

Freixas, Freixas and Kurz ask in Conjecture 6.3 whether, for every fixed number $r\ge5$ of shift-minimal winning types, the first failure of invariant-trade robustness can occur at any prescribed length $m+1$, $m\ge3$. The answer is yes even with exactly three voter types. The three-type construction also resolves the corresponding entry of their Table 3. Their Lemma 6.4 propagates that entry to larger numbers of voter types. [Source, §6](https://arxiv.org/html/1603.00329)

## The game

Write $A=r-2$ and $M=m+1$. The construction below works for all $A\ge2$, $M\ge3$. In decreasing order of desirability the class sizes are

$$
(A+1,\ AM+1,\ M).
$$

For a coalition with counts $z=(a,b,c)$, define $s(z)=Ma+b+c$ and $T=(A+1)M$. A coalition wins precisely if its score exceeds $T$, or its score equals $T$ with $a=A$ and $b\ge1$. The empty coalition loses and the grand coalition wins. Adding a voter increases the score. Promoting a voter from class 2 to class 1 increases it by $M-1$, and promoting class 3 to class 2 preserves it while increasing $b$. Thus the game is complete. Both boundaries between the classes are strict. The winning vector $(A+1,0,1)$ becomes the losing $(A,1,1)$ upon a first-to-second swap. The winning $(A,1,M-1)$ becomes the losing $(A,0,M)$ upon a second-to-third swap.

## The full set of shift-minimal winners

For fixed $a<A$ winning is equivalent to $b+c\ge(A+1-a)M+1$. Since $c\le M$, the weakest winner in this layer, in the order of componentwise comparison of prefix sums, is

$$
u_a=(a,(A-a)M+1,M),\qquad 0\le a<A.
$$

At $a=A$, every winner has $b\ge1$ and $b+c\ge M$, and the weakest is $w=(A,1,M-1)$. At $a=A+1$ the weakest winner is $v=(A+1,0,1)$. All listed vectors meet the capacities. Their first prefix strictly increases with the layer, and their total size strictly decreases. The total for $u_a$ is $(A+1)M+1-(M-1)a$, followed by $A+M$ and $A+2$. Consequently the rows are pairwise incomparable. Since every winner dominates its own layer's row, these are exactly the $A+2=r$ shift-minimal winners.

## The shortest invariant trade

A length-$k$ trade consists of $k$ winners and $k$ losers with equal aggregate counts in each voter class. An invariant trade requires each winning type to be shift-minimal. These count identities lift to actual voter identities. In each class of size $n$, cycle through the $n$ voter labels, assigning the requested number of consecutive labels to each coalition and continuing where the previous coalition stopped. Do this on each side from the same starting label. Each coalition uses distinct voters, and equal aggregate counts give equal multiplicities for every named voter.

Score balance places every coalition in a trade on the plane $s=T$. Indeed, every winner scores at least $T$, every loser scores at most $T$, and each side has the same size and total score. Of the shift-minimal winners **only $w$** lies on this plane. A losing vector on the plane satisfies the following alternative.

- If $a<A$, then $b=(A+1-a)M-c\ge M$.
- If $a=A$, the tie rule forces $b=0$.
- If $a=A+1$, the plane forces $b=c=0$.

In a nonempty invariant trade the middle-coordinate total of the winners is exactly $k$. The losing total must be positive and therefore at least $M$. This proves $k\ge M$. Equality is attained by the following identity, with multiplicities on the right counting losing coalitions.

$$
M w=(A+1,0,0)+(M-2)(A,0,M)+(A-1,M,M).
$$

Hence the game is $m$-invariant trade robust and fails at $m+1$. In particular it cannot be a weighted game.

## Every attainable length

For each $M\le k\le2M$, replace the right side of the identity by

$$
(A+1,0,0)+(k-2)(A,0,M)+(A-1,k,2M-k)=k w.
$$

The last type fits because $AM+1\ge2M$. Concatenating identities gives every length $k\ge M$: if $k>2M$, subtract $M$ and induct. Thus the invariant trade lengths are exactly the integers starting at $M$.

For ordinary trades the attainable lengths are exactly the integers starting at two. For $k=2,3$, take $k-1$ copies of $w$ and one copy of $(A,M-k+1,k-1)$ on the winning side. Balance these against $(A+1,0,0),(A-1,M,M)$, and $k-2$ copies of $(A,0,M)$. Concatenation gives all larger lengths. A trade of length one would identify a winning and losing coalition.

## Verification and relationship to earlier work

The construction extends the supporting-plane idea visible in the source's two-row Lemma 6.1 by letting the first coordinate range over many additional layers while keeping a unique shift-minimal winner on the plane. The proof above treats the full parameter range. The earlier catalog contribution audited bounded weight enumeration for small games. [Earlier submission](https://github.com/Okidoki9903/unsolved-science/pull/520)

[Trades.lean](Trades.lean) proves the supporting-plane alternatives and the lower bound for arbitrary finite lists of balanced winner/loser pairs satisfying the displayed basis conditions. It also verifies the attaining coordinate identity. The classification of the basis and realization with named voters are proved above. Running `python3 check.py` tests 36 games and 47,818 coalition types, reconstructs each basis from elementary weakening moves, checks its upward closure on every feasible type, enumerates balanced losing sums up to the claimed first length, and verifies the explicit trades with individual voter labels.
