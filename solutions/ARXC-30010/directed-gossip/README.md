# Which directed graphs admit correct propositional gossip?

**Theorem (Apt–Wojtczak, Problem 5).** A finite loopless digraph admits a correct propositional gossip protocol precisely when its missing ordered pairs form an acyclic digraph. Equivalently, the allowed graph contains a spanning transitive tournament. In fact, if the complement is acyclic, its transitive closure gives exactly the calls that must remain unused in *every* correct protocol. One protocol realizes every remaining ordered pair. [Original problem, §7](https://arxiv.org/abs/1907.09097)

Each participant starts with one private secret. A call sends the union of the two participants' secret sets to both. Only the caller's current set controls its guard. Correctness means that under every scheduler all maximal runs terminate with all participants knowing every secret. We use the graph as an allowed set of calls. We separately determine the *active graph*, the ordered pairs actually used on at least one execution of a single protocol.

Livesey and Wojtczak proved that every correct protocol's underlying undirected graph is complete. Livesey explicitly left the directed extension as future work. We use their call-removal argument and a directional consequence of the proof of this undirected theorem. We give the directional argument below to make its assumptions checkable. The transitivity argument and the protocol attaining the maximal active graph give the directed characterization. [Livesey–Wojtczak, Propositional Gossip Protocols](https://livrepository.liverpool.ac.uk/3143420/1/Joe_Gossip_Paper.pdf) · [Livesey, 2023, §§3.2 and 9.2](https://livrepository.liverpool.ac.uk/3170190/)

## Erasing a secret and forcing a call

We denote people by lower-case letters and their secrets by the corresponding capitals.

1. **Erase a suffix with respect to E.** From any reachable prefix, consider a finite continuation. In that continuation delete each call at which at least one participant already held E in the *original* execution. The retained calls remain executable. A person who still lacked E at the original end sees the same secret set. Every person who held E at the start of the suffix stays frozen throughout the replay. To check this, process the calls in order. Both participants of a retained call have never yet acquired E in the original suffix, and have experienced exactly the same preceding calls. The caller therefore has the same guard. In particular, erasing from the initial state leaves the owner of E untouched.
2. **A caller lacks the callee's own secret.** Suppose $i$ could call $j$ while knowing J. For each secret held by $j$ but absent from $i$, erase that secret from the prefix. This preserves $i$'s state; the chosen secret cannot be J and disappears from $j$. Deletion can only remove information in the replay, since all updates are unions. After finitely many such deletions $j$'s set is contained in $i$'s, and $i$ is still enabled. The call can be repeated indefinitely, contradicting termination. These are Livesey’s Lemmas 3.2.1 and 3.2.3.
3. **Forced contact with an original holder.** At a reachable state let $H$ be the people who currently hold X. Suppose $i$ lacks X and no continuation can deliver X to $i$ by an incoming call. Then some continuation has $i$ call a member of $H$ to learn X. Indeed, maximize, among all continuations, the number of secrets $i$ knows just before first acquiring X. Such acquisitions exist by correctness. It must call some $e$. If $e\notin H$, erase the suffix up to this call with respect to E. The caller lacked E by (2) and its state is unchanged. Agent $e$ is frozen at the starting state, without X. Make the call: $i$ now knows E and still lacks X. A correct continuation gives a strictly larger maximand, a contradiction. One sufficient condition for forbidding incoming X is that every original holder in $H$ knows I. That property propagates with X, and (2) prevents any X-holder from calling $i$.

## Missing calls prohibit incoming information

Write $b\mathrel{R}a$ if no reachable call to $a$ has a caller who already knows B. For *distinct* people this relation is exactly absence of the active arc $b\to a$. One implication follows immediately because $b$ always knows B. For the other fix a never-used arc $b\to a$ and suppose some $c$ can call $a$ knowing B. This assumption forces $a,b,c$ distinct. The following argument isolates the direction needed from Livesey’s Lemmas 3.2.7–3.2.8 and the proof of Theorem 3.2.9.

Erase A from the preceding history. Agent $c$ lacks A by (2), so it can still call $a$ from this new prefix, with $a$ fresh. After that call the only A-holders are $a,c$, both knowing B. By (3), $b$ must be able to call $c$, since it cannot call $a$. Thus it did not already know C at the clean prefix. In particular, $c$ has never communicated directly with $b$ there.

Let $d$ be $c$'s last partner in that prefix. Such a partner exists because $c$ knows B. It is distinct from $a,b,c$. After that exchange both $c,d$ know B, C and D. If $c$ now calls $a$, the original A-holders $a,c$ both know D, and $d$ knows C. By (3), $d$ can be made to call $a$, since (2) prevents $d$ calling $c$. In the suffix preparing that $d\to a$ call, erase A. This freezes $a,c$ and preserves $d$'s guard. Replay the retained suffix *before* $c\to a$: it touches neither $c$ nor $a$, the only participants changed by the omitted call. There is now a prefix $q$ at which $a$ is fresh and both $c\to a$ and $d\to a$ are enabled.

From $q$, take $c\to a$ and apply (3) to $b$ again, obtaining an extension up to an enabled $b\to c$. Erase C from that suffix, including $c\to a$ itself, starting at $q$. This preserves $b$'s state, freezes $c,d$ (both knew C), and leaves $a$ fresh (its first omitted call would have given it C). Execute $b\to c$: now $b$ knows D. Agent $d$ remains enabled and can call $a$. At this new state precisely $a,d$ hold A and both know B. Agent $b$ lacks A. By (3) it must be able to call $a$ or $d$. The former is excluded by the original missing arc, and the latter by (2) since $b$ now knows D. This proves $bRa$.

## The directed obstruction

For distinct $p,b,a$, suppose $pRb$ and $bRa$. If a caller $c$ knowing P could call $a$, it must lack B by $bRa$. Erase B from the prefix, preserving that caller's guard. Then execute $c\to a$. Only $b$ holds B, and $a$ now knows P but lacks B. No B-holder can call $a$ by $bRa$, so (3) forces $a$ to call $b$ in some continuation. Agent $a$ permanently knows P, so $pRb$ forbids this. Hence $pRa$.

Mutual prohibitions between distinct agents $a,b$ are also impossible. Initially only $b$ knows B, no B-holder can call $a$ if $bRa$, and $a$ itself always knows A so cannot call $b$ if $aRb$. This contradicts (3). Consequently the distinct pairs in $R$ form a strict transitive order. The complement of the active graph is exactly that order. Any arc missing from the allowed graph is missing from the active graph, as is every arc forced by its transitive closure. A cycle in the allowed complement is therefore impossible.

## Constructing an optimal active graph

Let $<$ be any strict partial order on the participants. Think of $i<j$ as an excluded call $i\to j$. Write $U(i)=\{x:i<x\}$ for its strict successors. Give each $i$ the following propositional rule for each distinct $j$:

$$i\to j\quad\text{if}\quad J\notin K_i\quad\text{and}\quad U(i)\cup U(j)\subseteq K_i,$$

where a set of agents denotes their own secrets. An excluded pair $i<j$ can be omitted syntactically, since its guard asks for J to be both present and absent. Every call strictly grows the caller's set. Each unordered pair can converse at most once since both learn the other's secret. All runs terminate within $\binom n2$ calls.

After its first call each participant's set is upward closed. An untouched caller initially knows only itself, so its guard makes that singleton upward closed. If the callee was untouched, adding its secret preserves closure because the caller already has all its strict successors. In all other cases we take unions of upward-closed sets. A participant $i$ with an upward-closed, incomplete set can always call someone. Choose a maximal missing $j$. All of $U(j)$ are known, and all of $U(i)$ are known because $i$ knows itself. This enables the rule. At a terminal state a maximal participant in the order, whose singleton was upward closed even at the beginning, must therefore be an expert. For $n>1$ every other person's secret must have left its owner, so every person has participated. All their sets are upward closed, hence all are experts. The singleton case is immediate.

To see that *every* permitted pair $i\ne j$ with $i\not<j$ can actually occur, consider $S=\{i\}\cup U(i)\cup U(j)$. This is upward closed and omits $j$. Within $S$, every guard for an internal call agrees exactly with its guard on the whole population when only $S$ has participated. Run the protocol on $S$ to completion and replay that run globally. Now $i$ knows exactly $S$ and can call $j$. Thus the active complement is exactly $<$. Given an arbitrary allowed graph with acyclic missing arcs, use their transitive closure for $<$. The resulting single protocol realizes the largest possible active graph. A topological sort tests feasibility in linear time in the size of the complement; explicit guard generation may use its transitive closure.

## Independent verification

`check.py` uses a separate exhaustive local-controller search for the negative cases. A propositional guard is completely determined by (caller, caller's secret set, callee). Starting from no enabled rules, the search explores all states implied by the rules chosen so far. A call on which its caller learns nothing gives an infinite repetition and kills the branch. Each incomplete reachable deadlock must gain at least one enabled rule, and the search branches on every candidate. Thus failure proves that no controller exists on that graph. For each size through four, it tests the complete digraph with exactly one directed cycle deleted for every cycle length. Relabelling and deleting more allowed calls cover every larger obstruction at that size. It also executes the constructive protocol on every labelled strict order through four and verifies its exact active edges.

| Agents | Feasible allowed graphs | All allowed graphs | Distinct active graphs |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 3 | 4 | 3 |
| 3 | 25 | 64 | 19 |
| 4 | 543 | 4,096 | 219 |

Run `python check.py`. The four-agent protocol checks visit 10,265 reachable states summed over the 219 order instances. `Gossip.lean` formalizes preservation of upward closure, existence of an enabled call, the preparation set for each permitted arc, and the relation argument with its semantic hypotheses explicit. The trace-erasure and forced-contact proofs above establish those hypotheses. The result concerns the unconditional scheduler of Problem 5; the source's questions about epistemic guards and fairness use different models. [Prior site submission on Problem 3](https://github.com/Okidoki9903/unsolved-science/pull/605)
