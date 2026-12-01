# Continuum many ergodic regimes for the same join-the-shortest-queue input

Foss’s §2 asks how many stationary regimes a two-server queue can have under join-the-shortest-queue routing and the usual strict load condition. The maximum possible cardinality, the continuum, is attained. The arrival-epoch input can be exponentially absolutely regular, bounded and rational-valued. Even the stationary *queue counts* at arrivals distinguish continuum many ergodic regimes. A finite rational input alphabet already suffices for continuum many stationary *workload* laws. Both servers are identical, serve FIFO at unit speed, and every routing decision on these regimes has a unique shortest queue.

## Two types of eight-time-unit block

Call the servers P and Q. Independently at each block boundary choose a short or long schedule with equal probabilities. Draw an independent probe time $U$ from a law on the rational points of $(7/2,4)$ giving positive mass to every such point. The following entries are arrivals measured from the start of the block. Each pair is (time of arrival, service requirement).

| Schedule | Arrivals in time order |
| --- | --- |
| Short | $(0,6),(1,1/2),(2,1/2),(U,1),(5,7)$ |
| Long | $(0,1/4),(1/2,6),(1,1/2),(2,1/2),(U,1),(5,7)$ |

The next block starts at time eight. The driving input at each arrival is its service requirement and the time until the next arrival. Blocks have five or six arrivals. Use the stationary version in arrival index, choosing the containing block proportional to its number of arrivals and then a uniform position within it. The total service per block is $15$ or $15+1/4$, strictly less than the available capacity $16$.

The process that records the block type and position is a finite irreducible Markov chain whose return lengths to a new block include five and six. It is aperiodic. The probe mark is refreshed independently at block boundaries. For an explicit mixing argument, from any phase reach a new block in at most six steps and append whole blocks of lengths five and six to reach a fixed common time: every integer at least 20 is a sum of fives and sixes. At time 30, all starting phases therefore have a positive probability, bounded below uniformly, of being a fresh short-block start with a fresh probe law. This minorization of the marked chain gives exponential absolute regularity. The input pair is a function of its phase and mark.

## An invariant family with no routing ties

Fix an irrational $r\in(5/2,3)$. Just before each block begins, Q is empty and P contains three jobs. Its first job has residual service $r$, followed by jobs of sizes $1$ and $7$. This prescription is preserved by **both** block schedules for every probe value.

1. The jobs of sizes $6,1/2,1/2$ go to Q. In a long block its preliminary $1/4$-job also goes to Q and finishes before the job of size six arrives. P retains all three jobs through time two. Just before the first, second and third main Q arrivals, Q has zero, one and two jobs.
2. The first two P departures occur at times $r$ and $r+1$. At the probe, Q has all three jobs. P has either one or two according as $U>r+1$ or $U<r+1$. The size-one probe job therefore joins P in either case. The use of irrational $r$ excludes equality for rational probes.
3. At time five P holds the original size-seven job in service and the size-one probe job waiting. Q still has three jobs. The size-seven arrival joins P. Q clears by time $15/2$. At time eight the original size-seven P job has residual $r$, followed by jobs of sizes one and seven. The next block has exactly the prescribed state.

For each $r$ this defines a stationary ergodic joint process as a function of the stationary marked phase chain. Distinct $r$ already yield distinct unlabelled workload laws: the sum of residual service requirements at each phase increases by exactly the increase in $r$, under the coupling that uses the same schedule and probe. This workload claim still holds when every probe is fixed at the rational time $15/4$, yielding a finite rational input alphabet, after excluding the one parameter giving simultaneous departure and probe.

For random probes, the *number* of jobs at all arrival phases except the probe is independent of $r$. At the probe the total count is $4+\mathbf1_{\{U<r+1\}}$. There is one probe per block and the mean block length is $11/2$ arrivals. Thus the mean stationary count has the form $C+(2/11)\Pr(U<r+1)$ for a common constant $C$. The full-support rational probe law makes this strictly increasing in $r$. These are distinct queue-count distributions even when the observer cannot see server labels, workloads, input phase or probe time.

The state of a finite FIFO system is a pair of finite lists of real residual service requirements. Its two-sided path space with input is standard Borel, and its probability laws are determined by countably many probabilities. There can therefore be at most continuum many stationary laws, including the ergodic ones. The construction attains this ceiling under strict load. It also rules out convergence from every stationary initialization to a single common law. The empty-start total-variation statement in the accompanying paper concerns the FCFS queue with a common waiting line.
