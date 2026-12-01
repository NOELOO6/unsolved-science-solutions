# The permuted square reaches 18, and every base has only fixed-point square cycles

For a base b≥2, write the digits of the integer Nᵉ in base b, retaining their full width and all zero digits. Subtract the increasing rearrangement from the decreasing rearrangement and sum the base-b digits of the result. Denote the map by Q(b,e). We take the digit sum of zero to be zero.

For Q(10,2) every seed N≥10 reaches 18. The seeds 4 through 9 reach 9 and the seeds 0 through 3 reach 0. This proves Fortes's Conjecture 1 and classifies all its basins. The image of [10,∞) is exactly {18,27,36,…}. Transient lengths are unbounded. For the square operation in *every* base the only cycles are fixed points; their exact values are given below. Raising to higher powers changes the answer already at the cube.

## Borrow count

Let L be the number of digits. If all are equal the output is zero. Otherwise sort them in increasing order and let k be the number of unequal pairs among positions i and L+1−i for 1≤i≤⌊L/2⌋. Then

    Q(b,e)(N) = (b−1)(L−k),     1 ≤ k ≤ ⌊L/2⌋.

Subtract in columns from right to left. The first k raw column differences are negative, the following L−2k are zero, and the final k are positive. Negative columns borrow, a zero column receiving a borrow must borrow, and the first positive difference discharges the borrow. Thus exactly L−k columns borrow. Summing output digits telescopes: the raw differences sum to zero, each outgoing borrow adds b and each corresponding incoming borrow subtracts one. This proves the formula even with duplicate or zero digits. In particular every positive output lies between (b−1)⌈L/2⌉ and (b−1)(L−1).

## Decimal square and its inverse images

No decimal square with two or more digits is a repdigit. Of the endings 11,22,…,99 only 44 is a square modulo 100 (equivalently square the residues 0 through 99). If a square consists entirely of fours, its square root is even, and on dividing by four one obtains a square made entirely of ones. Its last two digits are 11, which is 3 modulo 4. Thus a seed N≥10 produces a nonconstant square of at least three digits, and its image is at least 18. This argument excludes entry into either smaller basin at *any* step.

If N has d≥3 decimal digits, its output is at most 18d<10^(d−1)≤N. The middle inequality holds at d=3 and propagates by multiplication by ten. The orbit therefore enters the two-digit region. There the square has three or four digits, so the borrow formula gives only 18 or 27. Squaring 18 gives 324, and squaring 27 gives 729, both with output 18. For one-digit seeds inspect their squares: 0 through 3 give zero, and 4 through 9 give 9. This also describes where the strict descent asserted in the source's Theorem 4 requires qualification.

Every value 18s, s≥1, is achieved at N=10ˢ: the square has one leading 1 and 2s zeros. Every value 9(2s+1), s≥1, is achieved at N=32·10ˢ: its square is 1024 followed by 2s zeros. The 2s+1 zeros are at least as numerous as the three nonzero digits, so L−k=2s+1. This proves surjectivity onto the stated image. The time before reaching 18 has no uniform bound. Start with a₁=36, which maps to 18. Given a multiple aⱼ of 18 at least 36 put aⱼ₊₁=18·10^(aⱼ/18). Its square is 324 followed by aⱼ/9 zeros. By the same count aⱼ₊₁ maps to aⱼ. The seeds strictly increase and have respective first hitting times j.

## Base dependence of the square map

| Base | All cycle values, each fixed |
| --- | --- |
| 2 | 0, 2, 4 |
| 3 | 0, 4 |
| 4 and 6 | 0, b−1, 2(b−1), 3(b−1) |
| All other b≥5 | 0, b−1, 2(b−1) |

For b≥18 and d≥3 digits, the bound (b−1)(2d−1)<b^(d−1) gives descent. Check d=3 and then multiply by b. Below b², a square has at most four digits, so the only possible images are 0, b−1, 2(b−1), 3(b−1). The first is fixed; (b−1)² has digits b−2,1. The squares of 2(b−1) and 3(b−1) have digit triples (3,b−8,4) and (8,b−18,9) respectively. Both are nonconstant, so they give 2(b−1). These computations exhaust the cycles.

For 2≤b≤17 the attached finite certificate implements integer rearrangement and actual subtraction in base b. For an exponent e it selects the first D≥2 such that b^(D−1)>(b−1)eD. The inequality propagates to all d≥D, because bd≥d+1. Every state of D or more digits then descends until it enters [0,b^(D−1)). The interval is forward invariant by the same bound on at most D−1 input digits. The routine enumerates every cycle in the interval, producing the table. The same proof works for arbitrary prescribed b,e.

The uniform decimal basin above the one-digit region does not extend to all large bases. In infinitely many bases b≥18 a seed N≥b reaches zero while 2(b−1) remains fixed. Start at (x,u)=(3,1) and replace it repeatedly by (7x+24u,2x+7u). The quantity x²−12u²=−3 is preserved and x stays odd. After at least one step put b=(x−1)/2. Then b²+b+1=3u², so (3u)² has the three base-b digits 333. The seed 3u exceeds b because 9u²=3(b²+b+1)>b². The first example is b=22 and N=39. These are native base-b computations.

## Powers and exponent schedules

The positive cycles in decimal for e=2 through 10 are as follows; zero is also fixed in each row. Parentheses denote a cycle of length greater than one. The finite interval argument above and the independent checker give a reproducible exhaustive proof.

| e | Positive cycles |
| --- | --- |
| 2 | 9, 18 |
| 3 | 18, 27 |
| 4 | 27, (36,45) |
| 5 | 45 |
| 6 | 54 |
| 7 | 63 |
| 8 | (72,81) |
| 9 | 81, 90 |
| 10 | (90,99) |

In fact 18 is never fixed at any e≥4: 18ᵉ has at least six digits, so the borrow formula gives either zero or at least 27. Consequently no schedule using exponents ≥4 infinitely often can converge to 18, since convergence of integers entails eventual constancy. If a sequence of positive exponents is bounded by E, the same finite trapping interval works uniformly with E in place of e. A periodic schedule is therefore exactly solvable on the finite product of that interval with its phase. For unbounded exponents even a strictly increasing orbit is possible. From any current N≥2 choose an even exponent large enough that Nᵉ has at least three digits and 9⌈L/2⌉>N. As a square of at least two digits it cannot repeat a single decimal digit. Its next state exceeds N. Repeat, increasing the exponents as desired.

## Verification and attribution

PermutedSquare.lean states global reachability and fixedness for the computable decimal borrow-count operation. Its square residue obstruction, invariant and descent bounds are kernel-checkable; the column proof identifies this implementation with Fortes's written operation. The independent Python checker performs literal rearrangement and digit subtraction. It checks all 19,431 multisets of up to six digits in bases 2 through 10, enumerates the sixteen small-base square graphs and nine decimal power graphs, and checks constructive inverse images and the Pell family.

The source is Samuel Eduardo Fortes, *Uma Nova Operação Matemática*, July 2026, Conjecture 1 and §§8–9,13–14,20. The decimal large-input size estimate is Fortes's. The earlier catalog audit also identified the failed two-digit descent and the need to exclude seeds reaching 0 or 9. The present proof supplies the invariant, full image, basins and base and exponent classifications. [Source and version](https://doi.org/10.5281/zenodo.21500645) · [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/779).
