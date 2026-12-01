# A rational improvement on the optimal convex bisection

Kiderlen and Pausinger prove that the anti-diagonal gives a minimizing **convex** equipartition of the unit square into two cells. Let $A=\{y_1+y_2\le1\}$, $B=A^c$, and put $\varepsilon=1/64$. Exchange between them the squares
$$
S=[0,\varepsilon]\times[1-2\varepsilon,1-\varepsilon]\subset A,\qquad
R=[1/2,1/2+\varepsilon]^2\subset B
$$
up to null boundaries. Their areas agree. [Convex two-cell optimum, Example 2](https://doi.org/10.1007/s00605-021-01538-4)

Write $T$ for integration over anchored boxes, and $g=T^*T(1_A-1_B)$. The gain in the sum of squared unnormalized box integrals is
$$
2\left(\int_R g-\int_S g\right)+2\|T(1_R-1_S)\|_2^2.
$$
This is exactly the decrease in $J$, because $q_i=2T1_{A_i}$ and $\sum_i q_i$ is fixed. For any anchor $x$, writing $f=T(1_A-1_B)$ gives
$$
f(x)=x_1x_2-(x_1+x_2-1)_+^2 .
$$
It is nonnegative. On the upper triangle the nonnegative number $x_1+x_2-1$ is at most either coordinate, implying its square is at most their product. Therefore $g(y)=\int_{[y,1]} f(x)\,dx$ is coordinatewise decreasing, and $0\le f\le1$ gives $g\le2\varepsilon$ on $S$. On $R$, both coordinates are at most $5/8$. Integrating the upper triangle formula over $[5/8,1]^2$ gives $g(5/8,5/8)=567/16384$. For instance on $[y,1]$ with $y_1,y_2\ge1/2$ write $r=1-y_1$, $s=1-y_2$. The integral is $rs[(r+s)/2-(r^2+s^2)/3-rs/4]$. Hence the gain is at least $2\varepsilon^2(567/16384-1/32)=55/33554432>0$.

Direct exact integration yields the larger actual decrease
$$
J_{\rm old}=1/20,\qquad J_{\rm new}=34339119057/687194767360,\qquad
J_{\rm old}-J_{\rm new}=20619311/687194767360 .
$$
This also proves a strict gap between the unrestricted and convex optima. The existence theorem in [the manuscript](README.md) ensures the unrestricted optimum is achieved.

Run **python3 check.py** in this directory. The standard-library checker clips rectangles on all square edges and the anti-diagonal, producing 46 rational triangles. On each, every unnormalized box integral is quadratic, hence its square has degree at most four. The Duffy map from the unit square to each triangle and the Jacobian give degrees at most five separately. Six-node rational Newton–Cotes quadrature integrates these polynomials exactly, and the script checks its moments through degree five. It calculates both losses independently of the inequality for $g$. A separate enumeration checks the midpoint identity against 192 four-Bernoulli distributions.

[PartitionSwap.lean](PartitionSwap.lean) verifies the general two-coordinate conditional curvature, strict improvement at nonzero transfers, quadratic gain, the grid error's Lipschitz bound, and the rational margin. The compactness and purification arguments, geometric inequalities, convex comparison and transportation argument are given in writing.
