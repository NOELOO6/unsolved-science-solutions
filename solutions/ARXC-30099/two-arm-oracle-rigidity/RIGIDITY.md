# Heterogeneous arms and the rigidity of the variance functions

Suppose there are algorithms with guaranteed oracle fractions $c_j\uparrow1$. This includes attainment by one algorithm. Equation (1), or the transport bound in its proof, implies for each target $m$ and interior tie $a$ that
$$ G_*(m)\le F(a;m)=w_0(a)D_1(a\Vert m_1)+(1-w_0(a))D_2(a\Vert m_2),\quad w_0(a)=\frac{s_1(a)}{s_1(a)+s_2(a)}.\tag{3} $$
Indeed $c_jG_*\le\max_{w\in I_{c_j}(a)}[wD_1+(1-w)D_2]$ and these shrinking compact intervals converge to the singleton $w_0(a)$.

For fixed $m_1>m_2$, there is a unique $a$ between the means at which $D_1(a\Vert m_1)=D_2(a\Vert m_2)$: the first decreases and the second increases. Their common value equals $G_*$, since every weighted cost there equals it, and there is a weight $0<w<1$ for which its $a$-derivative vanishes, making it the global minimum. The reversed ordering is identical. At such a point (3) is an equality, so $\partial_a F=0$. The term containing $w_0'$ vanishes by equidivergence. Substitution of the KL derivative gives
$$
s_1(a)[\xi_1(m_1)-\xi_1(a)]=-s_2(a)[\xi_2(m_2)-\xi_2(a)].\tag{4}
$$
For any fixed $a$ and small displacement of the first natural parameter, the opposite displacement of the second that makes the divergences equal exists uniquely by the strictly increasing divergence with distance on that side. Equation (4) specifies it. Therefore the centered, standardized cumulant generating functions at each common mean obey
$$
A_1(\xi_1+t/s_1)-A_1(\xi_1)-at/s_1
=A_2(\xi_2-t/s_2)-A_2(\xi_2)+at/s_2\tag{5}
$$
for all small $t$, with quantities evaluated at $a$. In particular the third standardized cumulants are opposites and the fourth agree.

For a natural exponential family $da/d\xi=s^2$. Consequently $A'''/s^3=2s'$ and $A''''/s^4=6(s')^2+2ss''$, where primes of $s$ denote mean derivatives. Equation (5) yields $s_1'+s_2'=0$ and then $(s_1+s_2)s_1''=0$. Thus $s_1,s_2$ are affine with opposite slopes. When they are constant, both laws are Gaussian, possibly with different variances. The deterministic allocation $w_0=s_1/(s_1+s_2)$ and empirical-best recommendation attain the oracle $(m_1-m_2)^2/(2(s_1+s_2)^2)$ at every instance.

If the slopes are nonzero, exchange arm labels if necessary. Then $s_1(a)=k(a-\ell)$ and $s_2(a)=k(u-a)$ for some $k>0$. These variances identify the full families uniquely. For the first, $da/d\theta=k^2(a-\ell)^2$. At any fixed natural parameter $\theta$, integration gives
$$ A(\theta+t)-A(\theta)=\ell t-k^{-2}\log(1-k^2(a-\ell)t). $$
The distribution is $\ell$ plus a gamma variable with shape $1/k^2$ and scale $k^2(a-\ell)$. Its full tilted mean domain is $(\ell,\infty)$. The second is $u$ minus a gamma variable of the same shape and has domain $(-\infty,u)$. The two maximal open domains differ. This establishes the iff Gaussian result for common maximal mean domains, and the stated necessary condition when they differ. If no such pair of variance functions exists, (3) cannot hold universally. The contradiction applied to an approximating sequence proves a strict positive worst-instance loss for the family pair.

For clarity, the reflected-gamma possibility makes (3) an equality at the balanced tie. If the true means are $\ell+x,u-y$ with $x,y>0$ and both are in the common interval, the balanced tie divides $u-\ell$ in ratio $x:y$. The oracle is $k^{-2}(r-1-\log r)$, $r=(u-\ell)/(x+y)$, and its optimal fraction for the first arm is $x/(x+y)$. The analysis above leaves open whether an adaptive procedure attains that unknown fraction's exponent throughout this exceptional class.
