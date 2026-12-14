# Fewer tests for local prediction and coexistence

These notes refer to Brice Pouly, [Local prediction and coexistence of Liouville sign patterns](https://doi.org/10.5281/zenodo.25165500), especially Sections 3 and 4. The arguments below use the same array and comparison hypotheses as those sections. They do not prove the transfer for Liouville. All names in monospace are in the namespace `LocalPrediction`.

## One recurrence for all short periods

Let $P=2^W$. Number positions from zero. Among the $P+1$ contexts of length $W$ starting at $0,\ldots,P$, choose equal ones starting at $s<t$. The next-bit rule propagates their equality up to the end of the sample. Period $p=t-s$ is valid starting at $s$, which is at most $P-1$. Thus a suffix of length $T$ at $P-1$ requires only $N=P-1+T$. It is harmless to fill positions past the sample arbitrarily when looking for the repeat. Every propagation step used for the suffix lands in the sample.

A first saving comes from replacing $p$ by $p\lfloor P/p\rfloor$. This is a multiple of $p$ strictly greater than $P/2$. Only periods in $(P/2,P]$ need be tested. The stronger estimate uses

$$
 A_P(X)=\prod_{d=1}^P\Phi_d(X),\qquad B_P=\deg A_P=\sum_{d=1}^P\varphi(d).
$$

For every $1\le p\le P$, the polynomial $X^p-1$ divides $A_P$. Extend any periodic suffix to an infinite sequence $x$ of that period by repeating its entries on residue classes and filling unused classes arbitrarily. The linear functional $M_x(X^j)=x_j$ annihilates $(X^p-1)q$ for every polynomial $q$. Consequently

$$
 x_i=M_x(X^i\bmod A_P)=\sum_{j<B_P}[X^j](X^i\bmod A_P)\,x_j.
$$

The map on the right is fixed for all suffixes, even if $T<B_P$. Its range has dimension at most $B_P$. Orthogonality of the signs gives expected squared projection length equal to the rank. On the event $Z\ge\alpha$ the squared projection length is $T$. Since $0\le Z\le1$,

$$
 \mathbb E Z \le \alpha + B_P/T.
$$

The argument uses only the covariance identity for the chosen suffix. The choice of period may depend on the entire outcome. In Section 4 one can therefore replace the parameters by

$$
 T=\lceil B_P/\alpha\rceil,\qquad N=P-1+T .
$$

See `finite_past`, `periodic_tail`, `ann_dvd`, `periodic_recovery`, `periodic_range`, `period_rank` and `prediction_bound`. The improvement over $P(P+1)/2$ is strict at every $P\ge2$ by $\varphi(d)<d$ for $d>1$.

| $P$ | Original bound | Upper half only | $B_P$ |
|---:|---:|---:|---:|
| 2 | 3 | 2 | 2 |
| 4 | 10 | 7 | 6 |
| 8 | 36 | 26 | 22 |
| 16 | 136 | 100 | 80 |

The dimension bound is optimal for the linear space of all real periodic strings when $T\ge B_P$. Indeed, on complexifying the span, every column $(1,z,\ldots,z^{T-1})$ for a root of unity $z$ of order at most $P$ belongs to the space. The $B_P$ columns are independent by the Vandermonde determinant on their first $B_P$ rows. The same span is obtained from sign strings, since a residue-class indicator is half the difference between two such strings. This lower bound is an additional mathematical observation. Lean proves the upper bound. The [exact finite rank check](experiments.json) verifies the lower bound in eight examples by reduction modulo 1,000,003.

## The cost of the prescribed run

The event in Proposition 3.2 requires one specified sign throughout the progression. Multiply each sign by this target and write $S$ for the sum of the $L$ signs. Centring and pairwise orthogonality give $\mathbb E S=0$ and $\mathbb E S^2=L$. For odd $L$, use the nonnegative test $(1+S)^2/(L+1)^2$. For positive even $L$, $S$ is even and the smaller test

$$
 \frac{(1+S)^2-1}{(L+1)^2-1}
$$

is nonnegative. Both tests take the value one at $S=L$. Their means are respectively $1/(L+1)$ and $1/(L+2)$. See `test_floor`, `test_fires`, `test_mean` and `neighbour_bound`. Since $1\le h<W$, at most $W(W-1)$ choices of the pair $(x_0,h)$ are needed. Neither the first slope nor a choice of tail orientation costs an extra factor.

Both means are sharp using only centring and orthogonality. Conditional on $S$, take the uniform distribution on the corresponding level of the cube. For odd $L$ put mass $1/(L+1)$ at $L$ and the remaining mass at $-1$. For even $L$ use masses $1/(L+2),L/(2(L+2)),1/2$ at $L,-2,0$. The stated moments follow directly. Exchangeability then gives the required first and mixed second moments. The script checks the distributions and the tests for every $L$ from 1 through 512. The construction is an extremiser for a finite moment problem. It makes no claim of realisation by the arithmetic sequence.

## A local proof of the graph bound

Induct over projections $G$ of size $g\ge2$. The base case is a square. Let $v$ be the number of projected words and assume $v<2g$. Deleting a site retains at least $2g-2$ words. A direction with an edge loses at least one, so $v=2g-1$. It cannot have two edges, since deleting one endpoint from each preserves the projection.

Give each incidence charge one, except that a vertex of degree one gives its single edge charge two. Each vertex contributes at least two. An edge cannot have two degree-one endpoints. Indeed, after deleting its direction the common image has a neighbour. Its lift meets one of the endpoints because both bit values occur. Each direction thus receives at most three units of charge. The inequality $4g-2=2v\le3g$ is impossible for $g\ge3$. See `lift_edge`, `direction_charge`, `vertex_charge` and `support_bound`.

## Starting with at least k+2 heavy words

This version of the argument uses the prescribed-site theorem first. Reserve probability $\varepsilon/2$ for the event $e_*\le e$, with $e=1/(2N(k,\varepsilon/2))$. Put $\tau_0=e/2^{k+1}$ and $A_l=\{w:\rho(w)\ge\tau_l\}$. Work with a balanced law outside that event.

* Every direction occurs as an edge of $A_0$. Otherwise a table could be correct throughout $A_0$ and make errors of total mass at most $2^k\tau_0$.
* Every pair is a square. Each cell has the same mass as its opposite. A parity table can err on just those two cells. If a cell were absent from the projection of $A_0$, the error of this table would be at most $2^{k+1}\tau_0=e$.
* Every projection retains all its directions. Deleting any one of them loses at least one word down to the last square. Therefore $|A_0|\ge4+(k-2)=k+2$.

For $k>2$ put $R=3^k-1-2k$ and $D=(k-2)R$. Set $\alpha_l=\varepsilon\tau_l/(8D)$ and choose the common $N_l$ for the neighbour estimate at that density. One can take

$$
 \tau_{l+1}=\frac{\tau_l}{2^{k+1} N_l}.
$$

If the set stalls before it contains $2k$ words, some projection has an isolated vertex $w$ by the graph bound. Its marginal is at least $\tau_l$ and the total mass of its neighbours is at most $2^k\tau_{l+1}$. Hence the test $2(a_w-N_lb_w)_+/\tau_l$ is at least one. Its mean is at most $4\alpha_l/\tau_l=\varepsilon/(2D)$. A sum over $k-2$ layers and $R$ tests per layer costs at most $\varepsilon/2$. The case $k=2$ needs no layer. The same closed-set argument as in the paper permits $\delta=\tau_{k-2}/2$.

See `initial_words`, `coexist` and `prescribed_word`. This construction removes $k+1$ neighbour rounds. Its starting threshold depends on the prescribed-site theorem. A comparison of the final constants would have to include the cost of the corner theorem, which can be very high.

## Explicit endpoint control for the quartic product

Index a window by $[u,v)$ with $u=U+1$, $v=V+1$. If $0\le f\le2$, write $H(f)=\sum_{u\le n<v}f(n)/n$. Group children of the same parent. The odd child costs at most $2/n-2/(n+1)$ above the weight $2/(2n+1)$ multiplied by its value. This excess telescopes. The extra interval $[v,2v)$ has $v$ terms and total weighted value at most two. Thus

$$
 H(f(2n)+f(2n+1)) \le 2H(f)+4+2/u .
$$

The Lean theorem `local_quartic` gives $3V_C\le V_\eta+2H(1)+D+4+2/u$ with unnormalised absolute block sums and $D$ equal to twice the harmonic mass of parents whose children have different block labels. All outside indices may share a fresh label. The term $D$ then vanishes after normalisation under the boundary hypothesis, since an internal child cut occurs at a boundary and $1/n=2/(2n)$. The theorem `five_sixths` takes this negligibility and the two-site bound as inputs. The underlying identity `descendants` also holds for any sign sequence with $f(2m)=f(2)f(m)$ on positive indices, after defining the value at zero compatibly.
