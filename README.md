# Probability that the partial sums of a random ordering avoid a fixed set of group elements

## Original statement

Fix an integer $d_0\ge1$. Let $G$ be a finite abelian group of order $n$, let $D\subseteq G$ have exactly $d_0$ elements, and for a uniformly random ordering $x_1,\dots,x_n$ of $G$ let $Y_D$ be the number of times $t$ with $1\le t<n$ and $x_1+\dots+x_t\in D$. Then there are constants $C$, $K$ and $n_0$ depending only on $d_0$ such that $$\left|\mathbb{P}(Y_D=0)-e^{-d_0}\right|\le\frac{C}{n}\exp\left(\frac{K\log n}{\log\log n}\right)$$ whenever $n\ge n_0$.

## Source or original work

Weiming Kong states this as Lemma 2 of a 2026 arXiv preprint on Lev's conjecture and proves it by inclusion and exclusion over time tuples, using both inequalities of Lemma 1.

## Definitions and assumptions

The ordering is uniform over all $n!$ bijections. Only the times $1\le t<n$ are counted, so the full sum is excluded. The constants depend on $d_0$ and not on the group or on the choice of $D$. Logarithms are natural.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On Lev's conjecture on random partial sums in finite abelian groups

https://arxiv.org/pdf/2612.33544v1

Paper 6b335e97735b7ec69de28586 / 13 / root

SHA-256: 30f7a7a938ab5f87a97e87a5f21339713e4330844a0919084c99f50be8e5bac9

Section 3 Quantitative inclusion-exclusion, page 3, Lemma 2 (Missing targets), equation (3)

For a target set $D \subseteq G$ of fixed cardinality $d_0 \ge 1$ independent of $n$, put $$Y_D = |\{1 \le t < n : S_t \in D\}|.$$ For $1 \le t_1 < \cdots < t_r < n$, assigning $S_{t_j} = a_j \in D$ prescribes consecutive block sums $a_1, a_2 - a_1, \dots, a_r - a_{r-1}, T - a_r$. The $d_0^r$ assignments at fixed times are disjoint. Lemma 2 (Missing targets). Uniformly over groups and target sets of fixed size $d_0$, $$\mathbb{P}(Y_D = 0) = e^{-d_0} + O_{d_0}\left(n^{-1} \exp\left(O_{d_0}(\log n/\log\log n)\right)\right) \quad (3)$$ as $n \to \infty$.
