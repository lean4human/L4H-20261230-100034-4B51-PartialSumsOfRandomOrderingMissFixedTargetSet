# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Probability that the partial sums of a random ordering avoid a fixed set of group elements

## Original statement

    Fix an integer $d_0\ge1$. Let $G$ be a finite abelian group of order $n$, let $D\subseteq G$ have exactly $d_0$ elements, and for a uniformly random ordering $x_1,\dots,x_n$ of $G$ let $Y_D$ be the number of times $t$ with $1\le t<n$ and $x_1+\dots+x_t\in D$. Then there are constants $C$, $K$ and $n_0$ depending only on $d_0$ such that $$\left|\mathbb{P}(Y_D=0)-e^{-d_0}\right|\le\frac{C}{n}\exp\left(\frac{K\log n}{\log\log n}\right)$$ whenever $n\ge n_0$.

## Source or original work

    Weiming Kong states this as Lemma 2 of a 2026 arXiv preprint on Lev's conjecture and proves it by inclusion and exclusion over time tuples, using both inequalities of Lemma 1.

## Definitions and assumptions

    The ordering is uniform over all $n!$ bijections. Only the times $1\le t<n$ are counted, so the full sum is excluded. The constants depend on $d_0$ and not on the group or on the choice of $D$. Logarithms are natural.
