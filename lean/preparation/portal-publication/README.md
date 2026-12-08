# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Example 11 on the unique offset with constant difference on indices 0 through 5000

## Original statement

    For each positive integer $c$, let $(a,b)$ and $(a^*,b^*)$ be the complementary solutions for offsets $c$ and $c+1$. Define
    $$
    m(c)=\min_{0\le n\le 5000}(a^*_n-a_n), \qquad
    M(c)=\max_{0\le n\le 5000}(a^*_n-a_n).
    $$
    Is $2$ the only value of $c$ for which $m(c)=M(c)$?

## Source or original work

    Clark Kimberling and Peter J. C. Moses. Complementary Equations with Advanced Subscripts. Journal of Integer Sequences 24 (2021), Article 21.3.3. Published 6 February 2021. §4, equation (11) on printed p. 9, and the definitions and question immediately following Example 11 on printed p. 10. §1, p. 2 gives the complement convention.

## Definitions and assumptions

    At offset $d$, both sequences $A^{(d)}$ and $B^{(d)}$ are strictly increasing, indexed by $\mathbb{N}_0=\{0,1,2,\ldots\}$, and their ranges partition the positive integers. They satisfy $B^{(d)}_0=1$ and $A^{(d)}_n=B^{(d)}_{2n}+B^{(d)}_{4n}+d$ for every $n\in\mathbb{N}_0$. Use $(a,b)=(A^{(c)},B^{(c)})$ and $(a^*,b^*)=(A^{(c+1)},B^{(c+1)})$. Take signed differences in $\mathbb{Z}$. The extrema include both endpoints of the index window. The offset $c$ ranges over all positive integers.
