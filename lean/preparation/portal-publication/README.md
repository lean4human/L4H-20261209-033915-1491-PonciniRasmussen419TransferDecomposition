# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Poncini–Rasmussen Conjecture 4.19 on the unique Temperley–Lieb transfer-operator decomposition

## Original statement

    For each integer $n\ge 3$, with $\beta$ indeterminate and $l$ the degree of the minimal polynomial of $h_{u_*}$ over $\mathbb C(\beta)$, does each $u_*\in\{0,-2/\beta\}$ admit exactly one tuple consisting of a monic $f_{n,u_*}\in\mathbb C[\beta]$ and polynomials $a_i^{n,u_*}\in\mathbb C[\beta,u]$ for $1\le i<l$ such that the following polynomial identity holds?
    
    $$
    T_n(u,\beta)=\bigl(\beta[n+1]_{u^2}+2u[n]_{u^2}\bigr)1_n+
    \frac{u(\beta+2u)(2+\beta u)}{f_{n,u_*}(\beta)}
    \sum_{i=1}^{l-1}a_i^{n,u_*}(u,\beta)h_{u_*}^{\,i}.
    $$
    
    For every $b\in\mathbb C$ with $f_{n,u_*}(b)=0$, at least one polynomial $a_i^{n,u_*}(u,b)$ must be nonzero in $\mathbb C[u]$.

## Source or original work

    Xavier Poncini and Jørgen Rasmussen, Integrability of planar-algebraic models, arXiv:2206.14462v2 (12 July 2023). §4.8, p. 33, Conjecture 4.19 and (4.87). The positive-power bound is defined in (4.77) and collective root exclusion is used in (4.95)–(4.97).

## Definitions and assumptions

    Work in the Temperley–Lieb algebra $TL_n(\beta)$ over $\mathbb C(\beta)$ with unit $1_n$ and standard cup-cap generators $e_1,\ldots,e_{n-1}$. Put $[m]_x=\sum_{r=0}^{m-1}x^r$, with $[0]_x=0$. Define $R_i(u)=1_n+ue_i$. For $j,k\ge0$ with $j+k\le n-2$, set $r=n-k-1$. The interval tangle $S_{j,k}^{(n)}(u)$ of (4.41) is $R_r(u)\cdots R_{j+2}(u)e_{j+1}R_{j+2}(u)\cdots R_r(u)$, with both products empty when $r=j+1$. Equations (4.45), (4.69) and (4.74) give
    
    $$
    \begin{aligned}
    Q_n(u,\beta)&=\sum_{j=0}^{n-2}\sum_{k=0}^{n-2-j}u^{2k}S_{j,k}^{(n)}(u),\\
    T_n(u,\beta)&=\bigl(\beta[n+1]_{u^2}+2u[n]_{u^2}\bigr)1_n+u(\beta+2u)(2+\beta u)Q_n(u,\beta),\\
    h_0&=-\sum_{j=1}^{n-1} e_j,\qquad
    h_{-2/\beta}=s^{-(n-2)}Q_n(s,\beta),\quad s=-2/\beta.
    \end{aligned}
    $$
    
    The identity is in $TL_n(\beta)[u]$. In the Lean statement this algebra is represented on the direct sum of the standard modules, with basis all planar link states. The representation is faithful for indeterminate $\beta$, so it preserves both the identity and the degree $l$.
