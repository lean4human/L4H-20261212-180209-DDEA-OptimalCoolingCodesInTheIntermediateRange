# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal constant-power error-correcting cooling codes in the intermediate cooling range

## Original statement

    Construct optimal binary $(n,t,w,w-2)$ constant-power error-correcting cooling codes throughout the parameter range below. Give a construction of the information classes, determine the number $M$ of classes it produces, and prove that every code at the same parameters has at most $M$ classes. This certifies that $M=C'(n,t,w,w-2)$, the maximum number of information classes.
    
    Theorem Four dot Six gives the following upper bound, with the floor recording that the optimum is an integer.
    
    $$
    C'(n,t,w,w-2)\le\left\lfloor\frac{n(n-1)}{2\bigl((2w-3)(t+1)+z_{w-1}(t+1)\bigr)}\right\rfloor.
    $$
    
    For $d\ge 3$ and $x\in\mathbb Z_{\ge 0}$, the function in the denominator is given by
    
    $$
    z_d(x)=\min_{\substack{p\in\mathbb Z_{\ge 0}\\y\in[p(d-1),pd]\cap\mathbb Z}}|x-y|.
    $$

## Source or original work

    Liu, Zhang, Yu, Zhang and Ji, Optimal bounds for constant-power error-correcting cooling codes, arXiv preprint 2611.34386, first version, 25 November 2026. Section Five, Concluding remarks, the second construction task, on printed and PDF page seventeen.

## Definitions and assumptions

    Let $n,t,w$ be positive integers such that
    
    $$
    w\ge 8,\qquad w-3\le t<(w-3)\left\lfloor\frac{w-2}{3}\right\rfloor-1,\qquad n\ge t+w.
    $$
    
    Represent a binary codeword by its support $A\subseteq[n]=\{1,\dots,n\}$. A code of size $M$ has $M$ pairwise disjoint information classes of supports, with every support of size $w$. For every set $T\subseteq[n]$ of size $t$, each class contains a support disjoint from $T$. Supports in distinct classes must have Hamming distance at least $2(w-2)+1$. For supports $A,B$ of weight $w$, the distance is $2w-2|A\cap B|$, so this last condition is equivalent to $|A\cap B|\le 1$.
