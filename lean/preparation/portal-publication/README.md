# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Extreme measurements in dimension five with one rank-three and four rank-two effects

## Original statement

    Does there exist an extreme positive operator-valued measure (POVM) with finitely many outcomes on $\mathbb C^5$ whose rank vector is $(3,2_4)_5$? Exactly one effect must have rank $3$, exactly four must have rank $2$, and every other effect must have rank at most $1$.

## Source or original work

    Erkka Haapasalo and Juha-Pekka Pellonpää, Effective methods for constructing extreme quantum observables, arXiv:1809.09935v1 (26 September 2018). Journal of Physics A: Mathematical and Theoretical 53, 245301 (2020), DOI 10.1088/1751-8121/ab8d52. Section Four on page six, the final sentence of the paragraph on dimension five. Section Five on page seven, after Figure One, and Section Six on page ten report numerical evidence for existence.

## Definitions and assumptions

    A finite POVM with $N$ outcomes is a family $M=(M_j)_{j=1}^N$ of positive semidefinite complex $5\times5$ matrices with $\sum_{j=1}^N M_j=I_5$. It is extreme if for every pair of POVMs $A$ and $B$ on the same space with the same outcomes, the identities
    $$
    M_j=\tfrac12(A_j+B_j)\qquad(1\le j\le N)
    $$
    imply $A=B=M$. The rank vector records the ranks and their multiplicities and omits rank-one effects. Zero effects may be deleted because a zero matrix that is the midpoint of two positive semidefinite matrices forces both matrices to be zero.
