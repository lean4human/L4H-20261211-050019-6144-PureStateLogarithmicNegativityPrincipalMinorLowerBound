# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alsing and Birrittella’s lower-bound conjecture for pure-state logarithmic negativity

## Original statement

    Set $\lvert\psi\rangle=\sum_{n,m=0}^{d-1}c_{nm}\lvert n,m\rangle$ and $\rho=\lvert\psi\rangle\langle\psi\rvert$. Write $\Gamma_B$ for partial transpose on the second subsystem in the fixed basis, so $(\rho^{\Gamma_B})_{(n,m),(p,q)}=c_{nq}\overline{c_{pm}}$. Let $\lambda_k$ be the eigenvalues of $\rho^{\Gamma_B}$, counted with multiplicity. Define its exact logarithmic negativity by
    $$
    N_e(C)=\sum_{\lambda_k<0}\lvert\lambda_k\rvert,
    \qquad LN_e(C)=\log_2\!\bigl(1+2N_e(C)\bigr).
    $$
    
    Define the principal-minor approximation by
    $$
    N_a(C)=\frac12\sum_{n=0}^{d-1}\sum_{\substack{0\le m<d\\m\ne n}}
    \bigl\lvert c_{nn}c_{mm}-c_{nm}c_{mn}\bigr\rvert,
    \qquad LN_a(C)=\log_2\!\bigl(1+2N_a(C)\bigr).
    $$
    
    Does $LN_a(C)\le LN_e(C)$ hold for every such $d$ and $C$?

## Source or original work

    Paul M. Alsing and Richard J. Birrittella. Numerical evidence for a bipartite pure state entanglement witness from approximate analytical diagonalization. April 2024 arXiv preprint. Section Three, subsection A, page four, equations eleven a and eleven b. Section Three, subsection B, page six, equation fifteen c and the following paragraph. Section Five, page eleven, discussion of general complex amplitude matrices.

## Definitions and assumptions

    Let $d$ be any positive integer. Fix the computational product basis $\{\lvert n,m\rangle\}_{0\le n,m<d}$ of $\mathbb{C}^d\otimes\mathbb{C}^d$. Take any complex amplitude matrix $C=(c_{nm})\in\mathbb{C}^{d\times d}$ with $\sum_{n,m=0}^{d-1}\lvert c_{nm}\rvert^2=\operatorname{Tr}(CC^\dagger)=1$.
