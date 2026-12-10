# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fucci–Stanfill conjecture on nonvanishing of Pöschl–Teller coefficients

## Original statement

    Let $p,q$ be positive coprime integers with $p<q$, and let $\beta\in(0,\pi)\setminus\{\pi/2\}$. For each $m\in\mathbb N_0$ for which $lp+kq=m$ has a solution $(l,k)\in\mathbb N_0^2$, put $k_m=\max\{k\in\mathbb N_0:\exists l\in\mathbb N_0,\ lp+kq=m\}$. Must every complex coefficient $g_{m,j}(p/q,\beta)$ of (B.48) be nonzero for $0\le j\le k_m$?

## Source or original work

    Guglielmo Fucci and Jonathan Stanfill, The exotic structure of the spectral ζ-function for the Schrödinger operator with Pöschl–Teller potential, arXiv:2411.17860v1 (26 November 2024). Appendix B, Remark B.3, printed pp. 31–32, beginning “We point out that proving” immediately after (B.48). See §3.1.1, pp. 17–18, for the range of β, and (B.39)–(B.45), pp. 30–31, for the index set and the order bound.

## Definitions and assumptions

    Use the coefficient convention of Appendix B for $\mu=0$ and $\nu=p/q$. Let $B_n$ be the Bernoulli numbers. In (B.5) use the generalized Bernoulli polynomials and the generalized binomial coefficient $\binom{a}{k}=a(a-1)\cdots(a-k+1)/k!$, with $\binom{a}{0}=1$. The power series $t/(e^t-1)$ has constant coefficient $1$.
    
    $$
    \left(\frac{t}{e^t-1}\right)^a e^{ut}
    =\sum_{n\ge0}B_n^{(a)}(u)\frac{t^n}{n!},
    \qquad
    G_k(u,y)=\binom{u-y}{k} B_k^{(u-y+1)}(u).
    $$
    
    For $m,k\ge1$, use (B.14) and (B.17).
    
    $$
    C_m(y)=\sum_{h=0}^{m-1}\binom{2m-1}{2h}
      \frac{2^{2m}y^{2h}}{m-h}B_{2(m-h)},
    \qquad
    E_k(y)=2(2y)^{2k-1}-\frac{(2y)^{2k}}{k}-C_k(y).
    $$
    
    With an indeterminate $T$, use (B.19)–(B.20) to define the following polynomials.
    
    $$
    \mathcal E_0(y;T)=1,\qquad
    \mathcal E_j(y;T)=\tfrac12 E_j(y)T\quad(j\ge1),
    $$
    
    $$
    \mathcal P_0(y;T)=1,\qquad
    \mathcal P_k(y;T)=\sum_{j=0}^{k}4^{k-j}\mathcal E_j(y;T)G_{2(k-j)}(1-y,y)
    \quad(k\ge1).
    $$
    
    Put $y_\pm=(1\pm\nu)/2$. The recurrence (B.24)–(B.26) gives the polynomials $\Omega_k$ in $T$.
    
    $$
    \Omega_0=\frac{2^{2\nu-1}\Gamma(1+\nu)}{\Gamma(-\nu)}\cot(\beta)e^{i\pi\nu},
    \qquad
    \Omega_k=\Omega_0\mathcal P_k(y_+;T)-
      \sum_{l=0}^{k-1}\mathcal P_{k-l}(y_-;T)\Omega_l\quad(k\ge1).
    $$
    
    Take the formal logarithm in $\mathbb C[T][[x]]$ with $x=z^{-1/q}$ as in (B.32) and (B.39). Coefficient extraction gives
    
    $$
    \mathcal S_m=[x^{m+p}]\log\left(1+\sum_{k\ge0}\Omega_kx^{p+kq}\right),
    \qquad
    g_{m,j}(p/q,\beta)=[T^j]\mathcal S_m.
    $$
    
    In (B.48), the role of $T$ is played by the factor below. The resulting coefficients are independent of $\alpha$ and $z$.
    
    $$
    T=\frac{\sin(\alpha)}{-\cos(\alpha)+\sin(\alpha)
     \bigl(\gamma_E+\ln(z^{1/2})-\ln 2-i\pi/2\bigr)}.
    $$
    
    The general defining equations (B.14), (B.17), and (B.19)–(B.20) fix the convention used here. The displayed $T$ coefficient in the low-order example $\mathcal P_1$ of (B.21) exceeds the coefficient from the defining equations by $2/3$.
