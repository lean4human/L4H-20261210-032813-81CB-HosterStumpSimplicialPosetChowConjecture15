# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hoster–Stump Conjecture 1.5 on Chow polynomials of simplicial posets

## Original statement

    For $Q=\widehat P$ or $Q=\widehat P^*$ and $T\subseteq\{1,\ldots,n\}$, let $\alpha_Q(T)$ count maximal chains in the rank-selected subposet retaining the elements of ranks in $T$ and the least and greatest elements. Define its flag $h$-vector by
    
    $$\beta_Q(S)=\sum_{T\subseteq S}(-1)^{|S\setminus T|}\alpha_Q(T).$$
    
    In particular, $\beta_{\widehat P^*}(S)=\beta_{\widehat P}(\{n+1-s:s\in S\})$. A set $S$ of integers is isolated if $i\in S$ implies $i+1\notin S$. Define the Chow and augmented Chow polynomials by
    
    $$H_Q(x)=\sum_{\substack{S\subseteq\{2,\ldots,n\}\\ S\,\text{isolated}}}\beta_Q(S)x^{|S|}(1+x)^{n-2|S|},$$
    
    $$H_Q^{\mathrm{aug}}(x)=\sum_{\substack{S\subseteq\{1,\ldots,n\}\\ S\,\text{isolated}}}\beta_Q(S)x^{|S|}(1+x)^{n+1-2|S|}.$$
    
    Conjecture 1.5 asserts that for every such $P$, the polynomials $H_{\widehat P}$, $H_{\widehat P^*}$ and $H_{\widehat P}^{\mathrm{aug}}$ are real-rooted. Moreover, both $H_{\widehat P}$ and $H_{\widehat P^*}$ interlace the common augmented polynomial $H_{\widehat P}^{\mathrm{aug}}=H_{\widehat P^*}^{\mathrm{aug}}$.
    
    Real-rooted means that every complex zero is real. For the monic polynomials of degrees $n$ and $n+1$ here, interlacing means that their real roots, listed in weakly decreasing order with multiplicities as $a_1,\ldots,a_n$ and $b_1,\ldots,b_{n+1}$, satisfy $b_i\ge a_i\ge b_{i+1}$ for all $1\le i\le n$. Prove or disprove the entire assertion.

## Source or original work

    Elena Hoster and Christian Stump, Chow polynomials of simplicial posets with positive h-vector are real-rooted, arXiv:2508.15538v1 (21 August 2025). §1, Conjecture 1.5, p. 3 (PDF p. 3). Definitions in §1, p. 1, equations (1.1)–(1.2) and the flag h-vector formula. Interlacing in §2, p. 4. Dual rank reversal on pp. 2 and 8.

## Definitions and assumptions

    Let $P$ be any finite partially ordered set with a least element $\hat 0$ such that, for some $n\ge 0$, every maximal element $m$ has lower interval $[\hat 0,m]$ isomorphic as a poset to the Boolean lattice of subsets of an $n$-element set. Thus $P$ is a graded simplicial poset of rank $n$. Let $\widehat P$ be obtained from $P$ by adjoining a new greatest element $\hat 1$, of rank $n+1$, and write $\widehat P^*$ for its order dual. No nonnegativity hypothesis on the ordinary $h$-vector of $P$ is imposed.
