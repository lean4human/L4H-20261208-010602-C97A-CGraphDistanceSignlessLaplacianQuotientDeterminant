# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed form for the distance signless Laplacian quotient determinant of a C-graph

## Original statement

    Let $G=C(\alpha_1,\ldots,\alpha_m)$ be a C-graph. Start with the edgeless graph on $\alpha_1$ vertices and, at each step $i\ge2$, take the complement of the disjoint union of the preceding graph and the clique $K_{\alpha_i}$. Let $m\ge2$ be even and let all block sizes $\alpha_i$ be positive integers. Then $G$ is connected.
    
    The distance signless Laplacian is $D^Q(G)=\operatorname{diag}(\operatorname{Tr})+D(G)$, where $D(G)$ is the distance matrix and $\operatorname{Tr}(v)$ is the sum of the distances from $v$. Index the blocks by $1,\ldots,m$. Set $c_i=1$ for odd $i$ and $c_i=2$ for even $i$, and write $r_i=3-c_i$. The common transmission in block $i$ is
    $$T_i=(\alpha_i-1)c_i+\sum_{j\ne i}\alpha_j r_{\max(i,j)}.$$
    The equitable quotient $Q_{D^Q}$ of Theorem 10.5 has diagonal entries $T_i+(\alpha_i-1)c_i$ and off-diagonal entries $\alpha_j r_{\max(i,j)}$.
    
    Give a closed form for $\det(xI_m-Q_{D^Q})$. The Lean target states the weighted path-matching formula and its continuant form. Put $b_i=(x-T_i+c_i)/\alpha_i-c_i$, $d_m=b_m$, and for $i<m$ set $d_i=b_i+b_{i+1}+2r_{i+1}$ and $s_i=-b_{i+1}-r_{i+1}$. With $M$ ranging over all matchings of the path on $1,\ldots,m$ and $V(M)$ the vertices covered by $M$, put
    $$W=\sum_M\prod_{\{i,i+1\}\in M}(-s_i^2)\prod_{j\notin V(M)}d_j.$$
    The identity is $\det(xI_m-Q_{D^Q})=(\prod_i\alpha_i)W$, with $W=K_m$ for $K_0=1$, $K_1=d_1$ and $K_i=d_iK_{i-1}-s_{i-1}^2K_{i-2}$ for $2\le i\le m$.

## Source or original work

    Manna, Mandal and Tura, arXiv:2611.06981v1, Open Problem 14.6, determinant clause. Mandal and Manna recorded the same gap in arXiv:2610.08599v1, §4.4 after Theorem 4.6.

## Definitions and assumptions

    The number of blocks is even and at least two, every block size is a positive integer, and the transmissions are the distance row sums of the C-graph. The identities are over the rational polynomial ring.
