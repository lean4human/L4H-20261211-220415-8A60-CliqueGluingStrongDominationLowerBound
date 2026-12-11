# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A lower bound for strong domination under clique gluing

## Original statement

    Must the following inequality hold for every clique gluing described below?
    
    $$\gamma_{\mathrm{st}}(G)\ge \gamma_{\mathrm{st}}(G_1)+\gamma_{\mathrm{st}}(G_2)-1-\Sigma_{X,Y}.$$

## Source or original work

    Saeid Alikhani, Nima Ghanbari and Michael A. Henning. Strong domination number of graphs from primary subgraphs. Quaestiones Mathematicae, volume 49, issue 2, pages 195–211, 2026. Page 202, Problem One, Equation Four.

## Definitions and assumptions

    Let $r\ge 2$ be an integer. Let $G_1$ and $G_2$ be finite connected simple graphs, each on at least $r+1$ vertices, with enumerated cliques $A=\{u_1,\ldots,u_r\}$ and $B=\{v_1,\ldots,v_r\}$, respectively. Form $G$ from their disjoint union by identifying $u_i$ with $v_i$ for each $i=1,\ldots,r$ and retaining the edges of both factors as simple edges.
    
    Write $N_H(x)$ for the set of neighbors of $x$ in a graph $H$. Set $X_i=N_{G_1}(u_i)\setminus A$ and $Y_i=N_{G_2}(v_i)\setminus B$, and define
    $$\Sigma_{X,Y}=\sum_{i=1}^{r}|X_i|+\sum_{i=1}^{r}|Y_i|.$$
    
    A vertex set $D$ in $H$ is strongly dominating if every vertex $x\in V(H)\setminus D$ has a neighbor $y\in D$ with $\deg_H(x)\le \deg_H(y)$. Write $\gamma_{\mathrm{st}}(H)$ for the minimum size of a strong dominating set in $H$.
