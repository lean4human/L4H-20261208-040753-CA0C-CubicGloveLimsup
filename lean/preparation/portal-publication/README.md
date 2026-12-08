# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cubic glove numbers in the limit (Byrne, Sherwood and Wilmarth, Problem 2)

## Original statement

    For a finite undirected simple graph $G$, let $\mathrm{gl}(G)$ be the minimum number of distinct physical gloves used in a clean handshake schedule in the sense of Definition 1. Each vertex is a player and each edge is performed exactly once. A glove has two reversible sides whose labels are initially empty. In a one-glove move the two players directly touch opposite sides. In a two-glove move the worn sides are directly touched and the two outside sides both receive the union of their previous label sets. Each directly touched side gains its player's label, and every other side keeps its labels. A move is clean if each directly touched side previously held only labels of the player touching it, if any.
    
    For each even integer $n\ge4$, let $M_{\mathrm{gl}}(3,n)$ be the maximum of $\mathrm{gl}(G)$ over all $n$-vertex simple $3$-regular graphs, including disconnected graphs. Determine the limiting upper value asked for in Problem 2. The equality to verify is
    $$
    \limsup_{\substack{n\to\infty\\n\ge4,\; n\ {\rm even}}}
      \frac{M_{\mathrm{gl}}(3,n)}{n}=\frac12.
    $$

## Source or original work

    John Byrne, Colby Sherwood and Brian Wilmarth, Clean handshake sequences, arXiv:2610.17602v2 (2026), §4, Problem 2, pp. 14–15, and Definition 1, pp. 2–3.

## Definitions and assumptions

    The graphs are finite, undirected, simple, and 3-regular, with no connectivity requirement. The limit is over all positive admissible orders, exactly the even integers at least four.
