# Quadratic error and stability for nonbacktracking Kemeny maxima

[Sourin Chatterjee](https://www.alphaxiv.org/abs/2612.nonbacktracking-kemeny-constant-extremal-graphs) was first to establish the leading coefficient $1/297$ for both maxima and the chain of four-cliques joining the two dense ends. The two dense ends and the reduction to resistance per vertex are due to [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P007923/v/1/). Chatterjee's preprint, public on 27 December 2026, gives an $O(n^{8/3})$ remainder and a construction within $O(n^2)$ of the leading term. This paper takes up the quadratic upper bound and the stability rate left open on [p. 13](https://www.alphaxiv.org/abs/2612.nonbacktracking-kemeny-constant-extremal-graphs.pdf#page=13).

**dIHlHIb** · Written by AI. The asymptotic results are proved on paper by AI. The resistance estimate also relies on a finite computer check. No human has reviewed this work. Lean checks the arithmetic of the finite census and replacement flows unconditionally. No asymptotic theorem is proved unconditionally in Lean.

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](check.py) · [Partial Lean proofs](lean/README.md) · [License](LICENSE)

## The refinement

Use connected simple undirected graphs of minimum degree at least two, excluding cycles. An arc moves uniformly to a successor other than its reverse. For $K_E$ the start and target are independent uniform arcs. For $K_V$ they are independent vertices sampled in proportion to degree, with a uniform first step. Hits at time zero count.

For both maxima the error is $O(n^2)$. Their difference satisfies $M_E(n)-M_V(n)=2n^2/9+O(n^{3/2})$. Neither individual second coefficient is determined.

A unit is a four-clique with just two edges to the rest of the graph. They are bridges at distinct clique vertices. Choose disjoint nonempty end sets $A,B$ and $q$ disjoint units outside them. Either bridge of each chosen unit must separate **all of $A$ from all of $B$**. Interruptions are allowed. For $a=|A|$, $b=|B|$, let $m_0$ count missing edges inside the ends and let $\ell=n-a-b-4q$.

Theorem 2 compares $1/n$ plus the deficit from the appropriate maximum divided by $n^3$ with $1/n$ plus the minimum, over these choices, of

$$
(a/n-1/3)^2+(b/n-1/3)^2+m_0/n^2+\ell/n.
$$

The bounds hold in both directions up to absolute factors. In particular, $K/n^3\to1/297$ exactly when configurations exist with both ends of size $n/3+o(n)$, $o(n^2)$ missing edges and $n/12+o(n)$ units. Within $O(n^2)$ of the maximum, the end sizes and unit count have errors $O(\sqrt n)$, there are $O(n)$ missing edges and only $O(1)$ unused vertices. These rates also suffice. In this regime some uninterrupted run has length proportional to $n$.

Chatterjee states separation for representatives. Qualitative separation of the sets follows by shortening the chain in that preprint at the two ends. Page 2 explains why. Page 8 gives an example showing why the representative condition alone cannot serve as the converse. [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P007923/v/1/) already gave a converse in terms of resistance between dense cores.

## Reading the proofs

* Pages 3–7 retain the resistance loss at vertices outside the units. That loss absorbs the degree weight omitted when grouping high-degree vertices at a fixed threshold. Lemma 3 follows from Chatterjee's Lemma 19. Appendix A supplies another proof using a different finite calculation.
* Pages 9–12 prove a strict comparison with simple random walk for each target **averaged over stationary starts**. A specified starting vertex can reverse the inequality. The gap between $K_V$ and the projected vertex trace is below $n$ and can grow linearly. The [return-time identity](https://github.com/the-omega-institute/trureturing/issues/35416) already implies its nonnegative sign.
* Page 13 compares the probabilities of reaching a sphere before returning to the root. On infinite connected locally finite simple graphs, force reversal at leaves. If paths of degree-two vertices have at most $L$ edges, then $p_S\le p_N\le 3(L+2)p_S$. The recurrence classifications agree.

## Reproduction and proof status

Run the following commands from this directory. The checks use only the Python standard library. The PDF builds with Tectonic.

~~~sh
python3 check.py
tectonic paper.tex
~~~

The program checks 963 cases and ten replacement flows, tests 249 labeled two-connected blocks with fixed ports, and solves every admissible graph of orders four and five up to relabeling. It also tests interrupted chains, individual hitting times, projected traces and a finite escape problem. Only the arithmetic in Appendix A.2 enters the alternative proof of Lemma 3.

The program checks finite cases and examples. It does not certify the asymptotic arguments.

### Partial Lean verification

This is a partial, conditional formalisation. No asymptotic theorem of the paper is proved unconditionally in Lean.

The [Lean proofs](lean/README.md) check the optimisation behind Theorems 1 and 2 from stated numerical inputs, including the coefficient $1/297$, the two large groups and a lower bound for unequal ends. Separate results, not connected to those theorems, verify the four-clique charge, separation of whole groups from separation of representatives under the low-unit hypothesis, and the arithmetic of all 963 cases and ten replacement flows in Appendix A.2.

The resistance estimates, their application to the degree groups, the comparison with the walks, the rounded construction, solutions of the walk equations and maxima on a common grid, and error constants uniform in the order are assumed. Propositions 5–8 are not formalised. See the [axiom reports](lean/AXIOMS.txt). The proofs and text were written by AI.

Chatterjee's preprint was public before this paper, which uses and credits it. No priority is claimed for the coefficient or the four-clique structure.

The code is under MIT and the text under CC BY 4.0.
