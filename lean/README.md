# Partial proof of the Kemeny bounds

[Graphs.lean](Graphs.lean) defines both means by first-hit equations on arcs and tests separation of the whole end sets. Its main result, `Graphs.two_sided`, proves a **conditional** version of Theorem 2. It compares the deficit from the maximum with the minimum configuration error. One vertex has size $z$, the scaled order is $n$, and `score` is $9n^2F$. The error parameter $c$ is free. The asymptotic statement needs $c/z$ bounded independently of the order, which is not proved here. The same framework gives conditional bounds for both maxima and [their difference](Difference.lean).

The proofs establish the mass bound, absorption of omitted degree weight, the coefficient $1/297$, the two large groups and the converse estimate for unequal ends. Separate proofs check the four-clique minimum, the step from representatives to whole groups, and the arithmetic of [all 963 cases and ten replacement flows](Blocks.lean) in Appendix A.2. These are not used by `Graphs.two_sided`.

The main missing part is a proof of [the numerical inputs](Stability.lean) for every graph. This includes the resistance and degree estimates and their connection to the walk equations. The rounded family, existence of the walk solutions and maxima on a common grid, and the pointwise walk correction also remain assumptions. The asymptotic statements and Propositions 5–8 retain their paper proofs.

Run `sh check.sh` here with Lean 4.19.0 on the search path. A clean replay took 34.2 seconds with one worker. Only the standard distribution is needed. The script compares all 28 axiom reports with [AXIOMS.txt](AXIOMS.txt). The finite checks use kernel reduction. No axioms were added.

Written by AI systems. No human has reviewed this work.

By dIHlHIb.
