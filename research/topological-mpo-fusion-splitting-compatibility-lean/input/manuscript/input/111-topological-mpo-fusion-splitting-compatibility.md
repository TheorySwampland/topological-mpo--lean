# 111. Fusion and splitting compatibility for topological injective MPOs

[Main comparison table](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-111)

Stable problem ID: 111. Admitted 2026-10-26.

Research and assessment date: **2026-10-26**, Asia/Shanghai.

**Well-posedness: Pass after clarification. Precision: A. Open status: Supported open.**

[Admission audit](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/broad-expansion-third-admission-audit-2026-10-26.md) · [Screening S11](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/hep-th-broad-expansion-screening-2026-10-23.md#s11-fusionsplitting-compatibility-for-topological-injective-mpos) · [Evaluation criteria](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md)

Scope: a **candidate affirmative answer to a source question**, namely Question 1 of [Inamura, 2602.12053v3, Section VII](https://arxiv.org/html/2602.12053v3#S7). The selected tensor class is fixed by that version. The proposition concerns microscopic tensor compatibility; it does not quantify over every conceivable realization of noninvertible symmetry in QFT.

## Fixed proposition

Take a finite-dimensional complex on-site Hilbert space \(H\), finite-dimensional complex bond Hilbert spaces \(V_X,V_Y\), and translation-invariant tensors

\[
 O_U:V_U\otimes H\longrightarrow H\otimes V_U,
 \qquad U=X,Y.
\]

Require \(O_X,O_Y\) to be topological injective tensors in **Definition IV.1, including both (IV.10) and (IV.11)** of the pinned source. Injectivity is for the virtual-to-physical flattening, as specified in Section IV.1; it is not invertibility of the operator on the chain. Tensor contractions, adjoints, transfer matrices and periodic closure use that section's conventions. An initial finite blocking to obtain these inputs is permitted, after which the resulting tensors are the datum.

For a positive integer \(L\), write \(D_L[O]\) for the operator on \(H^{\otimes L}\) obtained by ordinary periodic contraction of the virtual bonds. An admissible datum also includes a finite, nonempty list of injective channel tensors \(\{O_z\}_{z\in S}\), with their bond spaces \(V_z\), such that

\[
 D_L[O_X]D_L[O_Y]=\sum_{z\in S}D_L[O_z]
 \qquad\text{for every integer }L\geq1.
\]

This is the source's (V.1), with chain-length quantification explicit. The list retains multiplicities: two different labels may represent equivalent channel tensors. A general length-dependent linear combination is not a substitute for this identity. **Only injectivity of the channels is assumed; their topological property is not assumed.**

Use the positive left and right Perron eigenmatrices of each transfer matrix, with each matrix normalized to trace one. Their eigenvalue is its spectral radius, which need not be one. This is a choice of representatives for the fixed-point rays, not a rescaling of the physical MPO. Equivalently, the source permits arbitrary positive normalizations; the nonzero constants in (V.5)–(V.6) absorb those choices.

For an integer \(b\geq1\), let \(O^{[b]}\) denote literal blocking of \(b\) adjacent physical sites, as in (IV.3). Its physical space is \(H^{\otimes b}\). No ancillary sites, projection onto a constrained physical subspace, or alteration of the represented periodic operators is allowed.

**Proposition.** For every admissible datum there exist one finite blocking size \(b\), simultaneous linear maps

\[
 \phi_z:V_X\otimes V_Y\to V_z,
 \qquad \overline\phi_z:V_z\to V_X\otimes V_Y
 \quad(z\in S),
\]

and constants \(a_z^l,a_z^r,b_z^l,b_z^r\in\mathbb C\setminus\{0\}\), satisfying the following identities for the blocked tensors:

1. The channel-extraction identity **(V.2)** for every positive number of physical legs, and the channel-summed reconstruction identity **(V.3)**, jointly constituting Definition V.1.
2. Both broken-zipper identities **(V.4)**, constituting Definition V.2.
3. All four two-sided-zipper identities **(V.5)–(V.6)**, with the specified Perron eigenmatrices, constituting Definition V.3.

These are equalities of the full finite tensors with every uncontracted index free. The identities and arrow conventions are fixed by [Sections V.1–V.2](https://arxiv.org/html/2602.12053v3#S5.SS1), or equivalently printed pages 34–35 of the [pinned PDF](https://arxiv.org/pdf/2602.12053v3). They are not equalities only after a periodic trace. The same \(b\), maps and constants work for the whole channel list and all lengths; they may depend on the datum. The bar on \(\overline\phi_z\) is a name for a splitting map, not a requirement that it equal \(\phi_z^\dagger\). No zero-physical-leg identity is added to (V.2).

This statement does not impose the stronger ordinary zipper equation (V.7), a pentagon equation, or the existence of a preassigned fusion-category action. Ordinary invertible virtual gauge changes in (IV.2), with the induced changes of maps and fixed points, are representation changes. They do not permit changing an operator's normalization as a function of chain length.

## Well-posedness audit

**Precision A.** **Pass after clarification.** The source definitions supply finite-dimensional maps and exact contraction identities. The quantifiers fix the initial class, repeated channels, allowed blocking and the uniformity in length. Existence of the desired maps is the conclusion, rather than an unprovided prerequisite for defining the problem.

Several distinctions are necessary for this verdict:

- A periodic decomposition is weaker than the desired local identities. The audit does not infer local compatibility merely from the fundamental theorem of MPS/MPO.
- In (V.3), the sum \(\sum_z\overline\phi_z\phi_z\) is inserted **between two composite tensors**. Replacing (V.3) by \(\sum_z\overline\phi_z\phi_z=I_{V_X\otimes V_Y}\) would add an unjustified condition on virtual directions invisible to the MPO. The pinned identity is retained literally.
- No mutual orthogonality, isometry or adjoint relation is imposed on the channel maps. Repeated channels are labelled copies and remain in the sum. Thus the statement does not inadvertently restrict to multiplicity-free fusion.
- The Perron normalization fixes scalar conventions while leaving the physical transfer eigenvalues unchanged. Setting all transfer eigenvalues to one independently could destroy the assumed operator fusion identity and is not done.
- The output channels are not required in advance to satisfy Definition IV.1. Their topological character is among the consequences of the requested compatibility conditions, so assuming it would partly build the answer into the input.
- This is a finite-tensor statement with uniform blocking, not a thermodynamic approximation. Approximate identities on long rings do not suffice.

A counterexample must provide admissible finite data and show that **no finite blocking and no allowed simultaneous maps** meet the stated identities. Failure for one arbitrary choice of fusion maps, failure of the stronger zipper condition, or a constrained anyon-chain representation outside the input class is insufficient. Conversely, a finite-family construction is only a partial result unless it covers every admissible datum.

## Open-status audit

**Supported open, checked 2026-10-26.** The primary arXiv record for [2602.12053](https://arxiv.org/abs/2602.12053) still identifies v3, revised August 26, 2026, as the latest version. Its Section VII explicitly leaves Question 1 unanswered. Section V.1 distinguishes the available extraction maps from the additional reconstruction condition; Section V.2 leaves the general compatibility conditions unproved. The source establishes the required conditions for its matrix-product-unitary, nonanomalous fusion-category and finite-abelian Kramers–Wannier examples. Those examples are baseline, not the new target.

Two nearby developments do not settle this exact proposition:

1. [Wen–Inamura–Schäfer-Nameki, 2605.15194v1, Theorem 1.1 and Sections 2–3](https://arxiv.org/html/2605.15194v1#S1) constructs QCA-refined realizations for weakly integral fusion categories. Its index constraints assume defect properties, and its introduction explicitly retains the general weak-integrality necessity question. Existence of a construction for each category does not supply compatible maps for every specified MPO datum.
2. [On the structure of categorical duality operators, 2603.09949v2, Theorem 1.2 and Corollary 1.3](https://arxiv.org/html/2603.09949v2) treats duality operators associated with a physical boundary subalgebra and their emergent categorical symmetries. No theorem identifying every Definition-IV.1 datum with this operator-algebraic setup, and deriving (V.2)–(V.6) for it, was located. Its conclusion about that class cannot replace the missing tensor-level implication.

The arXiv records of these comparison papers remain at v1 and v2 respectively. Targeted searches used the source identifier and title, the two zipper-condition names, topological injective MPOs, and index homogeneity. No later proof or counterexample of the specified statement was located. This is a literature-status judgment, not verification of every cited proof or a guarantee against unpublished results.

The stronger (V.7) has known counterexamples already within matrix product unitaries. It is deliberately absent. Its failure is neither evidence that the present target is proved nor a counterexample to the present target.

## Current significance

**Pure theoretical physics: Tier 2, lower.** Range: Tier 3 upper–Tier 2 lower; medium confidence. A complete affirmative result would derive a microscopic index constraint for the full specified MPO class, removing the extra tensor-compatibility hypothesis. Combined with the source's Section V results and Section VII Corollary 1, it would establish the weak-integrality obstruction for finite unitary fusion-category systems represented in this class, including the source's QCA mixing prescription. This gives a substantive restriction on realizable noninvertible lattice symmetry. The assessment credits neither the already-established converse construction nor a theorem for all definitions of continuum or lattice symmetry.

**Mathematics: Tier 2, lower.** Range: Tier 3 upper–Tier 2 upper; medium confidence. The advance would connect an operator identity on every finite ring to simultaneous exact tensor relations controlling channel indices. It supplies a structural theorem in tensor-network and mathematical-physics representation theory beyond the known examples and weaker extraction result. It does not classify all fusion categories, prove Property F, or establish the full weak-integrality conjecture independently of the chosen realization class.

A counterexample would show that these sufficient tensor identities are not automatic. It would not, by itself, refute index homogeneity or weak integrality: both are weaker consequences and could survive by a different argument. Its significance must be judged from the failed condition and the physical role of the example, separately from the affirmative rating.

## Relation to existing atlas targets

The [fermionic lattice-onsiteability problem #96](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/96-fermionic-lattice-onsiteability.md) fixes finite-group fermionic actions and asks for a circuit-level onsiteability criterion. The present target instead concerns noninvertible bosonic MPO channels and their index compatibility. Neither proposition contains the other. The earlier unadmitted Property F direction asks about braid-group representations of categories; it is also a separate target. No new numbered subproblem is required for the weak-integrality consequence of this proposition.
