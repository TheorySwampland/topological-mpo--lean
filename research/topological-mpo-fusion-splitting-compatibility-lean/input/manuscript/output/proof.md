# Fusion and splitting compatibility after two-site blocking

**Result: affirmative, pending independent review.** For the datum fixed in [Physics Atlas 111](../input/111-topological-mpo-fusion-splitting-compatibility.md), the proposition follows with the universal further blocking size \(b=2\). The two inputs must already satisfy both identities in Definition IV.1. This result does not bound any initial blocking needed to produce those inputs.

The proof below constructs the simultaneous maps and all four nonzero constants. It does not assume that the channels are topological. The argument uses the specified periodic identity at every length, including its multiplicities, and never rescales a physical MPO. The conclusion is a research derivation, not an independently reviewed result.

## Source and convention

The tensor definitions are those of [Inamura, arXiv:2602.12053v3](https://arxiv.org/pdf/2602.12053v3), Definition IV.1 and Definitions V.1–V.3, printed pages 18 and 34–35. The diagrams on those pages were inspected directly; the local [author source](../input/arxiv-2602.12053v3/source/Tens_Prod.tex) omits the diagram files. All subsequent lemmas are derived here.

For a tensor \(A\), write \(A^{ij}\) for its virtual matrix at physical output \(i\) and input \(j\), acting from the left virtual bond to the right virtual bond. Thus a word with sites \(p_1,\ldots,p_n\), in spatial order, has virtual matrix \(A^{p_n}\cdots A^{p_1}\). Each \(p_t\) denotes an output/input pair. Its periodic coefficient is the trace of that matrix.

For matrices \(M\) on the virtual space, define

\[
\begin{aligned}
\mathcal E^A_{jk}(M)&=\sum_i A^{ij}M(A^{ik})^\dagger,\\
\mathcal F^A_{ik}(M)&=\sum_j A^{ij}M(A^{kj})^\dagger,\\
\mathcal E_A(M)&=\sum_{i,j}A^{ij}M(A^{ij})^\dagger.
\end{aligned}
\]

The adjoint of \(\mathcal E_A\) is with respect to the trace pairing. In this orientation, the source's left Perron matrix is propagated by \(\mathcal E_A\), and its right Perron matrix by \(\mathcal E_A^*\). The dagger on a virtual matrix denotes its ordinary matrix adjoint.

For a positive definite left boundary matrix \(L\), the left identities (IV.10) and (IV.11) become, respectively,

\[
\mathcal E^A_{uv}\bigl(\mathcal E^A_{jk}(L)\bigr)
=\delta_{jk}\mathcal E^A_{uv}(L),
\qquad
\mathcal F^A_{uv}\bigl(\mathcal F^A_{ik}(L)\bigr)
=\delta_{ik}\mathcal F^A_{uv}(L).
\tag{1}
\]

There are reflected identities at a right boundary \(R>0\). We will use these equations for noninjective tensors as well. In that use, they are simply tensor equations with positive boundary matrices; no assertion that \(L,R\) are Perron matrices is implicit.

If the physical dimension is \(d\), tracing the two physical sites in these equations yields

\[
\mathcal E_A^2(L)=d\mathcal E_A(L),
\qquad
\mathcal E_A^{*2}(R)=d\mathcal E_A^*(R).
\tag{2}
\]

In particular, (2) is not the assertion \(\mathcal E_A^2=d\mathcal E_A\) as superoperators.

## Product boundary identity

Let the unblocked physical dimension be \(h=\dim H\), and set

\[
C_0^{ij}=\sum_a X^{ia}\otimes Y^{aj}.
\]

Let \(L_X,R_X,L_Y,R_Y\) be the trace-one Perron matrices specified in the problem. Put

\[
L=L_X\otimes L_Y,\qquad R=R_X\otimes R_Y.
\tag{3}
\]

**Lemma 1.** The two-site blocked product \(C=C_0^{[2]}\) satisfies all four equations (IV.10)–(IV.11) with the positive definite boundary matrices (3), whether or not \(C\) is injective.

**Proof.** For any tensor \(A\) with a specified left boundary \(L_A\), write

\[
K_A(n;\mathbf j,\mathbf k)
=\sum_{\mathbf i}
A^{i_nj_n}\cdots A^{i_1j_1}L_A
(A^{i_1k_1})^\dagger\cdots(A^{i_nk_n})^\dagger.
\]

Repeated application of the first equation in (1) for \(X\) gives

\[
K_X(n;\mathbf a,\mathbf b)
=\left(\prod_{t=1}^{n-1}\delta_{a_tb_t}\right)
K_X(1;a_n,b_n).
\tag{4}
\]

Expanding the intermediate physical labels of the product gives the exact expression

\[
K_{C_0}(n;\mathbf j,\mathbf k)
=\sum_{\mathbf a,\mathbf b}
K_X(n;\mathbf a,\mathbf b)\otimes
Y^{a_nj_n}\cdots Y^{a_1j_1}L_Y
(Y^{b_1k_1})^\dagger\cdots(Y^{b_nk_n})^\dagger.
\]

Use (4). The first \(n-1\) intermediate labels now contract as the output labels of \(K_Y(n-1)\). Applying the same identity to \(Y\) removes its first \(n-2\) physical sites. For \(n\geq2\), this proves

\[
K_{C_0}(n;\mathbf j,\mathbf k)
=\left(\prod_{t=1}^{n-2}\delta_{j_tk_t}\right)
K_{C_0}\bigl(2;(j_{n-1},j_n),(k_{n-1},k_n)\bigr).
\tag{5}
\]

With \(n=4\), equation (5) is the left (IV.10) identity for \(C=C_0^{[2]}\). Reflection proves the right identity with \(R\). For (IV.11), sum physical input labels instead of output labels, and first simplify the \(Y\) layer, then the \(X\) layer. This gives the other two identities. All virtual and uncontracted physical indices remain free. ∎

Literal blocking commutes with taking this product: \(C=X^{[2]}Y^{[2]}\). Its physical dimension is

\[
d=h^2.
\]

The Perron matrices of \(X^{[2]}\) and \(Y^{[2]}\) have the same trace-one representatives as those of \(X,Y\), since their transfer maps are squared. Thus (3) uses exactly the input boundary matrices required for the blocked problem.

## Reduction of the virtual space

The next lemma uses only (2), not the remaining physical-index information in (1).

**Lemma 2.** Suppose a finite family of virtual matrices \(C_p\) has positive definite matrices \(L,R\) satisfying (2), with \(d>0\). Then there are a space \(K\) and maps

\[
f:V\longrightarrow K,\qquad g:K\longrightarrow V,\qquad fg=I_K,
\]

such that, with \(A_p=fC_pg\) and \(P=gf\),

\[
C_qPC_p=C_qC_p \quad\text{for all }p,q.
\tag{6}
\]

Moreover, the family \(A_p\) is completely reducible, and its positive-word traces equal those of \(C_p\).

**Proof.** Define

\[
L_1=\mathcal E_C(L),\qquad R_1=\mathcal E_C^*(R),
\]

so that \(\mathcal E_C(L_1)=dL_1\) and \(\mathcal E_C^*(R_1)=dR_1\). Positivity and the strict positivity of \(L,R\) give

\[
S=\operatorname{ran}L_1=\sum_p\operatorname{ran}C_p,
\qquad
N=\ker R_1=\bigcap_p\ker C_p.
\tag{7}
\]

Let

\[
W=S\cap N,\qquad K=S\ominus W.
\tag{8}
\]

Here the orthogonal complement is taken inside \(S\), using the original virtual Hilbert structure. Take \(g\) to be inclusion of \(K\) into \(V\), and \(f=g^\dagger\) to be orthogonal projection onto \(K\). Thus \(P=gf\) is the ambient orthogonal projection onto \(K\).

Each \(C_p\) has image in \(S\). On \(S\), the map \(I-P\) has image in \(W\subseteq N\), and every \(C_q\) kills \(N\). This proves (6).

The induced matrices

\[
L_K=fL_1f^\dagger,\qquad R_K=g^\dagger R_1g
\tag{9}
\]

are positive definite on \(K\). For \(L_K\), this follows because \(L_1\) is strictly positive on its range \(S\). For \(R_K\), a null vector would lie in \(K\cap N\subseteq K\cap W=0\).

They satisfy

\[
\mathcal E_A(L_K)=dL_K,\qquad
\mathcal E_A^*(R_K)=dR_K.
\tag{10}
\]

Indeed, \(L_1\) is supported on \(S\) and \(C_p(I-P)|_S=0\), so

\[
\mathcal E_A(L_K)
=f\mathcal E_C(PL_1P)f^\dagger
=f\mathcal E_C(L_1)f^\dagger=dL_K.
\]

For the second equation, \(R_1\) kills \(W\), so its sesquilinear form on \(S\) agrees with that of \(PR_1P\). Since \(C_pg\) takes values in \(S\),

\[
\mathcal E_A^*(R_K)
=g^\dagger\sum_pC_p^\dagger PR_1PC_pg
=g^\dagger\mathcal E_C^*(R_1)g=dR_K.
\]

To prove complete reducibility, introduce, for this proof only,

\[
T_p=d^{-1/2}L_K^{-1/2}A_pL_K^{1/2}.
\]

Their completely positive map \(\Phi\) is unital, and

\[
\rho=L_K^{1/2}R_KL_K^{1/2}>0,
\qquad \Phi^*(\rho)=\rho.
\]

Let \(Q\) be the orthogonal projection onto any common invariant subspace of the \(T_p\). Invariance implies that \(\Phi(Q)\) is supported on \(Q\). Unitality gives \(0\leq\Phi(Q)\leq I\), hence \(0\leq\Phi(Q)\leq Q\). But

\[
\operatorname{tr}\bigl(\rho[Q-\Phi(Q)]\bigr)=0.
\]

Strict positivity of \(\rho\) gives \(\Phi(Q)=Q\). Therefore \(\Phi(I-Q)=I-Q\), and positivity of each summand implies \(QT_p(I-Q)=0\) for every \(p\). Thus the subspace is reducing. Decomposing repeatedly proves complete reducibility of \(T_p\), and hence of \(A_p\). The temporary scalar \(d^{-1/2}\) is only used in this argument about invariant subspaces; it does not replace or rescale any tensor in the datum or the construction.

Finally, write \(V=S\oplus S^\perp\). Every \(C_p\) has zero bottom row in that decomposition. Inside \(S=W\oplus K\), its restriction has zero \(W\)-column because it kills \(W\). The other diagonal block is \(A_p\). Consequently

\[
\operatorname{tr}(C_{p_n}\cdots C_{p_1})
=\operatorname{tr}(A_{p_n}\cdots A_{p_1})
\quad(n\geq1).
\tag{11}
\]

This trace statement includes length one. ∎

Equation (6) immediately yields the positive-length extraction and broken identities for the single core:

\[
\begin{aligned}
fC_{p_n}\cdots C_{p_1}g&=A_{p_n}\cdots A_{p_1},\\
fC_qC_p&=A_qfC_p,\\
C_qC_pg&=C_qgA_p.
\end{aligned}
\tag{12}
\]

No assertion that \(P=I_V\) is needed.

## Identification of the prescribed channel

Let \(B_z=O_z^{[2]}\), keeping all labels and multiplicities. Each \(B_z\) is injective: its virtual matrices span the full matrix algebra. This span property persists under literal blocking, since the original matrices span the identity as well as every matrix. In particular, each \(B_z\) is a nonzero irreducible representation of the free algebra on the blocked physical labels.

By the assumed periodic identity and (11),

\[
\operatorname{tr}(A_{p_n}\cdots A_{p_1})
=\sum_{z\in S}\operatorname{tr}(B_{z,p_n}\cdots B_{z,p_1})
\quad(n\geq1).
\tag{13}
\]

**Lemma 3.** Equation (13) gives an isomorphism of representations

\[
U:K\xrightarrow{\sim}\bigoplus_{z\in S}V_z,
\qquad
UA_pU^{-1}=\bigoplus_{z\in S}B_{z,p}.
\tag{14}
\]

**Proof.** Lemma 2 makes the left representation semisimple. The right representation is a direct sum of irreducibles. Neither has a simple constituent on which all generators act as zero. This is immediate for the injective \(B_z\). For \(A\), use the reducing decomposition of the unital family \(T_p\) in the preceding proof: on any nonzero summand, \(\sum_pT_pT_p^\dagger=I\), so the family cannot vanish identically there.

For completeness, the omission of the empty word in (13) causes no dimension ambiguity. Let \(\mathcal B\) be the finite-dimensional unital image algebra on the direct sum of the two representations. This is a semisimple algebra, since it acts faithfully on a semisimple module. Let \(\mathcal J\) be the linear span in \(\mathcal B\) of all positive words in the generators. It is a two-sided ideal, and \(\mathcal B/\mathcal J\) is either zero or the scalar algebra. A nonzero quotient would be a simple constituent with all generators zero. Every simple factor of a semisimple algebra occurs in a faithful module, contradicting the preceding paragraph. Thus \(\mathcal J=\mathcal B\).

Equation (13) therefore equates the two trace characters on all of \(\mathcal B\), including its identity. Evaluating at the primitive central idempotents gives the same multiplicity of every simple module, since the trace of such an idempotent is its simple dimension times that multiplicity. The two representations are isomorphic, proving (14). ∎

Let \(\pi_z\) and \(\iota_z\) be projection and inclusion for the direct sum in (14), and define

\[
\phi_z=\pi_zUf,
\qquad
\overline\phi_z=gU^{-1}\iota_z.
\tag{15}
\]

These maps need not be adjoints. Their sum satisfies

\[
\sum_z\overline\phi_z\phi_z=P.
\tag{16}
\]

Now (12) and (14) give (V.2) at every positive length and both identities (V.4). Equations (6) and (16) give exactly (V.3):

\[
C_qC_p=\sum_z C_q\overline\phi_z\phi_z C_p.
\tag{17}
\]

This is the required insertion between two composite tensors. The construction does not require equality of the insertion with the identity on the full virtual space.

## Derivation of the metric zipper

We now use the physical-index information in Lemma 1. The following argument applies to any injective channel \(B\) with maps \(u,v\) satisfying extraction and both broken identities for \(C\); take \(u=\phi_z\) and \(v=\overline\phi_z\) afterward.

Set

\[
G_l=u\mathcal E_C(L)u^\dagger,
\qquad
G_r=v^\dagger\mathcal E_C^*(R)v.
\tag{18}
\]

Both matrices are positive definite. For example, \(x^\dagger G_lx=0\) implies \(C_p^\dagger u^\dagger x=0\) for every \(p\), because \(L>0\). Extraction \(B_p=uC_pv\) then gives \(B_p^\dagger x=0\) for all \(p\). Since the \(B_p\) span the full matrix algebra, \(x=0\). The proof for \(G_r\) is the same with \(C_pv x\).

Using the left broken identity and (2),

\[
\begin{aligned}
\mathcal E_B(G_l)
&=\sum_{q,p} B_q uC_pL C_p^\dagger u^\dagger B_q^\dagger\\
&=u\mathcal E_C^2(L)u^\dagger=dG_l.
\end{aligned}
\tag{19}
\]

The right broken identity gives \(\mathcal E_B^*(G_r)=dG_r\). For an injective tensor the Perron eigenmatrices are unique positive rays, so

\[
G_l=\alpha\Lambda_B^l,
\qquad
G_r=\beta\Lambda_B^r,
\qquad
\alpha=\operatorname{tr}G_l>0,
\quad \beta=\operatorname{tr}G_r>0.
\tag{20}
\]

Here \(\Lambda_B^{l/r}\) are the required trace-one representatives. In particular, the channel transfer spectral radius is \(d\); it was not normalized to that value by hand.

Retain the external physical input indices \(j,k\) in (19). Broken zipper gives the first equality below, and summing the first equation of (1) over the inner diagonal physical indices gives the second:

\[
\mathcal E^B_{jk}(G_l)
=u\mathcal E^C_{jk}\bigl(\mathcal E_C(L)\bigr)u^\dagger
=d\,u\mathcal E^C_{jk}(L)u^\dagger.
\tag{21}
\]

Substitute (20):

\[
u\mathcal E^C_{jk}(L)u^\dagger
=\frac{\alpha}{d}\mathcal E^B_{jk}(\Lambda_B^l).
\tag{22}
\]

Equation (22), with every \(j,k\) free, is precisely the left (V.5). Replace the \(\mathcal E_{jk}\) kernels by \(\mathcal F_{ik}\) and use the second equation of (1) to obtain the left (V.6), with the same constant. Reflecting the same calculation proves the right (V.5) and (V.6), with \(\beta/d\).

For clarity, those reflected physical kernels are

\[
\widetilde{\mathcal E}^A_{ik}(M)=\sum_j(A^{ij})^\dagger M A^{kj},
\qquad
\widetilde{\mathcal F}^A_{jk}(M)=\sum_i(A^{ij})^\dagger M A^{ik}.
\]

The right broken identity gives, for either reflected kernel \(\mathcal H\),

\[
\mathcal H^B(G_r)
=v^\dagger\mathcal H^C\bigl(\mathcal E_C^*(R)\bigr)v
=d\,v^\dagger\mathcal H^C(R)v,
\]

which is the asserted right boundary equality with every physical index free.

Thus for each labelled channel, choose

\[
\boxed{
\begin{aligned}
a_z^l=b_z^l&=\frac{\operatorname{tr}[\phi_z\mathcal E_C(L)\phi_z^\dagger]}{d}>0,\\
a_z^r=b_z^r&=\frac{\operatorname{tr}[\overline\phi_z^\dagger\mathcal E_C^*(R)\overline\phi_z]}{d}>0.
\end{aligned}}
\tag{23}
\]

The matrices \(L,R\) in (23) are the products (3). Equations (22) and its three counterparts are therefore the four prescribed identities with exactly the input and channel Perron matrices specified by the problem.

## Conclusion and scope

Start with the admissible datum, block two sites, apply Lemma 2 to the composite, identify its core with the given labelled channel sum by Lemma 3, and use (15) and (23). Equations (12), (17), and (22) prove all of (V.2)–(V.6) with the same maps and constants. The construction works for every positive length in (V.2). All other identities have all uncontracted indices free.

The proof uses no ancillary physical space, projection on physical states, length-dependent normalization, ordinary zipper assumption, pentagon equation, or preassigned category action. Repeated channels are accounted for by the multiplicities in (14). The projection \(P\) is only a tool on the virtual space, inserted between adjacent composite tensors as in (V.3).

The key distinction from a periodic canonical-form argument is (2): the topological boundary identities supply positive stationary forms on a specific quotient of the virtual range. Those forms force complete reducibility, while (6) retains exactly the open-tensor reconstruction information needed for the broken zipper. The result remains **pending independent review**, as required by the research entry.
