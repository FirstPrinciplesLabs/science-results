# Theo derivation

**No.** If \(\mathfrak B\) is invariant under the dynamics, restricting a KMS state to \(\mathfrak B\) preserves the KMS condition.

Let \(\alpha_t(\mathfrak B)=\mathfrak B\) for all \(t\). Then \(\alpha_t|_{\mathfrak B}\) is a strongly continuous dynamics on \(\mathfrak B\). For analytic \(b,c\in\mathfrak B\), the KMS boundary condition for \(\omega\) applies unchanged:
\[
F_{b,c}(t)=\omega\!\left(b\,\alpha_t(c)\right),\qquad
F_{b,c}(t+i\beta)=\omega\!\left(\alpha_t(c)b\right).
\]
Since these elements lie in \(\mathfrak B\), the same condition holds for \(\omega|_{\mathfrak B}\) under the restricted dynamics. Unitality of \(\mathfrak B\) is not essential. Invariance is: without it, the given dynamics need not restrict to \(\mathfrak B\).

For a bipartite density operator \(\rho_{AB}\), define \(\rho_A=\operatorname{Tr}_B\rho_{AB}\). For any observable \(X_A\) on subsystem \(A\),
\[
\operatorname{Tr}_{AB}\!\left[\rho_{AB}(X_A\otimes I_B)\right]
=\operatorname{Tr}_A\!\left[\rho_A X_A\right].
\]
Thus taking the partial trace preserves every expectation value of a local observable on \(A\). It can discard correlations with \(B\), and \(\rho_A\) may be mixed even if \(\rho_{AB}\) is pure.

**Implication for the Hartle–Hawking claim:** if the observer’s algebra is invariant and the state is KMS for the relevant dynamics, restricted access alone does not make that restricted state decay. Limited access can hide global correlations, but it does not alter the local expectation values or remove the KMS property. An apparent decay would need some additional ingredient, such as nonstationary observables, conditioning or postselection, interactions, coarse-graining, a different state, or a specified detector response.
