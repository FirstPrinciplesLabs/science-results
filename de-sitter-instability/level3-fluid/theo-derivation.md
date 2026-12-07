# Theo derivation

Let the unperturbed self-potential satisfy
$$
\nabla^2\Phi_0=4\pi G\rho,
\qquad
\Phi_\Lambda=-\frac12H^2r^2,
\qquad
H^2=\frac{8\pi G\rho_\Lambda}{3}.
$$
The effective background potential is $\Psi_0=\Phi_0+\Phi_\Lambda$, so at the free surface
$$
\Psi_0'(R)=\frac{GM}{R^2}-H^2R
=\frac{4\pi G R}{3}(\rho-2\rho_\Lambda).
$$
Hydrostatic equilibrium gives
$$
p_0(r)=\frac{2\pi G}{3}\rho(\rho-2\rho_\Lambda)(R^2-r^2).
$$
Thus a free homogeneous equilibrium with nonnegative pressure requires $\rho\geq2\rho_\Lambda$.

For an incompressible irrotational $\ell$-mode, write the displacement potential as $\xi=\nabla\chi$, with $\chi\propto r^\ell Y_{\ell m}$.  The surface displacement is $\eta=\xi_r(R)$.  Since the density perturbation is supported on the displaced surface, matching the interior and exterior perturbations of the *self*-potential gives
$$
\delta\Phi(R)=-\frac{4\pi G\rho R}{2\ell+1}\eta.
$$
The linearized Euler equation together with the Lagrangian free-surface condition $\Delta p=0$ gives
$$
\omega_\ell^2\chi(R)=\Psi_0'(R)\eta+\delta\Phi(R),
\qquad
\eta=\frac{\ell}{R}\chi(R).
$$
Therefore
$$
\boxed{
\omega_\ell^2=
\frac{8\pi G\rho}{3}\frac{\ell(\ell-1)}{2\ell+1}
-\ell H^2
=
\frac{2GM}{R^3}\frac{\ell(\ell-1)}{2\ell+1}
-\ell H^2 .
}
$$

The $\ell=1$ result is
$$
\omega_1^2=-H^2.
$$
This is not an intrinsic shape deformation: it is a displacement of the sphere's center. Relative to the static observer at the origin, de Sitter repulsion makes that center-of-mass displacement anti-restoring. After projecting out center displacement, the physical shape spectrum starts at $\ell=2$.

For $\ell\ge2$, the sign change occurs at
$$
\boxed{
\left(\frac{\rho}{\rho_\Lambda}\right)_{\ell,\mathrm{crit}}
=\frac{2\ell+1}{\ell-1}
=2+\frac{3}{\ell-1}.
}
$$
Hence
$$
\ell=2:\ 5,\qquad
\ell=3:\ \frac72,\qquad
\ell=4:\ 3,
\qquad
\lim_{\ell\to\infty}\left(\frac{\rho}{\rho_\Lambda}\right)_{\ell,\mathrm{crit}}=2.
$$
A shape mode is unstable when $\rho/\rho_\Lambda<(2\ell+1)/(\ell-1)$.

Put $q=\rho/\rho_\Lambda$. For the physically hydrostatic range $q>2$, define
$$
L_{\max}=\left\lceil1+\frac{3}{q-2}\right\rceil-1.
$$
Then the number of unstable **shape** directions, including the $2\ell+1$ degeneracy but excluding $\ell=1$, is
$$
\boxed{
N_{\rm unstable}(q)=
\begin{cases}
0, & q\ge5,\\[2mm]
\displaystyle\sum_{\ell=2}^{L_{\max}}(2\ell+1)
=(L_{\max}-1)(L_{\max}+3), & 2<q<5.
\end{cases}
}
$$
At an exact threshold the corresponding mode is marginal and is not included in this negative-mode count. At $q\le2$, all $\ell\ge2$ shape modes are unstable, giving infinitely many unstable directions; moreover $q<2$ does not admit the stated nonnegative-pressure free equilibrium.

As $\rho_\Lambda\to0$, $H^2\to0$ and the result reduces to the standard Newtonian Kelvin spectrum,
$$
\omega_{\ell,\mathrm{Kelvin}}^2
=\frac{8\pi G\rho}{3}\frac{\ell(\ell-1)}{2\ell+1}
=\frac{2GM}{R^3}\frac{\ell(\ell-1)}{2\ell+1}.
$$
Symbolic algebra verified both the threshold substitution and this Newtonian reduction.
