# Theo derivation

Let the clock energy wavefunction be
$$
f_a(q)=\sqrt{2a}\,e^{-aq}\mathbf 1_{q\ge0},\qquad a>0,
$$
which is normalized in $L^2([0,\infty))$. With
$$
\widehat f_a(p)=\frac{1}{\sqrt{2\pi}}\int_0^\infty e^{-ipq}f_a(q)\,dq,
$$
its probability density in the clock-shift variable is
$$
K_a(p)=|\widehat f_a(p)|^2
=\frac{a}{\pi(p^2+a^2)},\qquad \int_{\mathbb R}K_a(p)\,dp=1.
$$
Its characteristic function is
$$
\int_{\mathbb R}e^{i\nu p}K_a(p)\,dp=e^{-a|\nu|}.
$$
Thus
$$
R^{\rm state}(s)=(K_a*R)(s)
=\int_{\mathbb R}K_a(p)R(s-p)\,dp
=2\Re\int_{\mathbb R}e^{i\nu s-a|\nu|}S_B(\nu)\,d\nu.
$$
So the exponential positive-energy clock produces **Cauchy-distributed random shifts** of the ideal-clock response. Under the usual convention that an operator correlator carries one clock factor at each endpoint,
$$
R^{\rm op}(s)=(K_a*K_a*R)(s),\qquad
\widetilde{K_a*K_a}(\nu)=e^{-2a|\nu|}.
$$

Write $S_0=S_B(0)$, $S_1=S_B'(0^+)$, and $S_2=S_B''(0^+)$. Assuming $S_B(\nu)$ is smooth and rapidly decreasing for $\nu>0$, real-valued there, and obeys
$S_B(-\nu)=e^{-\beta\nu}S_B(\nu)$, one-sided endpoint expansion gives
$$
R(s)=\frac{2\beta S_0-4S_1}{s^2}
+\frac{2\beta^2S_0-4\beta S_1+4S_2}{s^4}
+o(s^{-4}),
$$
$$
R^{\rm state}(s)=\frac{2\beta S_0-4S_1+4aS_0}{s^2}
+\frac{2(\beta^2+2a\beta+2a^2)S_0-4(\beta+2a)S_1+4S_2}{s^4}
+o(s^{-4}),
$$
and, for the two-endpoint operator convention above,
$$
R^{\rm op}(s)=\frac{2\beta S_0-4S_1+8aS_0}{s^2}
+\frac{2(\beta^2+4a\beta+8a^2)S_0-4(\beta+4a)S_1+4S_2}{s^4}
+o(s^{-4}).
$$
The odd inverse powers are purely imaginary before applying $2\Re$, hence do not appear.

The Cauchy clock adds the terms $4aS_0/s^2$ and $8aS_0/s^2$ because $e^{-a|\nu|}$ has a cusp at $\nu=0$. Equivalently, $K_a(p)\sim p^{-2}$ has no finite first absolute moment. A clock kernel with sufficiently many finite moments—for example one arising from a smooth rapidly decaying shift density, giving a characteristic function $w(\nu)$ differentiable at $0$ with $w'(0)=0$—does **not add** this cusp-induced leading tail.

However, such a smooth clock does not generically remove the intrinsic KMS endpoint tail of $R$: its coefficient remains $2\beta S_0-4S_1$. Complete cancellation of the $s^{-2}$ term requires either the spectrum-specific condition $S_1=\beta S_0/2$, or a deliberately tuned cusp $w(\nu)=1-\lambda|\nu|+\cdots$ with
$$
\lambda=\frac{S_1}{S_0}-\frac{\beta}{2}\ge0.
$$
Thus a Gaussian-like smooth clock removes the **extra exponential-clock tail**, whereas the stated exponential clock generally enhances it.

The Fourier normalization was checked: $(2\pi)^{-1}\int e^{ip\nu-a|\nu|}\,d\nu=a/[\pi(a^2+p^2)]$, so the convolution and the factors of $2$ in the real response are consistent.

---

## Correct Smooth KMS Asymptotics and Operation Dressing

*Editorial note. The original task-routing header is omitted.*

## Corrected derivation

Let the real correlator use the symmetrized spectrum
$$
R(s)=\int_{-\infty}^{\infty}\bigl[S(\nu)+S(-\nu)\bigr]e^{is\nu}\,d\nu .
$$
Since $S$ is Schwartz on the full real line, $R$ is Schwartz before either protocol is applied. In particular, KMS alone produces **no** endpoint power tail.

From
$$
S(-\nu)=e^{-\beta\nu}S(\nu)
$$
one obtains
$$
S'(0)=\frac{\beta S_0}{2},\qquad S_0=S(0)>0.
$$

For the exponential wavefunction
$$
f(q)=\sqrt{2a}\,e^{-aq}\mathbf 1_{q\ge0},
$$
the canonically normalized half-line Fourier density is
$$
K_a(p)=\frac1{2\pi}\left|\int_0^\infty f(q)e^{-ipq}\,dq\right|^2
=\frac{a}{\pi(p^2+a^2)}.
$$

### State protocol

The state multiplier is
$$
m_{\rm st}(\nu)=e^{-a|\nu|}.
$$
Thus the symmetrized modified spectrum has first-derivative jump
$$
[g'_{\rm st}]_{0^-}^{0^+}=-4aS_0.
$$
A derivative jump $J_1$ contributes $-J_1/s^2$ to the Fourier asymptotics, hence
$$
R_{\rm st}(s)\sim \frac{4aS_0}{s^2}.
$$
The next even term follows from the third-derivative jump:
$$
[g_{\rm st}^{(3)}]_{0^-}^{0^+}
=-4a^3S_0-12aS''(0),
$$
so
$$
R_{\rm st}(s)
=
\frac{4aS_0}{s^2}
+\frac{-4a^3S_0-12aS''(0)}{s^4}
+O(s^{-6}).
$$

More generally, for a state wavefunction $f$ on the half-line,
$$
K_f(p)=\frac1{2\pi}\left|\int_0^\infty f(q)e^{-ipq}\,dq\right|^2.
$$
For sufficiently regular decaying $f$,
$$
K_f(p)\sim\frac{|f(0)|^2}{2\pi p^2},
\qquad
R_{\rm st}(s)\sim\frac{2|f(0)|^2S_0}{s^2}.
$$
Therefore $f(0)=0$ removes the $s^{-2}$ term; additional vanishing boundary jets improve the decay. A smooth function flat at zero, extended by zero to the negative half-line, can yield Schwartz $K_f$.

### Operation protocol

The operation multiplier specified here is instead
$$
m_{\rm op}(\nu)=e^{-2a\max(\nu,0)},
$$
not $e^{-2a|\nu|}$ and not a convolution by $K_a*K_a$. Its symmetrized spectrum is, for $\nu>0$,
$$
g_{\rm op}(\nu)=e^{-2a\nu}S(\nu)+S(-\nu).
$$
Again,
$$
[g'_{\rm op}]_{0^-}^{0^+}=-4aS_0,
$$
so the leading operation tail is the same:
$$
R_{\rm op}(s)\sim\frac{4aS_0}{s^2}.
$$
Its next coefficient is different:
$$
[g_{\rm op}^{(3)}]_{0^-}^{0^+}
=-12aS''(0)+12a^2\beta S_0-16a^3S_0,
$$
and hence
$$
R_{\rm op}(s)
=
\frac{4aS_0}{s^2}
+\frac{-12aS''(0)+12a^2\beta S_0-16a^3S_0}{s^4}
+O(s^{-6}).
$$

There is **no unique general operation-wavefunction conclusion** from an arbitrary $f$: only the exponential operation functional was specified. One must define how a general $f$ modifies the operation spectrum before claiming an associated kernel or tail law.

For $\beta=1$, $a=0.7$, and $S(\nu)=e^{-\nu^2+\nu/2}$, the unmodified correlator is exactly
$$
R(s)=2\sqrt{\pi}\,e^{1/16-s^2/4}\cos(s/4).
$$
The useful half-line integral is
$$
I(c,s)=\frac{\sqrt{\pi}}{2}
e^{(c+is)^2/4}
\operatorname{erfc}\!\left[-\frac{c+is}{2}\right]
=\frac{\sqrt{\pi}}{2}\operatorname{erfcx}\!\left[-\frac{c+is}{2}\right],
$$
where the $\operatorname{erfcx}$ form is numerically stable. In this example,
$$
R_{\rm st}(s)=2\Re\!\left[I\!\left(\frac12-a,s\right)+I\!\left(-\frac12-a,s\right)\right],
$$
while
$$
R_{\rm op}(s)=2\Re\!\left[I\!\left(\frac12-2a,s\right)+I\!\left(-\frac12,s\right)\right].
$$

The derivative-jump coefficients were symbolically verified.
