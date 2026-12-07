# Theo derivation

Let $x=a^2>0$. At a turning point, $\dot a=0$, so
$$
0=a^2-1+\frac{k}{a^2}
\quad\Longleftrightarrow\quad
x^2-x+k=0.
$$
Hence
$$
x_\pm=\frac{1\pm\sqrt{1-4k}}{2},
\qquad
a_\pm=\sqrt{x_\pm}.
$$

- **$0<k<\frac14$:** both $a_-$ and $a_+$ are positive. Since
  $$
  \dot a^2=\frac{(a^2-a_-^2)(a^2-a_+^2)}{a^2},
  $$
  the allowed regions are $0<a\le a_-$ and $a\ge a_+$. A contracting solution in the large-$a$ region reaches $a_+$ and **bounces**. A contracting solution in the small-$a$ region reaches $a=0$ and **collapses**.

- **$k=0$:** the only positive turning point is $a=1$; the other formal root is $a=0$. Contracting solutions with $a\ge1$ bounce at $a=1$.

- **$k=\frac14$ (critical case):** the roots coalesce at
  $$
  a_c=\frac{1}{\sqrt2},\qquad
  \dot a^2=\frac{(a^2-\frac12)^2}{a^2}.
  $$
  This is a double, degenerate turning point. A contracting solution beginning above $a_c$ approaches $a_c$ only asymptotically, rather than reaching it and bouncing; $a=a_c$ is the static threshold solution. Contracting solutions below $a_c$ collapse.

- **$k>\frac14$:** there are no turning points, $\dot a^2>0$ for every $a>0$, and every contracting solution collapses.

Thus the critical value is $\boxed{k_c=\frac14}$. Symbolic factorization and the double-root conditions were verified.

---

## Executed second-order FRW numerical verification

*Editorial note. The original task-routing header is omitted.*

Verification: Sage-backed numerical integration completed successfully.

For $k=0.16<k_c=1/4$:
$$
t_{\rm bounce}=1.5740205688,\qquad
a_{\rm bounce}=0.8944271910,\qquad v_{\rm bounce}\simeq0.
$$
This agrees with the outer analytic turning point
$$
a_+=\sqrt{\frac{1+\sqrt{1-4k}}2}=\sqrt{0.8}=0.8944271910.
$$
The trajectory was continued to $t=2$, where $a=0.9568813585$ and $v=+0.3006102902$, explicitly confirming post-bounce expansion. The maximum constraint residual was
$$
\max |v^2-a^2+1-k/a^2|=2.50\times10^{-15}.
$$

For $k=0.36>k_c$, there are no real turning points. Stopping at $a=0.01$ before the singularity gives
$$
t_{\rm cut}=2.1252829700,\qquad
a_{\rm cut}=0.0100000000,\qquad
v_{\rm cut}=-59.99166692.
$$
The raw constraint residual at cutoff was $8.95\times10^{-9}$; because cancellation occurs between terms of order $k/a^2\simeq3600$, the scaled residual was only $2.49\times10^{-12}$.
