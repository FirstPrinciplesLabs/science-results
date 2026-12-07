import csv
import io
import math
from contextlib import redirect_stdout
from fractions import Fraction
import theo


def frequency_squared(q, ell):
    """Dimensionless omega_squared/H_squared; H > 0."""
    return ell * (q * (ell - 1) / (2 * ell + 1) - 1)


def find_positive_bracket(ell):
    """Search only q > 0, without using an analytic threshold."""
    left = 0.125
    right = 2.0 * left
    expansions = 0
    while True:
        fl = frequency_squared(left, ell)
        fr = frequency_squared(right, ell)
        if fl <= 0.0 <= fr:
            return left, right, expansions
        left, right = right, 2.0 * right
        expansions += 1
        if not math.isfinite(right):
            raise RuntimeError('Bracket search overflowed.')


def bisect_root(ell, left, right, tolerance=1e-13, max_iterations=200):
    """Numerical bracketing root-finder; returns root and iteration count."""
    fl = frequency_squared(left, ell)
    fr = frequency_squared(right, ell)
    if not (0.0 < left < right and fl <= 0.0 <= fr):
        raise ValueError('Expected a positive-domain sign-changing bracket.')
    if fl == 0.0:
        return left, 0
    if fr == 0.0:
        return right, 0
    for iteration in range(1, max_iterations + 1):
        midpoint = left + (right - left) / 2.0
        fm = frequency_squared(midpoint, ell)
        if fm == 0.0 or (right - left) / 2.0 <= tolerance:
            return midpoint, iteration
        if fm < 0.0:
            left = midpoint
        else:
            right = midpoint
    raise RuntimeError('Bisection failed to converge.')


# Complete the numerical searches before introducing comparison thresholds.
results = []
for ell in (2, 3, 4):
    left, right, expansions = find_positive_bracket(ell)
    root, iterations = bisect_root(ell, left, right)
    delta = 1e-6 * max(1.0, abs(root))
    q_minus, q_plus = root - delta, root + delta
    results.append({
        'ell': ell,
        'bracket_left': left,
        'bracket_right': right,
        'f_bracket_left': frequency_squared(left, ell),
        'f_bracket_right': frequency_squared(right, ell),
        'bracket_expansions': expansions,
        'bisection_iterations': iterations,
        'root_q': root,
        'residual': frequency_squared(root, ell),
        'q_minus': q_minus,
        'f_minus': frequency_squared(q_minus, ell),
        'q_plus': q_plus,
        'f_plus': frequency_squared(q_plus, ell),
    })

analytic_thresholds = {2: Fraction(5), 3: Fraction(7, 2), 4: Fraction(3)}
for row in results:
    ell = row['ell']
    analytic = analytic_thresholds[ell]
    slope = Fraction(ell * (ell - 1), 2 * ell + 1)
    row['analytic_threshold'] = str(analytic)
    row['root_minus_analytic'] = row['root_q'] - float(analytic)
    row['slope'] = str(slope)
    assert slope > 0
    assert row['q_minus'] > 0
    assert row['f_minus'] < 0 < row['f_plus']
    assert abs(row['residual']) < 1e-11
    assert abs(row['root_minus_analytic']) < 1e-11

# Capture the actual numerical execution output, rather than supply a
# hard-coded transcript. The identical text is printed and saved by Theo.
captured = io.StringIO()
with redirect_stdout(captured):
    print('Kelvin frequency threshold check: q = rho/rho_Lambda, H > 0')
    print('f_ell(q) = omega_squared/H_squared = ell*(q*(ell-1)/(2*ell+1)-1)')
    print('Method: positive-q doubling search followed by bisection.')
    print('Analytic thresholds are used only after the numerical searches.\n')
    for row in results:
        print(f"ell = {row['ell']}")
        print(f"  Discovered bracket: [{row['bracket_left']:.16g}, {row['bracket_right']:.16g}]")
        print(f"  Bracket values: {row['f_bracket_left']:+.12e}, {row['f_bracket_right']:+.12e}")
        print(f"  Doubling expansions: {row['bracket_expansions']}; bisection iterations: {row['bisection_iterations']}")
        print(f"  Numerical root q: {row['root_q']:.16g}")
        print(f"  Residual f_ell(q): {row['residual']:+.12e}")
        print(f"  Analytic threshold: {row['analytic_threshold']}")
        print(f"  Numerical minus analytic: {row['root_minus_analytic']:+.12e}")
        print(f"  Left probe:  q = {row['q_minus']:.12g}, f = {row['f_minus']:+.12e} (negative)")
        print(f"  Right probe: q = {row['q_plus']:.12g}, f = {row['f_plus']:+.12e} (positive)")
        print(f"  Exact slope: {row['slope']} > 0\n")
    print('Completeness on the entire positive half-line:')
    print('Each f_ell is affine and continuous, with slope ell*(ell-1)/(2*ell+1) > 0.')
    print('Its continuous extension has f_ell(0) = -ell < 0, and f_ell(q) tends to +infinity as q tends to +infinity.')
    print('Thus each ell has exactly one positive root. The doubling search must eventually bracket it;')
    print('strict monotonicity rules out any additional positive roots outside the searched intervals.')
    print('A finite sampled domain alone would not establish completeness.')
    print('For all positive q below each root, omega_squared < 0; above it, omega_squared > 0, since H_squared > 0.')
    print('At each root the mode is marginal. All three thresholds lie above the hydrostatic lower bound q = 2.')
    print('This numerical check validates the algebraic thresholds, not the underlying fluid model.')

output_text = captured.getvalue()
theo.save_artifact('kelvin_threshold_captured_output.txt', output_text)
print(output_text, end='')

csv_buffer = io.StringIO(newline='')
writer = csv.DictWriter(csv_buffer, fieldnames=list(results[0]))
writer.writeheader()
writer.writerows(results)
theo.save_artifact('kelvin_threshold_numerical_results.csv', csv_buffer.getvalue())

# Equation assets contain only raw display-math LaTeX.
def fraction_latex(value):
    if value.denominator == 1:
        return str(value.numerator)
    return r'\frac{' + str(value.numerator) + '}{' + str(value.denominator) + '}'

latex_lines = [
    r'f_\ell(q)=\frac{\omega_\ell^2}{H^2}=\ell\left(\frac{q(\ell-1)}{2\ell+1}-1\right),\qquad H>0',
    r'f_\ell^{\prime}(q)=\frac{\ell(\ell-1)}{2\ell+1}>0\quad(\ell\geq2),\qquad f_\ell(0)=-\ell,\qquad\lim_{q\to\infty}f_\ell(q)=+\infty',
]
for row in results:
    ell = row['ell']
    root = format(row['root_q'], '.16g')
    threshold = fraction_latex(analytic_thresholds[ell])
    latex_lines.append(
        rf'\ell={ell}:\quad q_{{\mathrm{{num}}}}={root},\quad q_{{\mathrm{{crit}}}}={threshold},\quad f_{{{ell}}}(q_{{\mathrm{{num}}}})={row["residual"]:.1f},\quad q_{{\mathrm{{num}}}}-q_{{\mathrm{{crit}}}}={row["root_minus_analytic"]:.1f}'
    )
latex_text = '\\begin{gathered}\n' + ' \\\\\n'.join(latex_lines) + '\n\\end{gathered}'
theo.save_artifact('kelvin_threshold_verified_equations.tex', latex_text)