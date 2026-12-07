import io
import csv
import sys
import platform
import contextlib
import importlib.metadata
from datetime import datetime, timezone

import numpy as np
import scipy
from scipy.special import wofz
from scipy.integrate import quad
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import theo

# No earlier artifacts are used. All inputs are specified here.
beta = 1.0
a = 0.7
S0 = 1.0
expected_c2 = 4.0 * a * S0
sqrt_pi = np.sqrt(np.pi)
windows = [(20.0, 60.0), (40.0, 120.0), (80.0, 240.0), (160.0, 480.0)]
cs = {
    'state': (beta / 2 - a, -beta / 2 - a),
    'operation': (beta / 2 - 2 * a, -beta / 2),
}


def save_csv(name, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    theo.save_artifact(name, stream.getvalue())


def half_line(c, s):
    # I(c,s) = sqrt(pi)/2 * erfcx(-(c+i*s)/2).
    # wofz(z) = erfcx(-i*z), avoiding overflow-prone exp(z*z)*erfc(z).
    s = np.asarray(s, dtype=float)
    return 0.5 * sqrt_pi * wofz((s - 1j * c) / 2)


def dressed(kind, s):
    cp, cm = cs[kind]
    return 2.0 * np.real(half_line(cp, s) + half_line(cm, -np.asarray(s)))


def undressed(s):
    s = np.asarray(s, dtype=float)
    envelope = 2 * sqrt_pi * np.exp(beta**2 / 16 - s**2 / 4)
    return envelope * np.cos(beta * s / 4)


def mp_half_line(c, s):
    z = -(c + mp.j * s) / 2
    return mp.sqrt(mp.pi) / 2 * mp.exp(z * z) * mp.erfc(z)


def mp_response(kind, s):
    # Construct all parameters from decimal strings, not binary floats.
    b, aa = mp.mpf('1'), mp.mpf('0.7')
    if kind == 'state':
        cp, cm = b / 2 - aa, -b / 2 - aa
    elif kind == 'operation':
        cp, cm = b / 2 - 2 * aa, -b / 2
    else:
        cp, cm = b / 2, -b / 2
    return 2 * mp.re(mp_half_line(cp, s) + mp_half_line(cm, -s))


def quadrature_response(kind, s):
    # Independent QUADPACK oscillatory integration: no Gaussian special formula.
    # Taking the real part makes both half-line oscillations cos(s*x).
    cp, cm = (beta / 2, -beta / 2) if kind == 'undressed' else cs[kind]
    def amplitude(x):
        return 2 * (np.exp(-x*x + cp*x) + np.exp(-x*x + cm*x))
    value, error = quad(amplitude, 0.0, np.inf, weight='cos', wvar=float(s),
                        epsabs=2e-13, epsrel=2e-13, limit=400, limlst=400,
                        maxp1=150)
    return value, error


def float_fit(kind, lo, hi, n=101):
    s = np.linspace(lo, hi, n)
    y = s*s*dressed(kind, s)
    # Algebraically the requested c2/s²+c4/s⁴+c6/s⁶ fit.
    # Fit s²R with a scaled design matrix to avoid ill-conditioning.
    u = (lo / s)**2
    X = np.column_stack([np.ones_like(u), u, u*u])
    coeff, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    return {
        'response': kind, 's_min': lo, 's_max': hi, 'n': n,
        'c2': coeff[0], 'c4': coeff[1] * lo**2,
        'c6': coeff[2] * lo**4,
        'relative_c2_error': abs(coeff[0] - expected_c2) / expected_c2,
        'max_scaled_residual': np.max(np.abs(y - X @ coeff)),
        'design_condition_number': np.linalg.cond(X),
    }


def precision_fit(kind, lo, hi, digits, n=21):
    with mp.workdps(digits):
        lower, upper = mp.mpf(str(lo)), mp.mpf(str(hi))
        ss = [lower + (upper-lower)*j/(n-1) for j in range(n)]
        X = mp.matrix([[1, (lower/s)**2, (lower/s)**4] for s in ss])
        y = mp.matrix([s*s*mp_response(kind, s) for s in ss])
        coef, residual = mp.qr_solve(X, y)
        target = mp.mpf('2.8')
        return {
            'response': kind, 's_min': lo, 's_max': hi, 'n': n,
            'decimal_precision': digits,
            'c2': mp.nstr(coef[0], 35),
            'c4': mp.nstr(coef[1] * lower**2, 35),
            'c6': mp.nstr(coef[2] * lower**4, 35),
            'relative_c2_error': mp.nstr(abs(coef[0]-target)/target, 15),
            'scaled_residual_L2': mp.nstr(residual, 15),
        }


stdout = io.StringIO()
with contextlib.redirect_stdout(stdout):
    print('EXECUTED NUMERICAL VERIFICATION')
    print('UTC execution time:', datetime.now(timezone.utc).isoformat())
    print('Python:', sys.version.replace('\n', ' '))
    print('Platform:', platform.platform())
    print('NumPy:', np.__version__, '| SciPy:', scipy.__version__,
          '| mpmath:', mp.__version__, '| matplotlib:', matplotlib.__version__)
    print('beta=1; a=0.7; S(nu)=exp(-nu^2+nu/2); S(0)=1')
    print('State multiplier: exp(-0.7*abs(nu))')
    print('Operation multiplier: exp(-1.4*max(nu,0)); NOT exp(-1.4*abs(nu))')
    print('Expected leading coefficient for BOTH dressed responses: 2.8')
    print('Analytic undressed response has a Gaussian envelope, not an intrinsic KMS tail.')

    # Verify detailed balance on a finite numerical grid as a consistency check;
    # its exact validity also follows immediately by substituting -nu.
    nu = np.linspace(-10, 10, 1001)
    S = lambda x: np.exp(-x*x + beta*x/2)
    balance_error = np.max(np.abs(S(-nu) / (np.exp(-beta*nu)*S(nu)) - 1))
    print('\nDetailed-balance maximum relative grid error:', format(balance_error, '.6e'))

    print('\nASYMPTOTIC COEFFICIENTS FROM ENDPOINT DERIVATIVES')
    for kind, (cp, cm) in cs.items():
        c2 = -2*(cp+cm)
        c4 = 2*((cp**3-6*cp)+(cm**3-6*cm))
        c6 = -2*((cp**5-20*cp**3+60*cp)+(cm**5-20*cm**3+60*cm))
        print(f'{kind:10s}: c2={c2:.12g}, c4={c4:.12g}, c6={c6:.12g}')

    # Check all three responses against independent oscillatory quadrature.
    cross_rows = []
    print('\nINDEPENDENT OSCILLATORY QUADRATURE CHECKS')
    print('response       s       formula             quadrature          abs difference       quad error estimate')
    for kind in ('undressed', 'state', 'operation'):
        selected = (0.0, 2.0, 6.0, 10.0) if kind == 'undressed' else (2.0, 10.0, 40.0, 120.0, 480.0)
        for s in selected:
            value = float(undressed(s) if kind == 'undressed' else dressed(kind, s))
            q, qe = quadrature_response(kind, s)
            row = {
                'response': kind, 's': s, 'formula': value,
                'independent_quadrature': q, 'quadrature_error_estimate': qe,
                'absolute_difference': abs(value-q),
                'difference_over_c2_scale': abs(value-q)*s*s/expected_c2 if kind != 'undressed' else '',
            }
            cross_rows.append(row)
            print(f'{kind:10s} {s:6.1f} {value: .12e} {q: .12e} {abs(value-q):.4e} {qe:.4e}')
    save_csv('independent_quadrature_checks.csv', cross_rows)
    print('Undressed checks use absolute differences: relative errors become misleading near zeros or below the quadrature floor.')

    print('\nHIGH-PRECISION SPECIAL-FUNCTION CHECKS (80 decimal digits)')
    hp_rows = []
    for kind in ('state', 'operation'):
        for s in (10, 40, 120, 480):
            with mp.workdps(80):
                reference = mp_response(kind, mp.mpf(s))
                value = float(dressed(kind, s))
                relative = abs(mp.mpf(value)-reference)/abs(reference)
                row = {
                    'response': kind, 's': s, 'decimal_precision': 80,
                    'mpmath_response': mp.nstr(reference, 40),
                    'scipy_response': value,
                    'relative_difference': mp.nstr(relative, 15),
                }
                hp_rows.append(row)
                print(f'{kind:10s} s={s:3d}: R={mp.nstr(reference, 24)}, relative difference={mp.nstr(relative, 6)}')
    save_csv('high_precision_point_checks.csv', hp_rows)

    print('\nFLOAT64 FITS: R = c2/s^2 + c4/s^4 + c6/s^6')
    print('Least squares minimizes residuals in s^2 R, with 101 uniformly spaced s values.')
    fit_rows = []
    for kind in ('state', 'operation'):
        for lo, hi in windows:
            row = float_fit(kind, lo, hi)
            fit_rows.append(row)
            print(f'{kind:10s} [{lo:5.0f},{hi:5.0f}] c2={row["c2"]:.14g}  rel.err={row["relative_c2_error"]:.5e}  c4={row["c4"]:.9g}  c6={row["c6"]:.9g}  max scaled residual={row["max_scaled_residual"]:.3e}')
    save_csv('dressed_asymptotic_fits_float64.csv', fit_rows)

    print('\nFIT-WINDOW AND PRECISION STABILITY')
    print('High-precision fits use 21 uniformly spaced s values per window, identical across precisions.')
    precision_rows = []
    stability_rows = []
    for kind in ('state', 'operation'):
        for lo, hi in windows[1:]:
            fits = [precision_fit(kind, lo, hi, digits) for digits in (50, 80)]
            precision_rows.extend(fits)
            for row in fits:
                print(f'{kind:10s} [{lo:.0f},{hi:.0f}], {row["decimal_precision"]} dps: c2={row["c2"]}; rel.err={row["relative_c2_error"]}')
            with mp.workdps(90):
                shift = abs(mp.mpf(fits[0]['c2'])-mp.mpf(fits[1]['c2']))
                shift_string = mp.nstr(shift, 12)
            double_same_grid = float_fit(kind, lo, hi, n=21)['c2']
            difference = abs(double_same_grid - float(fits[1]['c2']))
            stability_rows.append({
                'response': kind, 's_min': lo, 's_max': hi,
                'abs_c2_shift_50_to_80_dps_at_35_reported_digits': shift_string,
                'abs_c2_difference_float64_vs_80_dps_same_grid': difference,
            })
            print('  |c2(50 dps)-c2(80 dps)| at 35 reported digits =', shift_string)
            print('  |c2(float64)-c2(80 dps)|, identical grid =', format(difference, '.6e'))
    save_csv('dressed_asymptotic_fits_precision.csv', precision_rows)
    save_csv('fit_precision_stability.csv', stability_rows)

    print('\nSCALED RESPONSES: s^2 R(s), target 2.8')
    scaled_rows = []
    for s in (10, 20, 40, 80, 160, 320, 480):
        rs, ro = s*s*float(dressed('state', s)), s*s*float(dressed('operation', s))
        scaled_rows.append({'s': s, 'state_s2R': rs, 'operation_s2R': ro, 'target': expected_c2})
        print(f's={s:3d}: state={rs:.12g}, operation={ro:.12g}')
    save_csv('scaled_response_checkpoints.csv', scaled_rows)

    # Continuous numerical output underlying the plots.
    s_short = np.linspace(0, 15, 601)
    s_ratio = np.linspace(0, 30, 801)
    s_tail = np.geomspace(8, 480, 600)
    save_csv('undressed_response_grid.csv', [
        {'s': s, 'R': float(undressed(s)),
         'gaussian_envelope': float(2*sqrt_pi*np.exp(beta**2/16-s*s/4)),
         'R_over_envelope': float(np.cos(beta*s/4))}
        for s in s_ratio
    ])
    save_csv('dressed_response_grid.csv', [
        {'s': s, 'R_state': float(dressed('state', s)),
         'R_operation': float(dressed('operation', s)),
         'state_s2R': float(s*s*dressed('state', s)),
         'operation_s2R': float(s*s*dressed('operation', s))}
        for s in s_tail
    ])

    fig, axes = plt.subplots(1, 3, figsize=(15, 4.4))
    env = 2*sqrt_pi*np.exp(beta**2/16-s_short*s_short/4)
    axes[0].plot(s_short, undressed(s_short), label='Undressed R (analytic)')
    axes[0].plot(s_short, env, '--', color='gray', label='± Gaussian envelope')
    axes[0].plot(s_short, -env, '--', color='gray')
    axes[0].axhline(0, color='black', linewidth=0.5)
    axes[0].set(xlabel='s', ylabel='R(s)', title='Undressed response')
    axes[0].legend(fontsize=8)
    axes[1].plot(s_ratio, np.cos(beta*s_ratio/4))
    axes[1].axhline(0, color='black', linewidth=0.5)
    axes[1].set(xlabel='s', ylabel='R / Gaussian envelope',
                title='Analytic ratio = cos(βs/4)', ylim=(-1.1, 1.1))
    for kind in ('state', 'operation'):
        axes[2].plot(s_tail, s_tail*s_tail*dressed(kind, s_tail), label=kind)
    axes[2].axhline(expected_c2, linestyle='--', color='black', label='4aS(0) = 2.8')
    axes[2].set(xscale='log', xlabel='s', ylabel='s² R(s)', title='Dressed asymptotic coefficients')
    axes[2].legend(fontsize=8)
    for ax in axes:
        ax.grid(alpha=0.25)
    fig.tight_layout()
    svg = io.StringIO()
    fig.savefig(svg, format='svg', bbox_inches='tight')
    theo.save_artifact('three_response_verification.svg', svg.getvalue())
    plt.close(fig)

    # Raw display-math LaTeX only, without headings or delimiters.
    equations = r'''\begin{gathered}
\beta=1,\quad a=0.7,\quad S(\nu)=e^{-\nu^2+\beta\nu/2},\quad S(0)=1,\quad S(-\nu)=e^{-\beta\nu}S(\nu),\\
M_{\mathrm{state}}(\nu)=e^{-a|\nu|},\qquad M_{\mathrm{op}}(\nu)=e^{-2a\max(\nu,0)},\qquad K_a(p)=\frac{a}{\pi(a^2+p^2)},\\
I(c,s)=\int_0^\infty e^{-x^2+cx+isx}\,dx=\frac{\sqrt{\pi}}{2}\operatorname{erfcx}\!\left(-\frac{c+is}{2}\right),\\
R(s)=2\sqrt{\pi}\,e^{\beta^2/16-s^2/4}\cos(\beta s/4),\\
R_{\mathrm{state}}(s)=2\operatorname{Re}\left[I(\beta/2-a,s)+I(-\beta/2-a,-s)\right],\\
R_{\mathrm{op}}(s)=2\operatorname{Re}\left[I(\beta/2-2a,s)+I(-\beta/2,-s)\right],\\
\operatorname{Re}I(c,s)=-\frac{c}{s^2}+\frac{c^3-6c}{s^4}-\frac{c^5-20c^3+60c}{s^6}+O(s^{-8}),\\
R_{\mathrm{state}}(s)\sim\frac{2.8}{s^2},\qquad R_{\mathrm{op}}(s)\sim\frac{2.8}{s^2},\\
|R(s)|\leq 2\sqrt{\pi}e^{\beta^2/16-s^2/4},\qquad \lim_{|s|\to\infty}|s|^N R(s)=0\quad(N\geq0),\\
s_{\mathrm{zero}}=\frac{(2+4k)\pi}{\beta},\quad k\in\mathbb{Z}.
\end{gathered}'''
    theo.save_artifact('three_response_formulas.tex', equations)

    report = [
        '# Three-response numerical verification',
        '',
        'This report is generated only when the code actually runs. The accompanying execution transcript contains the runtime timestamp, library versions, numerical values, and checks.',
        '',
        '## Definitions and analytic interpretation',
        'The state multiplier is exp(-a|nu|). The operation multiplier is exactly exp(-2a max(nu,0)); the negative-frequency half-line is not attenuated. No earlier mathematical artifact is read or reused.',
        'The chosen positive Schwartz spectrum obeys detailed balance exactly. The undressed analytic Gaussian envelope proves superalgebraic decay; detailed balance alone does not imply an intrinsic algebraic tail. Finite plots cannot establish this decay theorem.',
        'The undressed response has zeros at s=(2+4k)π/β. Its envelope-normalized ratio is a cosine, not a constant. Relative errors near zeros and log-absolute power-law fits are therefore inappropriate diagnostics.',
        'Endpoint integration by parts gives the dressed leading coefficient 4aS(0)=2.8 for both responses. Their higher-order coefficients differ. The power-law statement is asymptotic, not an exact all-s identity.',
        '',
        '## Computed float64 fits',
        'Fits minimize squared residuals in s²R on uniformly spaced s grids; the basis is rescaled for conditioning. Relative errors below compare the fitted c2 with 2.8.',
        '',
        '| Response | Window | c2 | Relative error |',
        '|---|---|---:|---:|',
    ]
    for row in fit_rows:
        report.append(f'| {row["response"]} | [{row["s_min"]:.0f}, {row["s_max"]:.0f}] | {row["c2"]:.14g} | {row["relative_c2_error"]:.6e} |')
    report.extend([
        '', '## Precision and independent checks',
        'Separate 50- and 80-decimal-digit fits use identical 21-point grids. Their full coefficients and same-grid float64 comparisons are saved. Reported precision shifts use 35-digit printed coefficients, so a zero shift means agreement at that reporting precision, not exact mathematical equality.',
        'SciPy evaluates the half-line formula via the stable Faddeeva function. mpmath independently evaluates exp(z²)erfc(z) at high precision. QUADPACK independently integrates the Gaussian half-lines with a cosine weight, without using the closed form. Quadrature error estimates and absolute discrepancies are recorded, including large-s checks.',
        'Residual fit bias changes with the fit window because the fitted series omits s^-8 and higher terms. Precision stability and window stability are distinct checks; neither a finite fit nor a plot proves an exact power law.',
        '', '## Execution transcript', '', '```text', stdout.getvalue(), '```',
    ])
    theo.save_artifact('three_response_verification_report.md', '\n'.join(report))
    print('\nSaved formulas, computed datasets, SVG figure, report, and execution transcript.')

# Only this executed output is evidence of a run; no numerical results are prefilled.
transcript = stdout.getvalue()
theo.save_artifact('three_response_execution_output.txt', transcript)
print(transcript)