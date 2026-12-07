import csv
import io
import numpy as np
import mpmath as mp
from scipy.special import loggamma, roots_legendre
import theo

# Use the supplied artifact literally: no fitted normalization or counterterm.
mp.mp.dps = 90
sigma = mp.mpf('1.4397800187e-4')
nu = mp.sqrt(mp.mpf(9)/4 - sigma)
nuc = 2*nu - mp.mpf(3)/2
mc2 = (mp.mpf(3)/2 - nuc)*(mp.mpf(3)/2 + nuc)
B = (mp.gamma(mp.mpf(3)/2)*mp.gamma(mp.mpf(3)/2-nu)**2
     * mp.gamma(nu)**2 / (2*mp.pi**3*mp.gamma(3-2*nu)*mp.gamma(nuc)))
s_text = ['0', '1e-4', '1e-3', '1e-2', '0.1', '1', '3']
s_mp = [mp.mpf(x) for x in s_text]
q_mp = [s*(s+3) for s in s_mp]
q = np.array([float(x) for x in q_mp])


def C_at(mass_squared):
    a = mp.sqrt(mp.mpf(9)/4 - mass_squared)
    return (mp.digamma(mp.mpf(3)/2+a)
            + mp.digamma(mp.mpf(3)/2-a) + 2*mp.euler-1)


def static_response(mass_squared):
    a = mp.sqrt(mp.mpf(9)/4 - mass_squared)
    trigamma_difference = (mp.polygamma(1, mp.mpf(3)/2+a)
                          - mp.polygamma(1, mp.mpf(3)/2-a))
    return (-C_at(mass_squared)
            + (mass_squared-2)*trigamma_difference/(2*a))/(16*mp.pi**2)


# The attachment supplies -F', not an explicit coincidence formula for F.
# This is a primitive of that derivative, up to a sigma-independent constant;
# its finite differences are an internal check, not an independent input check.
def F_primitive(mass_squared):
    return (mass_squared-2)*C_at(mass_squared)/(16*mp.pi**2)


pi0 = static_response(sigma)
# Combine the large static and discrete terms at high precision first.
base_mp = [pi0 - B*x/(mc2*(mc2+x)) for x in q_mp]
base = np.array([float(x) for x in base_mp])
nu_float = float(nu)


def rho(mu):
    mu = np.asarray(mu, dtype=float)
    z = 0.5j*mu
    log_value = (
        2*np.real(loggamma(0.75+nu_float+z))
        + 2*np.real(loggamma(0.75-nu_float+z))
        + 4*np.real(loggamma(0.75+z))
        - 2*np.real(loggamma(1.5+1j*mu))
        - 2*np.real(loggamma(1j*mu))
        - np.log(8*np.pi**4)
    )
    return np.exp(log_value)


def integrate_nodes(mu, weights):
    a = mu*mu + 2.25
    # Exact algebraic subtraction avoids cancellation of two reciprocals.
    kernels = -q[:, None]/(a[None, :]*(a[None, :]+q[:, None]))
    return kernels @ (weights*rho(mu))


def finite_continuum(cutoff, order):
    # Composite Gauss-Legendre, panels of width at most one.
    n_panels = int(np.ceil(cutoff))
    edges = np.linspace(0, cutoff, n_panels+1)
    x, w = roots_legendre(order)
    half = np.diff(edges)/2
    mid = (edges[:-1]+edges[1:])/2
    mu = (mid[:, None]+half[:, None]*x).ravel()
    weights = (half[:, None]*w).ravel()
    return integrate_nodes(mu, weights)


def infinite_continuum(order, split=32.0):
    # Integrate [0, split] directly, then mu=split/v on v in (0,1).
    # This evaluates the supplied density on the entire infinite interval;
    # it does not replace the tail with its leading asymptotic coefficient.
    value = finite_continuum(split, order)
    x, w = roots_legendre(order)
    v = (x+1)/2
    mu = split/v
    weights = (w/2)*split/(v*v)
    return value + integrate_nodes(mu, weights)


lines = []
def emit(text=''):
    text = str(text)
    lines.append(text)
    print(text)


def save_csv(name, fieldnames, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=fieldnames)
    writer.writeheader()
    writer.writerows(rows)
    theo.save_artifact(name, stream.getvalue())


emit('DE SITTER COMPOSITE BUBBLE — literal spectral-artifact evaluation')
emit('H=mu_ren=1; BD state; sigma='+mp.nstr(sigma, 18))
emit('nu    = '+mp.nstr(nu, 30))
emit('nu_c  = '+mp.nstr(nuc, 30))
emit('mc^2  = '+mp.nstr(mc2, 30))
emit('B     = '+mp.nstr(B, 30))
emit('Pi(0) = '+mp.nstr(pi0, 40))
emit('Static/discrete arithmetic: 90 decimal digits; continuum: float64 log-gamma.')
emit('No extra factor of two, sign adjustment, or normalization fitting is applied.')
emit()

orders = [12, 24, 48, 96]
inf_results = {n: infinite_continuum(n) for n in orders}
reference_cont = inf_results[96]
reference_pi = base + reference_cont

emit('Infinite-interval convergence: direct panels plus reciprocal tail')
emit('order    max |continuum(order)-continuum(96)|')
inf_rows = []
for n in orders:
    error = float(np.max(np.abs(inf_results[n]-reference_cont)))
    emit(f'{n:5d}    {error:.12e}')
    for j, st in enumerate(s_text):
        inf_rows.append({'order': n, 's': st,
                         'continuum': float(inf_results[n][j]),
                         'Pi_R': float(base[j]+inf_results[n][j]),
                         'difference_from_order96': float(inf_results[n][j]-reference_cont[j])})
save_csv('bubble_infinite_interval_convergence.csv', list(inf_rows[0]), inf_rows)

emit()
emit('Finite-cutoff convergence: raw truncations, WITHOUT tail correction')
emit('cutoff order  max |Pi_cut-Pi_infinity|  error_at_s=3')
cutoff_rows = []
for cutoff in [8, 16, 32, 64, 128, 256]:
    for order in [8, 16, 32]:
        cont = finite_continuum(float(cutoff), order)
        differences = cont-reference_cont
        emit(f'{cutoff:6d} {order:5d}  {np.max(np.abs(differences)):.12e}  {differences[-1]:+.12e}')
        for j, st in enumerate(s_text):
            cutoff_rows.append({'cutoff': cutoff, 'order': order, 's': st,
                                'continuum_truncated': float(cont[j]),
                                'Pi_R_truncated': float(base[j]+cont[j]),
                                'difference_from_infinite_reference': float(differences[j])})
save_csv('bubble_cutoff_resolution_convergence.csv', list(cutoff_rows[0]), cutoff_rows)

emit()
emit('Final bubble values: infinite-interval order 96')
emit('s          Pi_R(s)                  continuum difference       quadrature indicator')
result_rows = []
latex_values = []
for j, st in enumerate(s_text):
    value_mp = base_mp[j]+mp.mpf(float(reference_cont[j]))
    indicator = abs(float(reference_cont[j]-inf_results[48][j]))
    value_text = mp.nstr(value_mp, 20)
    emit(f'{st:8s}   {value_text:24s} {reference_cont[j]:+.12e}   {indicator:.3e}')
    result_rows.append({'s': st, 'Pi_R': value_text,
                        'static_plus_discrete': mp.nstr(base_mp[j], 28),
                        'subtracted_continuum': float(reference_cont[j]),
                        'order96_minus_order48_absolute': indicator})
    latex_values.append(st+' & '+mp.nstr(value_mp))
save_csv('retarded_composite_bubble.csv', list(result_rows[0]), result_rows)
emit('Indicators are empirical refinement differences, not certified error bounds.')

emit()
emit('Static susceptibility checks')
analytic_derivative = mp.diff(F_primitive, sigma)
emit('Pi_R(0) + derivative of reconstructed F = '+mp.nstr(pi0+analytic_derivative, 12))
emit('Pi_R(0) is fixed by the subtraction prescription; this is not an independent spectral sum rule.')
emit('relative step    -central_difference(F)                    residual to Pi_R(0)')
fd_rows = []
for rel_text in ['0.1', '0.01', '0.001', '0.0001', '0.00001', '0.000001', '0.00000001']:
    h = sigma*mp.mpf(rel_text)
    fd = -(F_primitive(sigma+h)-F_primitive(sigma-h))/(2*h)
    residual = fd-pi0
    emit(f'{rel_text:13s} {mp.nstr(fd, 32):36s} {mp.nstr(residual, 12)}')
    fd_rows.append({'relative_step': rel_text, 'absolute_step': mp.nstr(h, 35),
                    'negative_central_derivative': mp.nstr(fd, 45),
                    'residual': mp.nstr(residual, 30),
                    'relative_residual': mp.nstr(residual/pi0, 25)})
save_csv('static_susceptibility_finite_differences.csv', list(fd_rows[0]), fd_rows)

emit()
emit('Supplementary UV-density diagnostic (not a position-space normalization check)')
uv_rows = []
for mass in [10.0, 100.0, 1000.0]:
    density = float(rho(np.array([mass]))[0])
    ratio = density/(mass/(8*np.pi**2))
    emit(f'mu={mass:g}: rho/(mu/(8*pi^2))={ratio:.12g}')
    uv_rows.append({'mu': mass, 'rho': density, 'ratio_to_stated_UV_asymptote': ratio})
save_csv('spectral_density_uv_diagnostic.csv', list(uv_rows[0]), uv_rows)

limitations = '''Position-space comparison cannot be completed using exactly a prescription in this attachment: the supplied version states the abstract product decomposition and A(a), but gives no position-space formula for G_a(x,x'), no definition of its invariant separation variable, and no analytic-continuation or i0/boundary-value prescription. A(a) fixes an asymptotic coefficient, not the full position-space boundary value. In particular, the argument and branch of a candidate hypergeometric propagator, its relation to flat-patch points, and the prescription for the principal-series integral at those points are not specified. Supplying a standard convention would add information rather than follow the stipulated artifact. No comparison points, position-space residuals, or successful position-space check are therefore claimed.

The attachment also does not give F(sigma) itself. Finite differences here use F_primitive=(sigma-2)C(nu)/(16*pi^2), reconstructed from the stated analytic derivative up to an irrelevant sigma-independent constant. This tests differentiation and arithmetic internally, not against an independently supplied coincidence formula. Pi_R(0) equals the analytic susceptibility by the prescribed subtraction anchor; it is not independently predicted by the subtracted integral, which vanishes at s=0.

The displayed continuum errors are refinement diagnostics in float64, not rigorous error bounds. The full spectral density and discrete coefficient are used literally. No determinant, branch search, or root search is performed.'''
emit()
emit(limitations)
theo.save_artifact('bubble_scope_and_limitations.txt', limitations)

equation = r'''\begin{gathered}
\nu=\sqrt{\frac94-\sigma},\quad \nu_c=2\nu-\frac32,\quad m_c^2=\frac94-\nu_c^2,\quad q=s(s+3),\\
B_\nu=\frac{\Gamma(\frac32)\Gamma(\frac32-\nu)^2\Gamma(\nu)^2}{2\pi^3\Gamma(3-2\nu)\Gamma(2\nu-\frac32)},\\
\rho_\nu(u)=\frac{|\Gamma(\frac34+\nu+iu/2)|^2|\Gamma(\frac34-\nu+iu/2)|^2|\Gamma(\frac34+iu/2)|^4}{8\pi^4|\Gamma(\frac32+iu)|^2|\Gamma(iu)|^2},\\
C(\nu)=\psi(\tfrac32+\nu)+\psi(\tfrac32-\nu)+2\gamma_E-1,\\
\Pi_R(0)=\frac{-C(\nu)+\frac{\sigma-2}{2\nu}[\psi_1(\frac32+\nu)-\psi_1(\frac32-\nu)]}{16\pi^2},\\
\Pi_R(s)=\Pi_R(0)-\frac{B_\nu q}{m_c^2(m_c^2+q)}-\int_0^\infty\frac{q\rho_\nu(u)\,du}{(u^2+\frac94)(u^2+\frac94+q)}
\end{gathered}'''
theo.save_artifact('normalized_retarded_bubble_equations.tex', equation)
theo.save_artifact('retarded_bubble_numerical_values.tex',
                   '\\begin{array}{r r}s & \\Pi_R(s) \\\\ '
                   + ' \\\\ '.join(latex_values) + '\\end{array}')
theo.save_artifact('bubble_execution_stdout.txt', '\n'.join(lines)+'\n')