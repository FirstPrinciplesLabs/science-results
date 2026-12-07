import csv
import io
import json
import numpy as np
import mpmath as mp
from scipy.special import loggamma, roots_legendre
import theo

# All inputs below are taken from the inline sources. No input files are needed.
# The standard canonical BD propagator is explicitly specified, not inferred
# from the Ward target. No local contact or coincidence constant is changed.
mp.mp.dps = 65
sigma = mp.mpf('1.4397800187e-4')
nu = mp.sqrt(mp.mpf(9)/4-sigma)
nuc = 2*nu-mp.mpf(3)/2
mc2 = mp.mpf(9)/4-nuc*nuc
B = (mp.gamma(mp.mpf(3)/2)*mp.gamma(mp.mpf(3)/2-nu)**2
     *mp.gamma(nu)**2/(2*mp.pi**3*mp.gamma(3-2*nu)*mp.gamma(nuc)))
lines = []

def text(v):
    return mp.nstr(v, 35)

def emit(v=''):
    lines.append(str(v))
    print(v)

def save_csv(name, rows):
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    theo.save_artifact(name, out.getvalue())

def F_of(H, mass2):
    a = mp.sqrt(mp.mpf(9)/4-mass2/H**2)
    C = (mp.digamma(mp.mpf(3)/2+a)+mp.digamma(mp.mpf(3)/2-a)
         +2*mp.euler-1+mp.log(H**2))
    return (mass2-2*H**2)*C/(16*mp.pi**2)

F = F_of(mp.mpf(1), sigma)
pi0 = -mp.diff(lambda m: F_of(mp.mpf(1), m), sigma)

def ell(q):
    return -(sigma-2)/(8*mp.pi**2)-q/(48*mp.pi**2)

def omega_response(q, Pi):
    return -2*F+(q-2*sigma)*Pi+ell(q)

# x=(1+Z)/2. On -1 <= Z < 1 this is the real, nonsingular
# Euclidean/spacelike boundary value of the canonical BD two-point function.
# Lorentzian continuation is x -> x - i0 sign(t-t'); it is not needed
# for the separated-point and Euclidean harmonic tests performed here.
def G(a, x):
    ap = mp.mpf(3)/2+a
    am = mp.mpf(3)/2-a
    return mp.gamma(ap)*mp.gamma(am)*mp.hyp2f1(ap, am, 2, x)/(16*mp.pi**2)

# Independent light coefficient from the large negative-x BD asymptotic.
# G_a ~ A(a)(-x)^(-3/2+a); hence B=A(nu)^2/A(nuc), not 2A^2/A.
def A(a):
    return (mp.gamma(mp.mpf(3)/2-a)*mp.gamma(2*a)
            /(16*mp.pi**2*mp.gamma(mp.mpf(1)/2+a)))

B_asymptotic = A(nu)**2/A(nuc)

# Literal candidate principal-series measure, with respect to du (not d(u^2)).
def rho_float(u, parameter=None):
    u = np.asarray(u, dtype=float)
    n = float(nu if parameter is None else parameter)
    z = 0.5j*u
    L = (2*np.real(loggamma(0.75+n+z))
         +2*np.real(loggamma(0.75-n+z))
         +4*np.real(loggamma(0.75+z))
         -2*np.real(loggamma(1.5+1j*u))
         -2*np.real(loggamma(1j*u))-np.log(8*np.pi**4))
    return np.exp(L)

def rho_mp(u):
    z = mp.j*u/2
    return (abs(mp.gamma(mp.mpf(3)/4+nu+z))**2
            *abs(mp.gamma(mp.mpf(3)/4-nu+z))**2
            *abs(mp.gamma(mp.mpf(3)/4+z))**4
            /(8*mp.pi**4*abs(mp.gamma(mp.mpf(3)/2+mp.j*u))**2
              *abs(mp.gamma(mp.j*u))**2))

def nodes(order, split=32.0):
    t, w = roots_legendre(order)
    edges = np.linspace(0, split, int(np.ceil(split))+1)
    h = np.diff(edges)/2
    c = (edges[:-1]+edges[1:])/2
    u1 = (c[:, None]+h[:, None]*t).ravel()
    w1 = (h[:, None]*w).ravel()
    v = (t+1)/2
    u2 = split/v
    w2 = w*split/(2*v*v)
    return np.concatenate((u1, u2)), np.concatenate((w1, w2))

def continuum(qs, order, split=32.0):
    u, w = nodes(order, split)
    a = u*u+2.25
    q = np.asarray([float(v) for v in qs])
    return (-q[:, None]/(a[None, :]*(a[None, :]+q[:, None]))) @ (w*rho_float(u))

def base(q):
    return pi0-B*q/(mc2*(mc2+q))

emit('BD COMPOSITE NORMALIZATION AND WARD AUDIT')
emit('No fitted contact, normalization, additive F constant, determinant or root search.')
emit('sigma = '+text(sigma))
emit('F = '+text(F))
emit('Pi0 = '+text(pi0))
emit('B from supplied gamma expression = '+text(B))
emit('B from independent BD asymptotic = '+text(B_asymptotic))
emit('Relative B discrepancy = '+text(B_asymptotic/B-1))

# Compute every requested spectral mode and its numerical refinements.
s_strings = ['0', '1e-4', '1e-3', '1e-2', '0.1', '1', '3']
ss = [mp.mpf(v) for v in s_strings]
qs = [s*(s+3) for s in ss]
settings = [(12, 32), (24, 32), (48, 32), (96, 32), (96, 16), (96, 64)]
cs = {(n, split): continuum(qs, n, split) for n, split in settings}
reference = cs[(96, 32)]
Pis = [base(q)+mp.mpf(float(reference[j])) for j, q in enumerate(qs)]
convergence_rows = []
for n, split in settings:
    for j, st in enumerate(s_strings):
        convergence_rows.append({'order': n, 'split': split, 's': st,
            'continuum': repr(float(cs[(n, split)][j])),
            'difference_from_reference': repr(float(cs[(n, split)][j]-reference[j]))})
save_csv('bd_bubble_transform_convergence.csv', convergence_rows)

bubble_rows = []
for j, (st, q, Pi) in enumerate(zip(s_strings, qs, Pis)):
    refinement = max(abs(float(cs[k][j]-reference[j])) for k in settings if k[0] >= 24)
    bubble_rows.append({'s': st, 'q': text(q), 'Pi_R': text(Pi),
        'static_plus_light': text(base(q)), 'subtracted_continuum': repr(float(reference[j])),
        'quadrature_indicator': refinement, 'F_omega_unchanged_contacts': text(omega_response(q, Pi))})
    emit('s='+st+'  Pi_R='+text(Pi)+'  F_omega='+text(omega_response(q, Pi)))
save_csv('bd_retarded_bubble_and_ward_response.csv', bubble_rows)

# Independent Euclidean position-space test of the SUBTRACTED transform.
# On the unit S4, dV=2*pi^2*(1-Z^2)dZ. A normalized l harmonic
# contributes P_l(Z)=C_l^(3/2)(Z)/C_l^(3/2)(1).
# The canonical mass variation is -G*G: no extra Wick factor of two.
# P_l-1 removes the logarithmic UV divergence before integration.
# Integer l=1,3 test exactly q=4,18. Noninteger Euclidean harmonics
# are deliberately NOT substituted for the retarded continuation.
def direct_difference(l, digits, partition):
    with mp.workdps(digits):
        a = mp.sqrt(mp.mpf(9)/4-sigma)
        def integrand(x):
            if x == 1:
                return -mp.mpf(l*(l+3))/(32*mp.pi**2)
            if x == 0:
                return mp.mpf(0)
            z = 2*x-1
            # Factored forms avoid subtracting nearly equal polynomials.
            factor = mp.mpf(1) if l == 1 else (7*z*z+7*z+4)/4
            return -32*mp.pi**2*x*(1-x)**2*factor*G(a, x)**2
        return +mp.quad(integrand, [mp.mpf(v) for v in partition])

emit('\nIndependent S4 position-space subtracted harmonic integrals')
position_rows = []
position_values = {}
for l, j in [(1, 5), (3, 6)]:
    coarse = direct_difference(l, 40, ['0', '0.5', '0.9', '1'])
    fine = direct_difference(l, 60, ['0', '0.25', '0.5', '0.9', '0.99', '1'])
    spectral_difference = -B*qs[j]/(mc2*(mc2+qs[j]))+mp.mpf(float(reference[j]))
    Pi_position = pi0+fine
    position_values[l] = (Pi_position, abs(fine-coarse), abs(fine-spectral_difference))
    row = {'l': l, 'q': text(qs[j]), 'direct_Pi_minus_Pi0': text(fine),
        'spectral_Pi_minus_Pi0': text(spectral_difference),
        'direct_minus_spectral': text(fine-spectral_difference),
        'position_precision_partition_indicator': text(abs(fine-coarse)),
        'Pi_position_with_unchanged_anchor': text(Pi_position)}
    position_rows.append(row)
    emit(json.dumps(row))
save_csv('bd_position_space_subtracted_harmonics.csv', position_rows)

# Independent separated-point check of the entire candidate measure.
# This does not use F, Pi0, the Ward condition or a local subtraction.
# Spacelike points away from coincidence give exponentially decaying
# principal-series integrals. Keep arbitrary-precision gamma/hypergeometric
# arithmetic so the large discrete term does not mask the continuum.
def separated_continuum(x, cutoff, order):
    t, w = roots_legendre(order)
    total = mp.mpf(0)
    for panel in range(int(cutoff)):
        for tj, wj in zip(t, w):
            u = mp.mpf(panel)+mp.mpf(1)/2+mp.mpf(float(tj))/2
            weight = mp.mpf(float(wj))/2
            total += weight*rho_mp(u)*mp.re(G(mp.j*u, x))
    return total

emit('\nSeparated-point spectral decomposition checks; these can take several minutes.')
separated_rows = []
for x_string in ['0', '0.25']:
    x = mp.mpf(x_string)
    lhs = G(nu, x)**2
    light = B*G(nuc, x)
    evaluations = {}
    for cutoff, order in [(24, 12), (24, 24), (32, 24)]:
        evaluations[(cutoff, order)] = separated_continuum(x, cutoff, order)
    cref = evaluations[(32, 24)]
    for (cutoff, order), val in evaluations.items():
        row = {'x': x_string, 'Z': text(2*x-1), 'cutoff': cutoff, 'order': order,
            'BD_product': text(lhs), 'light_term': text(light),
            'principal_continuum': text(val),
            'product_minus_spectral': text(lhs-light-val),
            'continuum_refinement': text(val-cref)}
        separated_rows.append(row)
        emit(json.dumps(row))
save_csv('bd_separated_point_spectral_normalization.csv', separated_rows)

# Two analytic cross-checks on continuum normalization: conformally coupled
# nu=1/2 reduces the gamma measure exactly to u*tanh(pi*u)/(8*pi^2),
# while the Hadamard/flat-space UV coefficient is u/(8*pi^2).
measure_rows = []
for u in [0.1, 1.0, 10.0, 100.0]:
    conformal = float(rho_float(np.array([u]), 0.5)[0])
    closed = u*np.tanh(np.pi*u)/(8*np.pi**2)
    literal = float(rho_float(np.array([u]))[0])
    measure_rows.append({'u': u, 'conformal_gamma_density': conformal,
        'conformal_closed_density': closed, 'conformal_relative_error': conformal/closed-1,
        'light_mass_density': literal, 'UV_ratio': literal/(u/(8*np.pi**2))})
save_csv('bd_measure_analytic_cross_checks.csv', measure_rows)

required = (2*F-ell(mp.mpf(4)))/(4-2*sigma)
Pi4 = Pis[5]
ward = omega_response(mp.mpf(4), Pi4)
position_Pi4, position_indicator, transform_disagreement = position_values[1]
position_ward = omega_response(mp.mpf(4), position_Pi4)
# Fixed, predeclared absolute tolerances; never scale them to the discrepancy.
ward_tolerance = mp.mpf('1e-9')
position_tolerance = mp.mpf('1e-8')
separated_tolerance = mp.mpf('1e-9')
ward_pass = bool(abs(ward) < ward_tolerance and abs(position_ward) < ward_tolerance)
transform_pass = bool(all(v[1] < position_tolerance and v[2] < position_tolerance
                          for v in position_values.values()))
separated_pass = bool(all(abs(mp.mpf(r['product_minus_spectral'])) < separated_tolerance
                          for r in separated_rows if r['cutoff'] == 32))
Hprime = mp.diff(lambda H: F_of(H, sigma), mp.mpf(1))
static_residual = omega_response(mp.mpf(0), pi0)/(-24)-Hprime/24

# A diagnostic of a recognizable finite mismatch, NOT an added correction.
# The exact number is fixed independently of this calculation. Comparing to
# it is not used to replace the bubble, contacts, F, or the Ward target.
anomaly_unit = 1/(12*mp.pi**2)
checks = {
    'F': text(F), 'Pi0': text(pi0),
    'B_asymptotic_relative_error': text(B_asymptotic/B-1),
    'Pi_q4_required_by_supplied_identity': text(required),
    'Pi_q4_spectral': text(Pi4), 'Pi_q4_position': text(position_Pi4),
    'spectral_minus_required': text(Pi4-required),
    'pure_gauge_residual_spectral': text(ward),
    'pure_gauge_residual_position': text(position_ward),
    'Ward_absolute_tolerance': text(ward_tolerance), 'Ward_pass': ward_pass,
    'static_R_residual': text(static_residual),
    'subtracted_transform_position_agreement': transform_pass,
    'subtracted_transform_absolute_tolerance': text(position_tolerance),
    'separated_point_spectral_agreement': separated_pass,
    'separated_point_absolute_tolerance': text(separated_tolerance),
    'Ward_residual_plus_1_over_12pi2': text(ward+anomaly_unit),
    'position_Ward_residual_plus_1_over_12pi2': text(position_ward+anomaly_unit),
    'changes_to_local_contacts_or_F': 'none',
    'bubble_correction_applied': 'none',
    'error_estimates': 'Empirical refinements, not certified bounds',
    'spectral_inversion_status': 'Asymptotic residue derived analytically; candidate continuum checked by conformal/UV limits and separated-point reconstruction, not a complete analytic inversion proof'
}
if transform_pass and separated_pass and not ward_pass:
    conclusion = ('The supplied spectral measure and subtracted resolvent survive these independent '
                  'position-space checks, but the unchanged Step B identity does not. There is no '
                  'justified bubble correction in these tests. The finite mismatch must be traced '
                  'to the compatibility of the stated Wick-square renormalization and local Weyl '
                  'identity; a static scaling check does not test its derivative contact. No forced pass is reported.')
elif ward_pass and transform_pass and separated_pass:
    conclusion = ('The unchanged formula passes the executed checks at the stated tolerances. '
                  'This is numerical validation at the tested points, not a full analytic spectral inversion proof.')
else:
    conclusion = ('At least one independent validation is unresolved or fails. Inspect the position-space '
                  'and quadrature tables before attributing the discrepancy. No correction or covariance pass is inferred.')
checks['conclusion'] = conclusion
emit('\nVALIDATION SUMMARY')
emit(json.dumps(checks, indent=2))
theo.save_artifact('bd_ward_first_principles_validation.json', json.dumps(checks, indent=2))

latex = r'''\begin{gathered}
x=\frac{1+Z}{2},\qquad
G_a(x)=\frac{\Gamma(\frac32+a)\Gamma(\frac32-a)}{16\pi^2}
{}_2F_1\!\left(\frac32+a,\frac32-a;2;x\right),\\
A(a)=\frac{\Gamma(\frac32-a)\Gamma(2a)}{16\pi^2\Gamma(\frac12+a)},\quad
\nu_c=2\nu-\frac32,\quad B=\frac{A(\nu)^2}{A(\nu_c)},\quad m_c^2=\frac94-\nu_c^2,\\
\rho_\nu(u)=\frac{|\Gamma(\frac34+\nu+iu/2)|^2|\Gamma(\frac34-\nu+iu/2)|^2|\Gamma(\frac34+iu/2)|^4}
{8\pi^4|\Gamma(\frac32+iu)|^2|\Gamma(iu)|^2},\\
G_\nu(x)^2\stackrel{?}{=} B G_{\nu_c}(x)+\int_0^\infty\rho_\nu(u)G_{iu}(x)\,du,
\qquad \rho_{1/2}(u)=\frac{u\tanh(\pi u)}{8\pi^2},\\
P_l(Z)=\frac{C_l^{3/2}(Z)}{C_l^{3/2}(1)},\quad q_l=l(l+3),\\
\Pi(q_l)-\Pi(0)=2\pi^2\int_{-1}^{1}(1-Z^2)G_\nu\!\left(\frac{1+Z}{2}\right)^2[P_l(Z)-1]\,dZ,\\
\Pi_R(q)=\Pi_R(0)-\frac{Bq}{m_c^2(m_c^2+q)}
-\int_0^\infty\frac{q\rho_\nu(u)}{(u^2+\frac94)(u^2+\frac94+q)}\,du,\\
\ell(q)=-\frac{\sigma-2}{8\pi^2}-\frac{q}{48\pi^2},\qquad
\mathcal W(q)=-2F+(q-2\sigma)\Pi_R(q)+\ell(q),\qquad
\mathcal W(4)\stackrel{?}{=}0.
\end{gathered}'''
theo.save_artifact('bd_normalization_and_independent_transform.tex', latex)

report = '''FIRST-PRINCIPLES NORMALIZATION AND DOMAIN

The canonical four-dimensional BD propagator is specified explicitly in the equation asset, with H=1 and invariant Z=1 at coincidence. Its local singularity is 1/[8 pi^2(1-Z)], fixing the canonical normalization independently of the Ward target. On the Euclidean sphere and at the tested spacelike points there is no branch ambiguity. Analytic continuation to Lorentzian BD boundary values is standard; the script does not numerically integrate a light-cone distribution.

For the response to the coefficient sigma in P=-Box+sigma, differentiating the inverse operator gives delta G=-G delta sigma G. Thus the mass-response kernel is G squared, not twice G squared. The connected Wick-square correlator itself is twice G squared; its source coupling carries the compensating factor one-half. Confusing these two conventions doubles both the residue and continuum.

For large negative x, the hypergeometric connection formula gives G_a(x)~A(a)(-x)^(-3/2+a). Matching the slowest power in G_nu squared gives nu_c=2nu-3/2 and B=A(nu)^2/A(nu_c). Gamma duplication reduces this expression to the supplied B. Here nu is between 3/4 and 3/2; only the leading light pole lies in the complementary range. This derives the light residue without using F or the Ward relation.

The candidate principal density is used with respect to du. A measure in d(u squared) would require its Jacobian. Gamma recurrence and duplication at nu=1/2 reduce it to u tanh(pi u)/(8 pi^2); Stirling expansion gives u/(8 pi^2) in the UV, consistent with the canonical short-distance bubble. These necessary analytic checks alone are not a proof of the general density. The script therefore also reconstructs the entire separated-point product at two spacelike separations using arbitrary-precision propagators and independent cutoff/order refinements. This is a nontrivial normalization check without any local subtraction, but not a complete analytic contour-inversion derivation of the density at all separations.

The resolvent factor follows from (-Box+m squared)^(-1) acting on exp(st), since -Box exp(st)=s(s+3)exp(st). Its eigenvalue is 1/(m squared+q), with retarded past boundary conditions for Re(s)>0. Subtracting the q=0 value produces -q/[m squared(m squared+q)]. The continuum grows linearly, so this one subtraction makes the integral convergent. Pi0 is still the supplied renormalization anchor, not a consequence of the spectral integral. No polynomial is inferred by fitting the Ward condition.

INDEPENDENT POSITION-SPACE TRANSFORM

On the unit S4, the radial volume element is 2 pi^2(1-Z squared)dZ. The zonal harmonic normalized to one at coincidence is C_l^(3/2)(Z)/C_l^(3/2)(1). Applying the convolution kernel G squared to this harmonic and subtracting the l=0 eigenvalue gives the finite integral saved in the equation asset. For l=1 and 3 it tests precisely q=4 and 18. The subtraction is made inside the integrand, before quadrature; it is not a subtraction of separately divergent numerical integrals. Factored polynomials remove cancellation at coincidence. The endpoint limit is -q/(32 pi^2) in the x coordinate used by the code.

Integer Euclidean harmonic moments of a BD spectral representation give the same resolvent values at q=l(l+3). Noninteger Gegenbauer continuations are not substituted for the retarded answer: antipodal boundary conditions would need separate analysis. Consequently the full requested retarded mode table is spectral, while q=4 and q=18 receive independent position-space checks.

INTERPRETATION AND LIMITATIONS

The unchanged local polynomial and complete supplied F are used throughout. Both the spectral Ward residual and the position-space Ward residual are reported, even when nonzero. The diagnostic residual+1/(12 pi^2) tests a recognizable finite constant; it is not an applied counterterm, and numerical proximity to it does not uniquely identify a permissible renormalization change. In particular, agreement of two bubble calculations together with a failing Ward identity is evidence against repairing the bubble to satisfy that identity. The constant-Weyl/static test only constrains the q=0 contact and cannot validate a derivative Weyl contact independently.

A full analytic derivation of the finite Weyl transformation of the precise Wick-square subtraction used to define the supplied F is outside what is established by these tests. No claim of a uniquely justified contact correction is made. If the spectral representation passes and the identity fails, the honest result is an incompatibility of the supplied ingredients, not covariance of a retuned answer. All numerical tolerances are declared in advance; refinement indicators are empirical, not rigorous bounds. No determinant or root search is performed.

EXECUTED CONCLUSION
'''+conclusion+'\n\n'+json.dumps(checks, indent=2)
theo.save_artifact('bd_ward_derivation_and_scope.txt', report)
theo.save_artifact('bd_ward_execution_stdout.txt', '\n'.join(lines)+'\n')