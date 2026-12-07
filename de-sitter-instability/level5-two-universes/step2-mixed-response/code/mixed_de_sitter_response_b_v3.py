import csv
import io
import json
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.special import loggamma, roots_legendre

# Theo captures outputs when available; ordinary Python writes the same assets
# into the current directory. No input files or fabricated research inputs.
try:
    import theo
except ImportError:
    class LocalArtifacts:
        @staticmethod
        def save_artifact(name, content):
            Path(name).write_text(content, encoding='utf-8')
    theo = LocalArtifacts()

mp.mp.dps = 85
sigma = mp.mpf('1.4397800187e-4')
s_labels = ['0', '1e-4', '1e-3', '1e-2', '0.1', '1', '3']
ss = [mp.mpf(x) for x in s_labels]
qs = [s*(s+3) for s in ss]
nu = mp.sqrt(mp.mpf(9)/4-sigma)
nuc = 2*nu-mp.mpf(3)/2
mc2 = mp.mpf(9)/4-nuc**2
B = (mp.gamma(mp.mpf(3)/2)*mp.gamma(mp.mpf(3)/2-nu)**2
     *mp.gamma(nu)**2/(2*mp.pi**3*mp.gamma(3-2*nu)*mp.gamma(nuc)))
lines = []

def emit(message=''):
    message = str(message)
    lines.append(message)
    print(message, flush=True)

def fmt(value):
    return mp.nstr(value, 28)

def save_csv(name, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    theo.save_artifact(name, stream.getvalue())

def F_of(H, mass2):
    a = mp.sqrt(mp.mpf(9)/4-mass2/H**2)
    C = (mp.digamma(mp.mpf(3)/2+a)+mp.digamma(mp.mpf(3)/2-a)
         +2*mp.euler-1+mp.log(H**2))
    return (mass2-2*H**2)*C/(16*mp.pi**2)

F = F_of(mp.mpf(1), sigma)
pi0 = -mp.diff(lambda x: F_of(mp.mpf(1), x), sigma)

def rho(u):
    u = np.asarray(u, dtype=float)
    z = 0.5j*u
    n = float(nu)
    L = (2*np.real(loggamma(0.75+n+z))
         +2*np.real(loggamma(0.75-n+z))
         +4*np.real(loggamma(0.75+z))
         -2*np.real(loggamma(1.5+1j*u))
         -2*np.real(loggamma(1j*u))-np.log(8*np.pi**4))
    return np.exp(L)

def spectral_nodes(order, split):
    t, w = roots_legendre(order)
    edges = np.linspace(0, split, int(np.ceil(split))+1)
    half = np.diff(edges)/2
    mid = (edges[:-1]+edges[1:])/2
    u1 = (mid[:, None]+half[:, None]*t).ravel()
    w1 = (half[:, None]*w).ravel()
    v = (t+1)/2
    u2 = split/v
    w2 = w*split/(2*v*v)
    u = np.concatenate([u1, u2])
    return u, np.concatenate([w1, w2])*rho(u)

def continuum(qvalues, order=96, split=32.0):
    u, wrho = spectral_nodes(order, split)
    a = u*u+2.25
    q = np.array([float(x) for x in qvalues])
    return (-q[:, None]/(a[None, :]*(a[None, :]+q[:, None]))) @ wrho

def base(q):
    return pi0-B*q/(mc2*(mc2+q))

# These are inherited contact polynomials, not a newly established
# first-principles metric variation of the exact subtraction.
def contacts(q):
    a_sigma = (sigma-2)/(16*mp.pi**2)+q/(96*mp.pi**2)
    a_R = -(sigma-2)/(96*mp.pi**2)-q/(480*mp.pi**2)-1/(1440*mp.pi**2)
    ell = -(sigma-2)/(8*mp.pi**2)-q/(48*mp.pi**2)
    return a_sigma, a_R, ell

def fomega(q, Pi):
    return -2*F+(q-2*sigma)*Pi+contacts(q)[2]

def A_background(H, mass2):
    return (mass2-2*H**2)**2/(32*mp.pi**2)-H**4/(240*mp.pi**2)

def T_background(H, mass2):
    # External minimally coupled mass trace, not an unspecified on-gap trace.
    return -mass2*F_of(H, mass2)+A_background(H, mass2)

scope = '''STATUS AND MISSING PRESCRIPTION

This run does not derive or add a new local term. The inline grounding supplies F(H,sigma), the spectral bubble, and earlier asserted contact polynomials. It does not supply the exact bilocal common Hadamard parametrix, including its finite smooth part and the conserved stress point-splitting operator. The earlier response's prose is the assertion under audit, not an independent specification or derivation of that prescription.

The coincidence transport coefficient [v0]=(sigma-R/6)/2 fixes the logarithmic singularity. It does not, by itself, establish the finite derivative term in the Weyl variation of the subtracted coincidence limit. Establishing that term requires expanding U/d and V log(mu^2 d), their metric variations, and the chosen smooth finite subtraction with a fixed convention for the world function d and normalization. This calculation is not supplied by the attached sources, and this script does not fabricate it. The claim that the earlier derivative contact follows from that expansion is therefore not promoted to a proven result.

The numerical cancellation W+1/(12 pi^2) is not used to choose a contact. A q-independent correction 1/(12 pi^2) would change the already matching static H derivative. A polynomial q/(48 pi^2) would preserve that static check and give the same value at q=4, but those two facts do not derive that polynomial, exclude higher-degree alternatives, or establish a conserved variational stress response. Neither correction is applied or treated as a permitted finite counterterm. Setting extra R^2 and Weyl^2 couplings to zero does not replace the missing point-splitting derivation.

All metric and trace response values below are evaluations of the inherited ansatz. They are not certified renormalized responses: its pure-gauge obstruction persists. At s=1 the curvature response is undefined, rather than a reported l'Hopital value of a function with a nonzero numerator. Away from s=1, dividing by delta R gives provisional ansatz values only. Consequently Step B is not completed as a Ward-consistent physical response by this run.

TRACE AND CONSERVATION DOMAIN

The numerical trace convention used is the external minimally coupled scalar identity T_ext=-sigma F-(1/2) Box F+A. Its scalar-source variation includes -F delta sigma. With an independent external sigma the Ward identity is sourced, div T_ext=-(F/2)d sigma; ordinary conservation is not the appropriate scalar-source test. At fixed sigma the stress should be conserved.

Density and pressure are reconstructed algebraically from the trace and the sourced homogeneous Ward identity. Their residuals test reconstruction arithmetic only, not independent conservation of a stress response obtained by point splitting. No such independent conserved stress kernel is established here. An interacting on-gap trace requires bare mass, curvature coupling and the auxiliary contribution; those numerical research inputs are not supplied. Its response is reported as a coefficient basis, not by inventing parameters.

GENERAL PURE GAUGE VERSUS CONFORMAL MODES

Write ds^2=-(1+2A)dt^2+exp(2t)(1+2psi)dx^2. A time diffeomorphism with generator xi exp(st) has A=s xi and psi=xi. Direct geometric variation gives delta R=6(s+4)(s psi-A)=0 for every s. A conformal mode has A=psi=omega and delta R=6(q-4)omega. It is pure gauge only at s=1 among the requested nonnegative s. Requiring the conformal response to vanish for general q would be incorrect.

For s != 1 one can decompose A=omega+s xi, psi=omega+xi, with omega=(s psi-A)/(s-1). Extending a conformal response using this decomposition gives zero for pure gauge by construction. The general-s table explicitly labels this as a kinematic projection, not an independent Ward validation. At s=1 this decomposition degenerates; the nonzero conformal response is an actual obstruction. A lapse/spatial stress kernel computed independently from the specified subtraction is needed for a substantive all-q Ward test.

No determinant, root search, fitted normalization, or bubble correction is used. The attached independent position-space audit is accepted as supplied evidence; it is not relabeled as a newly executed position-space calculation. This run recomputes the literal full spectral bubble and its convergence. No new execution output exists until this script is run. All saved stdout is generated by that run, not copied from the supplied output.
'''

emit('STEP B: PRESCRIPTION AUDIT AND LITERAL RESPONSE RECOMPUTATION')
emit('No new local term is derived or applied; no Ward-consistent completion is claimed.')
emit('sigma='+fmt(sigma)+'; H=mu=1; BD; homogeneous k=0')
emit('F='+fmt(F)+'; Pi(0)='+fmt(pi0))
emit('Local/discrete arithmetic: 85 digits. Continuum: float64 full gamma density.')
theo.save_artifact('step_b_prescription_scope.txt', scope)

settings = [(12, 32.0), (24, 32.0), (48, 32.0), (96, 32.0),
            (96, 16.0), (96, 64.0), (96, 128.0)]
cont = {setting: continuum(qs, *setting) for setting in settings}
reference = cont[(96, 32.0)]
Pis = [base(q)+mp.mpf(float(reference[j])) for j, q in enumerate(qs)]
convergence_rows = []
emit('\nINFINITE-INTERVAL QUADRATURE REFINEMENT')
for order, split in settings:
    diff = cont[(order, split)]-reference
    emit(f'order={order:3d}, split={split:5g}, max continuum difference={np.max(np.abs(diff)):.12e}')
    for j, st in enumerate(s_labels):
        convergence_rows.append({'order': order, 'split': split, 's': st,
                                 'continuum': repr(float(cont[(order, split)][j])),
                                 'difference_from_reference': repr(float(diff[j]))})
save_csv('step_b_full_spectral_convergence.csv', convergence_rows)

rows = []
emit('\nINHERITED ANSATZ VALUES: NOT WARD-CERTIFIED PHYSICAL RESPONSES')
for j, (st, s, q, Pi) in enumerate(zip(s_labels, ss, qs, Pis)):
    aS, aR, ell = contacts(q)
    fS = -Pi
    fW = fomega(q, Pi)
    tS = -(sigma-q/2)*fS-F+aS
    tW = -(sigma-q/2)*fW+6*(q-4)*aR
    rhoS = (s*F/2-tS)/(s+4)
    rhoW = -tW/(s+4)
    pS = (tS+rhoS)/3
    pW = (tW+rhoW)/3
    residualS = s*rhoS+3*(rhoS+pS)-s*F/2
    residualW = s*rhoW+3*(rhoW+pW)
    refinement = max(abs(float(cont[k][j]-reference[j])) for k in settings if k[0] >= 24)
    row = {'s': st, 'q': fmt(q), 'Pi_R': fmt(Pi), 'F_sigma': fmt(fS),
           'inherited_F_omega': fmt(fW), 'a_sigma': fmt(aS), 'a_R': fmt(aR),
           'inherited_ell': fmt(ell), 'new_contact_added': '0',
           'external_T_sigma': fmt(tS), 'external_T_omega': fmt(tW),
           'rho_sigma_reconstructed': fmt(rhoS), 'rho_omega_reconstructed': fmt(rhoW),
           'p_sigma_reconstructed': fmt(pS), 'p_omega_reconstructed': fmt(pW),
           'sourced_energy_reconstruction_residual_sigma': fmt(residualS),
           'energy_reconstruction_residual_omega': fmt(residualW),
           'continuum_refinement_indicator': refinement,
           'gap_T_sigma_constant': fmt(aS), 'gap_T_sigma_m2_coefficient': fmt(Pi),
           'gap_T_sigma_c_coefficient': fmt(q*Pi)}
    if q == 4:
        row.update({'F_R_fixed_sigma': 'undefined', 'external_T_R_fixed_sigma': 'undefined',
                    'gap_T_R_constant': fmt(aR), 'gap_T_R_m2_coefficient': 'undefined',
                    'gap_T_R_c_coefficient': 'undefined',
                    'status': 'pure-gauge obstruction; no removable limit established'})
    else:
        fR = fW/(6*(q-4))
        tR = -(sigma-q/2)*fR+aR
        row.update({'F_R_fixed_sigma': fmt(fR), 'external_T_R_fixed_sigma': fmt(tR),
                    'gap_T_R_constant': fmt(aR), 'gap_T_R_m2_coefficient': fmt(-fR),
                    'gap_T_R_c_coefficient': fmt(-q*fR),
                    'status': 'provisional inherited ansatz, not covariance validated'})
    rows.append(row)
    emit('s='+st+'  F_R|sigma='+row['F_R_fixed_sigma']
         +'  external T_sigma='+fmt(tS)+'  external T_R='+row['external_T_R_fixed_sigma'])
    emit('    inherited F_omega='+fmt(fW)+'; reconstruction residuals='+fmt(residualS)+', '+fmt(residualW))
save_csv('step_b_provisional_response_coefficients.csv', rows)

ward4 = fomega(mp.mpf(4), Pis[5])
emit('\nACTUAL PURE-GAUGE OBSTRUCTION AT s=1')
emit('W='+fmt(ward4))
emit('Diagnostic only: W+1/(12 pi^2)='+fmt(ward4+1/(12*mp.pi**2)))
emit('No cancellation-based correction is applied.')

# General-s geometric test: derive curvature from lapse/spatial perturbations.
# delta H_proper = dot(psi)-A; delta R=6[d/dt(delta H)-A dot(H)+4H delta H].
# Background dot(H)=0 and H=1 give the expression below.
gauge_rows = []
emit('\nGENERAL-s PURE-GAUGE KINEMATICS; NOT AN INDEPENDENT RESPONSE TEST')
for st, s, q, Pi in zip(s_labels, ss, qs, Pis):
    A, psi = s, mp.mpf(1)
    dH = s*psi-A
    dR = 6*(s+4)*dH
    projected = 'degenerate; conformal Ward obstruction above' if s == 1 else fmt(fomega(q, Pi)*(s*psi-A)/(s-1))
    gauge_rows.append({'s': st, 'q': fmt(q), 'gauge_lapse_A': fmt(A),
                       'gauge_spatial_psi': fmt(psi), 'geometric_delta_H': fmt(dH),
                       'geometric_delta_R': fmt(dR),
                       'F_pure_gauge_by_projection_only': projected,
                       'independent_all_q_Ward_test': 'not established'})
    emit('s='+st+' delta R='+fmt(dR)+'; projected scalar response='+projected)
save_csv('step_b_general_s_gauge_kinematics.csv', gauge_rows)

Hprime = mp.diff(lambda h: F_of(h, sigma), mp.mpf(1))
THprime = mp.diff(lambda h: T_background(h, sigma), mp.mpf(1))
TSprime = mp.diff(lambda x: T_background(mp.mpf(1), x), sigma)
fR0 = fomega(mp.mpf(0), pi0)/(-24)
tR0 = -sigma*fR0+contacts(mp.mpf(0))[1]
tS0 = sigma*pi0-F+contacts(mp.mpf(0))[0]
static_checks = {'F_R_static_minus_H_derivative_over_24': fmt(fR0-Hprime/24),
                 'external_T_R_static_minus_H_derivative_over_24': fmt(tR0-THprime/24),
                 'external_T_sigma_static_minus_direct_derivative': fmt(tS0-TSprime),
                 'Pi0_plus_F_sigma': fmt(pi0+mp.diff(lambda x: F_of(1, x), sigma))}
emit('\nSTATIC ANALYTIC CHECKS OF THE INHERITED ANSATZ')
emit(json.dumps(static_checks, indent=2))
fd_rows = []
for step in ['1e-2', '1e-3', '1e-4', '1e-5', '1e-6', '1e-8']:
    h = mp.mpf(step)
    dm = sigma*h
    FH = (F_of(1+h, sigma)-F_of(1-h, sigma))/(2*h)
    TH = (T_background(1+h, sigma)-T_background(1-h, sigma))/(2*h)
    TS = (T_background(1, sigma+dm)-T_background(1, sigma-dm))/(2*dm)
    fd_rows.append({'relative_step': step, 'F_H_central': fmt(FH),
                    'F_H_error': fmt(FH-Hprime), 'T_H_central': fmt(TH),
                    'T_H_error': fmt(TH-THprime), 'T_sigma_central': fmt(TS),
                    'T_sigma_error': fmt(TS-TSprime)})
    emit('step='+step+' F_H error='+fmt(FH-Hprime)+' T_H error='+fmt(TH-THprime)+' T_sigma error='+fmt(TS-TSprime))
save_csv('step_b_static_derivative_convergence.csv', fd_rows)

# This is an identifiability illustration, not a derived physical correction.
ambiguity_rows = []
for st, q in zip(s_labels, qs):
    ambiguity_rows.append({'s': st, 'q': fmt(q),
        'unapplied_constant_cancellation_candidate': fmt(1/(12*mp.pi**2)),
        'unapplied_static_preserving_linear_candidate': fmt(q/(48*mp.pi**2)),
        'applied_correction': '0'})
save_csv('step_b_unapplied_contact_diagnostics.csv', ambiguity_rows)

latex = r'''\begin{gathered}
[v_0]=\frac12\left(\sigma-\frac R6\right),\qquad
q=s(s+3),\quad \Box e^{st}=-q e^{st},\\
\mathcal A=\frac{(\sigma-R/6)^2}{32\pi^2}
+\frac{R_{abcd}R^{abcd}-R_{ab}R^{ab}}{2880\pi^2}
+\frac{\Box R}{480\pi^2}-\frac{\Box\sigma}{96\pi^2},\\
\delta\mathcal A=a_\sigma\delta\sigma+a_R\delta R,\quad
 a_\sigma=\frac{\sigma-2}{16\pi^2}+\frac q{96\pi^2},\quad
 a_R=-\frac{\sigma-2}{96\pi^2}-\frac q{480\pi^2}-\frac1{1440\pi^2},\\
\ell_{\mathrm{inherited}}=-\frac{\sigma-2}{8\pi^2}-\frac q{48\pi^2},\quad
 f_\sigma=-\Pi_R(q),\quad
 f_{\omega,\mathrm{inherited}}=-2F+(q-2\sigma)\Pi_R(q)+\ell_{\mathrm{inherited}},\\
 f_{R,\mathrm{inherited}}=\frac{f_{\omega,\mathrm{inherited}}}{6(q-4)}\quad(q\ne4),\\
 T_{\mathrm{ext}}=-\sigma F-\tfrac12\Box F+\mathcal A,\quad
 (T_{\mathrm{ext}})_\sigma=-(\sigma-q/2)f_\sigma-F+a_\sigma,\quad
 (T_{\mathrm{ext}})_R=-(\sigma-q/2)f_R+a_R,\\
 T_{\mathrm{gap}}=-m^2F+c\Box F+\mathcal A,\quad c=3\xi-\tfrac12,\quad
 (T_{\mathrm{gap}})_\sigma=-(m^2+cq)f_\sigma+a_\sigma,\quad
 (T_{\mathrm{gap}})_R=-(m^2+cq)f_R+a_R,\\
 \delta R=6(s+4)(s\psi-A),\quad
 (A,\psi)_{\mathrm{gauge}}=(s\xi,\xi),\quad
 (A,\psi)_{\mathrm{conformal}}=(\omega,\omega),\\
 (s+4)\delta\rho_{\mathrm{ext}}+\delta T_{\mathrm{ext}}
 =\frac{sF}{2}\delta\sigma,\qquad
 \Delta\ell_{\mathrm{applied}}=0.
\end{gathered}'''
theo.save_artifact('step_b_inherited_equations_and_scope.tex', latex)
validation = {'new_contact_derived': False, 'new_contact_applied': False,
              'pure_gauge_W_s1': fmt(ward4),
              'diagnostic_W_plus_1_over_12pi2': fmt(ward4+1/(12*mp.pi**2)),
              'pure_gauge_s1_pass_at_absolute_1e_minus9': bool(abs(ward4) < mp.mpf('1e-9')),
              'independent_general_q_Ward_test_completed': False,
              'independent_stress_conservation_test_completed': False,
              'density_residuals_are_reconstruction_identities': True,
              'ward_consistent_step_b_completed': False,
              'static_checks': static_checks,
              'missing_input': 'Exact bilocal common Hadamard subtraction and conserved stress point-splitting prescription',
              'numerics': '85-digit local/discrete arithmetic; float64 continuum; empirical refinements'}
theo.save_artifact('step_b_validation_status.json', json.dumps(validation, indent=2))
emit('\nFINAL STATUS')
emit(json.dumps(validation, indent=2))
emit('All displayed numerical values above were computed by this invocation.')
emit('No independent point-splitting derivation or successful physical Ward completion is claimed.')
theo.save_artifact('step_b_execution_stdout.txt', '\n'.join(lines)+'\n')