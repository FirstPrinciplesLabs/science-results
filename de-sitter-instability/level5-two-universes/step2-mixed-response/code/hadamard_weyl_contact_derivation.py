import csv
import io
import json
import contextlib
import numpy as np
import mpmath as mp
import sympy as sp
from scipy.special import loggamma, roots_legendre
import theo

# All research inputs below come from the inline attachments.
# No numerical Ward residual is used to choose any contact coefficient.
mp.mp.dps = 85
sigma = mp.mpf('1.4397800187e-4')
s_text = ['0', '1e-4', '1e-3', '1e-2', '0.1', '1', '3']
ss = [mp.mpf(x) for x in s_text]
qs = [s*(s+3) for s in ss]
cR = 1/(288*mp.pi**2)


def save_csv(name, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    theo.save_artifact(name, stream.getvalue())


def text(x):
    return mp.nstr(x, 25)


def F_of(H, m2):
    nu = mp.sqrt(mp.mpf(9)/4-m2/H**2)
    C = (mp.digamma(mp.mpf(3)/2+nu)+mp.digamma(mp.mpf(3)/2-nu)
         +2*mp.euler-1+mp.log(H**2))
    return (m2-2*H**2)*C/(16*mp.pi**2)


def anomaly_background(H, m2):
    return (m2-2*H**2)**2/(32*mp.pi**2)-H**4/(240*mp.pi**2)


def T_of(H, m2):
    return -m2*F_of(H, m2)+anomaly_background(H, m2)


F = F_of(mp.mpf(1), sigma)
Pi0 = -mp.diff(lambda x: F_of(mp.mpf(1), x), sigma)
nu = mp.sqrt(mp.mpf(9)/4-sigma)
nuc = 2*nu-mp.mpf(3)/2
mc2 = (mp.mpf(3)/2-nuc)*(mp.mpf(3)/2+nuc)
B = (mp.gamma(mp.mpf(3)/2)*mp.gamma(mp.mpf(3)/2-nu)**2*mp.gamma(nu)**2
     /(2*mp.pi**3*mp.gamma(3-2*nu)*mp.gamma(nuc)))


def density(u):
    z = 0.5j*u
    n = float(nu)
    L = (2*np.real(loggamma(0.75+n+z))
         +2*np.real(loggamma(0.75-n+z))
         +4*np.real(loggamma(0.75+z))
         -2*np.real(loggamma(1.5+1j*u))
         -2*np.real(loggamma(1j*u))-np.log(8*np.pi**4))
    return np.exp(L)


def spectral_grid(order, split):
    x, w = roots_legendre(order)
    edges = np.linspace(0, split, int(np.ceil(split))+1)
    half = np.diff(edges)/2
    mid = (edges[:-1]+edges[1:])/2
    u = (mid[:, None]+half[:, None]*x).ravel()
    weights = (half[:, None]*w).ravel()
    v = (x+1)/2
    u = np.concatenate([u, split/v])
    weights = np.concatenate([weights, w*split/(2*v*v)])
    return u*u+2.25, weights*density(u)


def continuum(qvalues, order, split):
    a, wr = spectral_grid(order, split)
    q = np.asarray([float(x) for x in qvalues])[:, None]
    values = (-q/(a[None, :]*(a[None, :]+q))) @ wr
    derivatives = (-1/(a[None, :]+q)**2) @ wr
    return values, derivatives


def bubble(q, continuum_value):
    return Pi0-B*q/(mc2*(mc2+q))+mp.mpf(float(continuum_value))


def contacts(q):
    # F-compatible prescription, derived in the note, not fitted.
    ell = -(sigma-2)/(8*mp.pi**2)
    a_sigma = (sigma-2)/(16*mp.pi**2)
    a_R = (-(sigma-2)/(96*mp.pi**2)-1/(1440*mp.pi**2)
           -11*q/(2880*mp.pi**2))
    return ell, a_sigma, a_R


derivation = r'''HADAMARD CONTACT AUDIT AND F-COMPATIBLE COMPLETION

Scope and conventions
---------------------
Signature (-+++), P=-Box+sigma, R=12 H^2, Box exp(st)=-H^2 s(s+3) exp(st). The numerical trace is the external minimally coupled mass trace, T=-sigma F-(1/2)Box F+A. It is not an interacting on-gap trace. The scalar-source Ward identity is div T=-(F/2)d sigma. H=mu=1 in the numerical tables.

There is a substantive scheme mismatch in the supplied inputs. An unmodified geometric Hadamard subtraction and the supplied F are not the same Wick square. The following explicitly identifies the difference instead of postulating a new freely tunable contact. If 'common Hadamard subtraction' is intended to forbid this smooth finite difference, then there is NO solution simultaneously using that subtraction and the supplied F. The table is the completion compatible with the supplied F, under ordinary local covariant, analytic, engineering-dimension-two Wick renormalization. It does not claim that an unspecified bilocal subtraction has been independently identified.

1. Point splitting fixes the finite curvature difference
-------------------------------------------------------
Let d be Synge's half squared geodesic distance and use
  H0(x,x')=(8 pi^2)^(-1)[U/d+V log(mu^2 d/2)], U=Delta^(1/2),
  [v0]=(sigma-R/6)/2.
This logarithm convention is stated explicitly; constant changes of it multiply sigma-R/6 and are fixed by matching the supplied F.

On de Sitter use a short spacelike geodesic of length l and epsilon=sin^2(H l/2). The BD hypergeometric two-point function has the local expansion
  G=H^2/(16 pi^2 epsilon)
    +(sigma-2H^2)/(16 pi^2)
      [log epsilon+psi(3/2+nu)+psi(3/2-nu)+2 gamma_E-1]+o(1).
The U/d subtraction has U=1+H^2 l^2/4+O(l^4). Consequently
  H^2/(16 pi^2 epsilon)=1/(4 pi^2 l^2)+H^2/(48 pi^2)+O(l^2),
  U/(8 pi^2 d)=1/(4 pi^2 l^2)+H^2/(16 pi^2)+O(l^2).
Their finite difference is -H^2/(24 pi^2)=-R/(288 pi^2).
The logarithmic difference is log(H^2/mu^2), giving exactly the digamma bracket in the attachment. Thus
  F_H0=F_supplied-R/(288 pi^2).
This is a finite contribution from U/d and the relation between invariant separation and geodesic length, NOT from [v0] alone. The supplied F fixes the smooth redefinition
  F=F_H0+c R, c=1/(288 pi^2).
No value of the numerical spectral bubble has entered this calculation. In the usual dimension-two ambiguity alpha sigma+beta R, matching F for all H and sigma fixes both coefficients relative to H0; a different logarithm convention is absorbed in that same comparison. Without locality/scaling restrictions an arbitrary 'finite smooth subtraction' is not determined by its values on de Sitter: this completion does not permit such unrestricted extensions.

2. Independent local Weyl calculation
-------------------------------------
The same geometric coefficient follows locally without de Sitter spectroscopy. In conformally flat Euclidean coordinates take omega(0)=d omega(0)=0 and Hessian omega=k delta. Then R=-24k, R_nn=-6k. Along a coordinate separation r,
  l=r+k r^3/6+O(r^5), U=1-k r^2/2+O(r^3).
The conformally transported massless Green function has finite term -k/(8 pi^2); H0 has -5k/(24 pi^2). Their difference k/(12 pi^2)=-R/(288 pi^2) is the geometric conformal cocycle coefficient. Covariance and dimensionality extend it to arbitrary smooth conformal factors.

For g'=exp(2 omega)g, introduce the conjugated source
  sigma_hat=exp(2 omega)sigma'+Box omega+(grad omega)^2,
  Q_hat=sigma_hat-R/6.
For correspondingly transported states, the finite point-splitting transformation is
  F_H0[g',sigma']=exp(-2 omega){F_H0[g,sigma_hat]
                              -omega Q_hat/(8 pi^2)}
                     +c{exp(-2 omega)R-R'}.
The logarithmic piece is generated by [v0]: the change of log d is 2 omega. The curvature piece is generated by the preceding U/d finite difference. Adding cR cancels the latter exactly. Thus for the supplied F the finite identity is
  F[g',sigma']=exp(-2 omega){F[g,sigma_hat]-omega Q_hat/(8 pi^2)}.
For finite omega the source-dependent F[g,sigma_hat] is a full nonlocal functional, not a linear bubble. The bubble enters only its first variation.

At fixed sigma, delta sigma_hat=2 sigma omega+Box omega. Therefore
  f_omega=-2F+(q-2 sigma)Pi(q)-(sigma-2)/(8 pi^2).
The inherited -q/(48 pi^2) belonged to F_H0, while the supplied F already includes cR. The correction relative to the inherited ansatz is +q/(48 pi^2), derived here from cR and its Weyl transformation, not from W(1). The constant-H check is preserved because this correction vanishes at q=0.

3. Stress contact is not optional
---------------------------------
Use delta Gamma/delta sigma=-sqrt(-g) F/2 and delta Gamma/delta omega=sqrt(-g) T. The same Wick redefinition requires
  Delta Gamma=-(c/2) integral sqrt(-g) sigma R.
Its trace is Delta T=-c sigma R+3c Box sigma. This is a mixed source-curvature counterterm forced by F, not an additional R^2 or Weyl^2 coupling. Both of those extra couplings remain zero relative to the supplied baseline prescription. In the trace representation T=-sigma F-(1/2)Box F+A this requires
  Delta A=3c Box sigma+(c/2)Box R.
The supplied baseline anomaly therefore becomes
  A=(sigma-R/6)^2/(32 pi^2)
    +(R_abcd R^abcd-R_ab R^ab)/(2880 pi^2)
    +11 Box R/(2880 pi^2).
In particular its Box sigma term vanishes. Leaving that term unchanged after correcting f_omega violates mixed functional-derivative symmetry.

On the de Sitter background the anomaly itself is unchanged; only derivative contacts change. Its coefficients are
  a_sigma=(sigma-2)/(16 pi^2),
  a_R=-(sigma-2)/(96 pi^2)-1/(1440 pi^2)-11q/(2880 pi^2).
The universal Euler part and the static trace anomaly are unchanged. The Box R coefficient is scheme-dependent and has been tracked explicitly. If one additionally insists that the old Box R coefficient be retained, that is a different finite R^2 prescription and cannot simultaneously be described as zero additional R^2 relative to this baseline.

Mixed reciprocity holds for every q:
  T_sigma=-1/2(f_omega+4F)
         =(sigma-q/2)Pi-F+a_sigma,
  a_sigma+ell/2=0.
All quantities here have the right dimensions before H=1: [F]=[sigma]=[R]=2, [T]=4, [Pi]=0, [q H^2]=2. Restore q as H^2 s(s+3), 2 as 2H^2, and the constant term in a_R as H^2/(1440 pi^2).

4. Pure-gauge identity and its limitations
-----------------------------------------
For a homogeneous conformal perturbation delta R=6(q-4)omega. Only s=1 among the requested modes is conformal pure gauge. Covariance of the BD two-point function under this de Sitter coordinate change, including its point-splitting subtraction, gives the exact bubble Ward sum rule
  (4-2 sigma)Pi(4)=2F+(sigma-2)/(8 pi^2).
This is an analytic position-space Ward identity, not a new evaluation of the gamma-density integral. The code independently tests the supplied full spectral integral against it. Substitution gives the explicit algebraic cancellation
  -2F+(4-2 sigma)Pi(4)-(sigma-2)/(8 pi^2)=0.
The symbolic verification is conditional on this stated, independently motivated Ward sum rule; it is not advertised as symbolic integration of the spectral density. At s=1, F_R is the curvature susceptibility defined by analytic continuation in q, not a ratio of two observable nonzero perturbations:
  F_R(4)=[Pi(4)+(4-2 sigma)Pi'(4)]/6.
The code uses this continuation only for the completed prescription, and reports the spectral Ward residual separately.

For arbitrary s, a pure time diffeomorphism has lapse A=s xi and spatial perturbation psi=xi, so delta R=6(s+4)(s psi-A)=0. A general conformal mode is physical, not pure gauge. The code tests general-q mixed reciprocity, the source Ward reconstruction, and these geometric statements. Density and pressure are reconstructed from the trace; their conservation residuals are arithmetic checks, NOT an independent point-split tensor-kernel calculation. No independent all-component stress-kernel validation is claimed. Transverse-traceless contacts are not determined by this homogeneous trace calculation.

Execution and numerical qualifications
--------------------------------------
The script evaluates the literal supplied discrete pole and entire gamma-function continuum. Local/discrete arithmetic is 85 digits; continuum arithmetic is float64. Refinement differences are empirical indicators, not rigorous error bounds. It prints and captures new stdout only when run. There is no determinant calculation, root search, fitted contact, or invented dataset.
'''

latex = r'''\begin{gathered}
H_0=\frac{1}{8\pi^2}\left(\frac{U}{d}+V\log\frac{\mu^2d}{2}\right),\quad
[v_0]=\frac12\left(\sigma-\frac R6\right),\quad c=\frac{1}{288\pi^2},\\
F_{H_0}=F-cR,\qquad
\widehat\sigma=e^{2\omega}\sigma'+\Box\omega+(\nabla\omega)^2,\quad
\widehat Q=\widehat\sigma-\frac R6,\\
F[g',\sigma']=e^{-2\omega}\left(F[g,\widehat\sigma]-\frac{\omega\widehat Q}{8\pi^2}\right),\\
q=s(s+3),\quad f_\sigma=-\Pi(q),\quad
\ell=-\frac{\sigma-2}{8\pi^2},\quad
f_\omega=-2F+(q-2\sigma)\Pi(q)+\ell,\\
\Delta\Gamma=-\frac c2\int\sqrt{-g}\,\sigma R,\quad
\Delta T=-c\sigma R+3c\Box\sigma,\quad
\Delta\mathcal A=3c\Box\sigma+\frac c2\Box R,\\
\mathcal A=\frac{(\sigma-R/6)^2}{32\pi^2}
+\frac{R_{abcd}R^{abcd}-R_{ab}R^{ab}}{2880\pi^2}
+\frac{11\Box R}{2880\pi^2},\\
a_\sigma=\frac{\sigma-2}{16\pi^2},\quad
 a_R=-\frac{\sigma-2}{96\pi^2}-\frac{1}{1440\pi^2}-\frac{11q}{2880\pi^2},\\
T_\sigma=(\sigma-q/2)\Pi-F+a_\sigma=-\tfrac12(f_\omega+4F),\\
f_R=\frac{f_\omega}{6(q-4)}\ (q\ne4),\quad
T_R=-(\sigma-q/2)f_R+a_R,\\
(4-2\sigma)\Pi(4)=2F+\frac{\sigma-2}{8\pi^2}
\ \Longrightarrow\ -2F+(4-2\sigma)\Pi(4)-\frac{\sigma-2}{8\pi^2}=0,\\
f_R(4)=\frac{\Pi(4)+(4-2\sigma)\Pi'(4)}6,\quad
\delta R=6(s+4)(s\psi-A),\quad
(s+4)\delta\rho+\delta T=\frac{sF}{2}\delta\sigma.
\end{gathered}'''


def run():
    print('DE SITTER HADAMARD CONTACT: POINT-SPLITTING AND SCHEME AUDIT')
    print('H=mu=1; BD; sigma='+text(sigma))
    print('Prescription: supplied-F-compatible completion; not unmodified H0.')
    print('The finite R shift is derived from U/d, not from a bubble residual.')
    print('F='+text(F)+'; Pi(0)='+text(Pi0))
    print('No determinant or root search. No fitted normalization.')
    theo.save_artifact('hadamard_contact_derivation.txt', derivation)
    theo.save_artifact('hadamard_completed_response.tex', latex)

    # Explicit local point-splitting calculation, with curvature determined
    # geometrically, before looking at any spectral Ward residual.
    l, H = sp.symbols('l H', positive=True)
    singular_G = H**2/(16*sp.pi**2*sp.sin(H*l/2)**2)
    singular_H = (1+H**2*l**2/4)/(4*sp.pi**2*l**2)
    finite_difference = sp.limit(singular_G-singular_H, l, 0)
    assert sp.simplify(finite_difference+12*H**2/(288*sp.pi**2)) == 0
    k = sp.symbols('k')
    conformal_difference = sp.simplify(-k/(8*sp.pi**2)+5*k/(24*sp.pi**2))
    assert sp.simplify(conformal_difference-(-(-24*k)/(288*sp.pi**2))) == 0
    print('\nPoint-splitting finite difference: '+str(finite_difference))
    print('Independent conformal-coordinate difference: '+str(conformal_difference))

    m, q, f, p = sp.symbols('sigma q F Pi')
    ell = -(m-2)/(8*sp.pi**2)
    aS = (m-2)/(16*sp.pi**2)
    fw = -2*f+(q-2*m)*p+ell
    ts = (m-q/2)*p-f+aS
    reciprocity = sp.simplify(ts+(fw+4*f)/2)
    p4 = (2*f+(m-2)/(8*sp.pi**2))/(4-2*m)
    gauge_identity = sp.simplify(fw.subs({q: 4, p: p4}))
    assert reciprocity == 0 and gauge_identity == 0
    print('Symbolic mixed reciprocity, general q: '+str(reciprocity))
    print('Symbolic s=1 cancellation using analytic Ward sum rule: '+str(gauge_identity))
    symbolic_latex = (r'\begin{gathered}'
                      +r'\lim_{l\to0}(G_{\rm pole}-H_{\rm pole})='
                      +sp.latex(finite_difference)+r',\\'
                      +r'T_\sigma+\tfrac12(f_\omega+4F)='+sp.latex(reciprocity)+r',\\'
                      +r'\left.f_\omega(4)\right|_{(4-2\sigma)\Pi(4)=2F+(\sigma-2)/(8\pi^2)}='
                      +sp.latex(gauge_identity)+r'\end{gathered}')
    theo.save_artifact('hadamard_symbolic_checks.tex', symbolic_latex)

    settings = [(12, 32.), (24, 32.), (48, 32.), (96, 32.),
                (96, 16.), (96, 64.), (96, 128.)]
    results = {setting: continuum(qs, *setting) for setting in settings}
    cv, dc = results[(96, 32.)]
    conv_rows = []
    print('\nFULL INFINITE-INTERVAL SPECTRAL CONVERGENCE')
    for setting in settings:
        values, derivatives = results[setting]
        print('order=%d split=%g max|Delta continuum|=%.5e max|Delta derivative|=%.5e'
              % (setting[0], setting[1], np.max(np.abs(values-cv)),
                 np.max(np.abs(derivatives-dc))))
        for j, st in enumerate(s_text):
            conv_rows.append({'order': setting[0], 'split': setting[1], 's': st,
                              'continuum': repr(float(values[j])),
                              'continuum_derivative': repr(float(derivatives[j])),
                              'difference': repr(float(values[j]-cv[j])),
                              'derivative_difference': repr(float(derivatives[j]-dc[j]))})
    save_csv('hadamard_spectral_convergence.csv', conv_rows)

    Pis = [bubble(q0, cv[j]) for j, q0 in enumerate(qs)]
    dPis = [-B/(mc2+q0)**2+mp.mpf(float(dc[j])) for j, q0 in enumerate(qs)]
    ward = -2*F+(4-2*sigma)*Pis[5]+contacts(mp.mpf(4))[0]
    ward_unc = max(abs(float(results[z][0][5]-cv[5])) for z in settings)*(4-2*float(sigma))
    print('\nINDEPENDENT NUMERICAL SPECTRAL WARD TEST')
    print('(4-2 sigma)Pi(4)-2F-(sigma-2)/(8 pi^2) = '+text(ward))
    print('Empirical continuum-propagated refinement indicator = %.5e' % ward_unc)
    print('This residual was not used to choose any coefficient.')

    rows = []
    print('\nCOMPLETED EXTERNAL TRACE RESPONSES')
    print('s      F_R|sigma                   T_sigma                       T_R')
    for j, (st, s, q0, pi, dpi) in enumerate(zip(s_text, ss, qs, Pis, dPis)):
        local, a_sigma, a_R = contacts(q0)
        fW = -2*F+(q0-2*sigma)*pi+local
        if q0 == 4:
            fR = (pi+(4-2*sigma)*dpi)/6
            status = 'analytic continuation; pure-gauge mode has delta R=0'
        else:
            fR = fW/(6*(q0-4))
            status = 'curvature response'
        tS = (sigma-q0/2)*pi-F+a_sigma
        tR = -(sigma-q0/2)*fR+a_R
        tW = -(sigma-q0/2)*fW+6*(q0-4)*a_R
        mixed = tS+(fW+4*F)/2
        rhoS = (s*F/2-tS)/(s+4)
        pS = (tS+rhoS)/3
        rhoW = -tW/(s+4)
        pW = (tW+rhoW)/3
        energyS = s*rhoS+3*(rhoS+pS)-s*F/2
        energyW = s*rhoW+3*(rhoW+pW)
        gauge_R = 6*(s+4)*(s-s)
        indicator = max(abs(float(results[z][0][j]-cv[j])) for z in settings if z[0] >= 24)
        rows.append({'s': st, 'q': text(q0), 'Pi': text(pi), 'Pi_prime_q': text(dpi),
                     'continuum': repr(float(cv[j])), 'ell': text(local),
                     'delta_ell_from_inherited': text(q0/(48*mp.pi**2)),
                     'a_sigma': text(a_sigma), 'a_R': text(a_R),
                     'delta_a_sigma_from_inherited': text(-q0/(96*mp.pi**2)),
                     'delta_a_R_from_inherited': text(-q0/(576*mp.pi**2)),
                     'F_sigma': text(-pi), 'F_omega': text(fW),
                     'F_R_fixed_sigma': text(fR), 'T_sigma': text(tS), 'T_R': text(tR),
                     'T_omega': text(tW), 'mixed_reciprocity_residual': text(mixed),
                     'rho_sigma_reconstructed': text(rhoS), 'p_sigma_reconstructed': text(pS),
                     'rho_omega_reconstructed': text(rhoW), 'p_omega_reconstructed': text(pW),
                     'source_energy_reconstruction_residual': text(energyS),
                     'metric_energy_reconstruction_residual': text(energyW),
                     'pure_time_diffeomorphism_delta_R': text(gauge_R),
                     'continuum_refinement_indicator': repr(indicator), 'status': status})
        print(st.ljust(7)+text(fR).ljust(30)+text(tS).ljust(30)+text(tR))
        print('  mixed Ward='+text(mixed)+'; reconstructed energy residuals='
              +text(energyS)+', '+text(energyW))
    save_csv('hadamard_completed_step_b.csv', rows)

    FH = mp.diff(lambda h: F_of(h, sigma), mp.mpf(1))
    TH = mp.diff(lambda h: T_of(h, sigma), mp.mpf(1))
    TS = mp.diff(lambda x: T_of(mp.mpf(1), x), sigma)
    static = {'F_R_minus_F_H_over_24': text(mp.mpf(rows[0]['F_R_fixed_sigma'])-FH/24),
              'T_R_minus_T_H_over_24': text(mp.mpf(rows[0]['T_R'])-TH/24),
              'T_sigma_minus_direct_derivative': text(mp.mpf(rows[0]['T_sigma'])-TS)}
    # Above comparisons include decimal table formatting; report full-precision checks too.
    fR0 = (-2*F-2*sigma*Pi0+contacts(mp.mpf(0))[0])/(-24)
    tR0 = -sigma*fR0+contacts(mp.mpf(0))[2]
    tS0 = sigma*Pi0-F+contacts(mp.mpf(0))[1]
    static_exact = {'F_R_minus_F_H_over_24': text(fR0-FH/24),
                    'T_R_minus_T_H_over_24': text(tR0-TH/24),
                    'T_sigma_minus_direct_derivative': text(tS0-TS)}
    print('\nSTATIC H AND MASS DERIVATIVE CHECKS (unrounded arithmetic)')
    print(json.dumps(static_exact, indent=2))
    fdrows = []
    for hs in ['1e-2', '1e-3', '1e-4', '1e-5', '1e-6', '1e-8']:
        h = mp.mpf(hs)
        dm = sigma*h
        fh = (F_of(1+h, sigma)-F_of(1-h, sigma))/(2*h)
        th = (T_of(1+h, sigma)-T_of(1-h, sigma))/(2*h)
        ts = (T_of(1, sigma+dm)-T_of(1, sigma-dm))/(2*dm)
        fdrows.append({'relative_step': hs, 'F_H_error': text(fh-FH),
                       'T_H_error': text(th-TH), 'T_sigma_error': text(ts-TS)})
        print('step='+hs+' F_H error='+text(fh-FH)+' T_H error='+text(th-TH)
              +' T_sigma error='+text(ts-TS))
    save_csv('hadamard_static_derivative_convergence.csv', fdrows)

    # Test the removable value by a divided difference with the independently
    # established Ward subtraction; do not divide a nonzero floating residual.
    near = []
    print('\nq=4 CURVATURE CONTINUATION CHECK')
    a, wr = spectral_grid(96, 32.)
    for eps_text in ['1e-2', '1e-3', '1e-4', '1e-5', '1e-6']:
        e = mp.mpf(eps_text)
        for sign in [-1, 1]:
            d = sign*e
            # Exact divided difference of the full subtracted spectral bubble.
            pdiff = (-B/((mc2+4+d)*(mc2+4))
                     -mp.mpf(float(np.sum(wr/((a+4+float(d))*(a+4))))))
            fRnear = (Pis[5]+(4+d-2*sigma)*pdiff)/6
            error = fRnear-(Pis[5]+(4-2*sigma)*dPis[5])/6
            near.append({'delta_q': text(d), 'F_R_ward_subtracted': text(fRnear),
                         'difference_from_limit': text(error)})
        print('|delta q|='+eps_text+' max difference='+text(max(abs(mp.mpf(z['difference_from_limit'])) for z in near[-2:])))
    save_csv('hadamard_s1_continuation.csv', near)

    status = {'completion': 'F-compatible local covariant prescription',
              'unmodified_H0_matches_supplied_F': False,
              'forced_F_shift': 'R/(288*pi^2)',
              'forced_action_shift': '-integral sqrt(-g) sigma R/(576*pi^2)',
              'extra_R_squared_or_Weyl_squared_added': False,
              'contact_fitted_to_spectral_residual': False,
              'symbolic_mixed_reciprocity_general_q': True,
              'symbolic_gauge_cancellation_using_analytic_Ward_sum_rule': True,
              'spectral_Ward_residual': text(ward),
              'spectral_Ward_absolute_1e_minus9_pass': bool(abs(ward)<mp.mpf('1e-9')),
              'static_checks': static_exact,
              'independent_tensor_kernel_conservation_test': False,
              'energy_checks_are_reconstruction_identities': True,
              's1_curvature_response': 'analytic continuation, not direct response of a pure gauge',
              'numerical_precision': '85-digit local/pole; float64 full continuum; empirical convergence',
              'strict_unmodified_common_Hadamard_interpretation': 'incompatible with supplied F by -R/(288*pi^2)'}
    print('\nVALIDATION AND SCOPE')
    print(json.dumps(status, indent=2))
    theo.save_artifact('hadamard_contact_validation.json', json.dumps(status, indent=2))
    print('\nAll numbers in this stdout were evaluated by this invocation.')
    print('Read hadamard_contact_derivation.txt for the precise scheme qualification.')


# Capture actual execution output, including any failure, without presenting
# the supplied historical stdout as a new calculation.
captured = io.StringIO()
try:
    with contextlib.redirect_stdout(captured):
        run()
except Exception:
    import traceback
    with contextlib.redirect_stdout(captured):
        traceback.print_exc(file=captured)
    raise
finally:
    actual_stdout = captured.getvalue()
    print(actual_stdout, end='')
    theo.save_artifact('hadamard_contact_execution_stdout.txt', actual_stdout)