import csv
import io
import json
import contextlib
import traceback
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.special import loggamma, roots_legendre

# Optional artifact capture, not a computational dependency.
try:
    import theo
except ImportError:
    theo = None


def save(name, content):
    if theo is not None:
        theo.save_artifact(name, content)
    else:
        Path(name).write_text(content, encoding='utf-8')


def save_csv(name, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    save(name, stream.getvalue())


mp.mp.dps = 85
# Complete renormalized model and conventions, per scalar at leading N:
# signature (-,+,+,+), R=12H^2; BD state; mu=1.
# S = integral sqrt(-g) [(R-2Lambda)/(16 pi G_N)
#       - (grad phi_a)^2/2 - (m2+xi R) phi_a phi_a/2
#       - lam (phi_a phi_a)^2/(24 N)].
# N real scalars; G=G_N*N is held fixed at leading N.
# The symmetric O(N) saddle is used (no scalar one-point condensate).
# sigma denotes the DIMENSIONFUL effective mass squared, not sigma/H^2.
# Zero EXTRA finite R^2 and Weyl^2 relative to corrected Step B's baseline.
# In particular keep its forced mixed sigma R counterterm and 11 Box R contact.
m2 = mp.mpf('0.1201')
xi = mp.mpf('-0.01')
lam = mp.mpf('1e-6')
G = mp.mpf('1e-4')
kappa = 8*mp.pi*G
Lambda = mp.mpf('2.980095932692044')
mu_ren = mp.mpf(1)
H_candidate = mp.mpf(1)
sigma_candidate = mp.mpf('1.4397800187e-4')
s_labels = ['0', '1e-4', '1e-3', '1e-2', '0.1', '1', '3']
s_values = [mp.mpf(x) for x in s_labels]
q_values = [s*(s+3) for s in s_values]


def fmt(x):
    return mp.nstr(x, 32)


def F_of(H, sigma):
    nu = mp.sqrt(mp.mpf(9)/4-sigma/H**2)
    C = (mp.digamma(mp.mpf(3)/2+nu)
         + mp.digamma(mp.mpf(3)/2-nu)
         + 2*mp.euler-1+mp.log(H**2/mu_ren**2))
    return mp.re((sigma-2*H**2)*C/(16*mp.pi**2))


def anomaly(H, sigma):
    return (sigma-2*H**2)**2/(32*mp.pi**2)-H**4/(240*mp.pi**2)


def gap(H, sigma):
    return sigma-m2-12*xi*H**2-lam*F_of(H, sigma)/6


def trace_on_gap(H, sigma):
    # On-gap homogeneous trace, not the external minimally coupled trace.
    return -m2*F_of(H, sigma)+anomaly(H, sigma)


def einstein(H, sigma):
    return 4*Lambda-12*H**2-kappa*trace_on_gap(H, sigma)


def lambda_on_gap(H, sigma):
    return 3*H**2+kappa*trace_on_gap(H, sigma)/4


def auxiliary_U(H, sigma):
    return 3*(sigma-m2-12*xi*H**2)**2/(2*lam)


def full_off_gap_trace(H, sigma):
    # Useful independent check against auxiliary metric variation.
    R = 12*H**2
    a = sigma-m2-xi*R
    U = 3*a*a/(2*lam)
    UR = -3*xi*a/lam
    return -sigma*F_of(H, sigma)+anomaly(H, sigma)+4*U-2*R*UR


# Historical outputs supplied inline, not newly computed values.
# Step A's literal normalization and Step B's corrected contact responses.
historical_pi = [
    '1832901.9708894133576', '897655.33764822733011',
    '160472.64067018339751', '17368.298355037226771',
    '1700.9671283425538955', '131.93717152982282301',
    '29.310341347928696351']
historical_fR = [
    '43.97940920012992038567049', '21.53871378804138906958005',
    '3.850445450215834259197748', '0.416728352439306406869457',
    '0.04068147828417900747168685', '0.002110347470863877923044831',
    '-0.001583212436655662526851336']
historical_tS = [
    '0.01688791051835085623571796', '-269.2908425231146758282539',
    '-481.5653426488389758172728', '-522.772912831994286257917',
    '-527.2856785264348321590986', '-527.736022491040693768228',
    '-527.6695275687011559456825']
historical_tR = [
    '-0.004291723359152053336352905', '0.002170041787569381715094005',
    '0.007262396697836564720003168', '0.008240457671588305895776927',
    '0.00822014890108716849409942', '0.004712772671152347716133497',
    '-0.01917417125664277156701479']


def responses(H, sigma, order=96, split=32.0):
    # Step A literal pole and full gamma-density integral. No normalization fit.
    # Its spectral variable is x=sigma/H^2. The static anchor is differentiated
    # at FIXED H and mu=1, retaining the log(H^2/mu^2) term off H=1.
    xmass = sigma/H**2
    nu = mp.sqrt(mp.mpf(9)/4-xmass)
    if not (0 < xmass < mp.mpf(27)/16):
        raise ValueError('This supplied discrete-pole representation is used only in its light-mass regime.')
    nuc = 2*nu-mp.mpf(3)/2
    mc2 = (mp.mpf(3)/2-nuc)*(mp.mpf(3)/2+nuc)
    B = (mp.gamma(mp.mpf(3)/2)*mp.gamma(mp.mpf(3)/2-nu)**2
         * mp.gamma(nu)**2
         /(2*mp.pi**3*mp.gamma(3-2*nu)*mp.gamma(nuc)))
    pi0 = -mp.diff(lambda z: F_of(H, z), sigma)
    F = F_of(H, sigma)

    # Same composite Gauss-Legendre panels and reciprocal infinite tail as A/B.
    nodes, weights0 = roots_legendre(order)
    edges = np.linspace(0, split, int(np.ceil(split))+1)
    half = np.diff(edges)/2
    mid = (edges[:-1]+edges[1:])/2
    u = (mid[:, None]+half[:, None]*nodes).ravel()
    weights = (half[:, None]*weights0).ravel()
    v = (nodes+1)/2
    u = np.concatenate([u, split/v])
    weights = np.concatenate([weights, weights0*split/(2*v*v)])
    z = 0.5j*u
    n = float(nu)
    log_rho = (2*np.real(loggamma(0.75+n+z))
               +2*np.real(loggamma(0.75-n+z))
               +4*np.real(loggamma(0.75+z))
               -2*np.real(loggamma(1.5+1j*u))
               -2*np.real(loggamma(1j*u))-np.log(8*np.pi**4))
    wr = weights*np.exp(log_rho)
    a = u*u+2.25
    qarray = np.array([float(q) for q in q_values])[:, None]
    cv = (-qarray/(a[None, :]*(a[None, :]+qarray))) @ wr
    dc = (-1/(a[None, :]+qarray)**2) @ wr
    rows = []
    for j, (s, q) in enumerate(zip(s_values, q_values)):
        Q = H**2*q
        pi = pi0-B*q/(mc2*(mc2+q))+mp.mpf(float(cv[j]))
        dpi_dQ = (-B/(mc2+q)**2+mp.mpf(float(dc[j])))/H**2
        # Corrected Step B contacts, with dimensions restored exactly as stated.
        ell = -(sigma-2*H**2)/(8*mp.pi**2)
        aS = (sigma-2*H**2)/(16*mp.pi**2)
        aR = (-(sigma-2*H**2)/(96*mp.pi**2)
              -H**2/(1440*mp.pi**2)-11*Q/(2880*mp.pi**2))
        fw = -2*F+(Q-2*sigma)*pi+ell
        if q == 4:
            # Step B analytic continuation; never divide its numerical Ward
            # residual by q-4 or replace the supplied bubble by a fitted value.
            fr = (pi+(4*H**2-2*sigma)*dpi_dQ)/6
        else:
            fr = fw/(6*(Q-4*H**2))
        ts_ext = (sigma-Q/2)*pi-F+aS
        tr_ext = -(sigma-Q/2)*fr+aR
        rows.append(dict(s=s, q=q, Q=Q, Pi=pi, Pi_prime_Q=dpi_dQ,
                         F_R=fr, F_omega=fw, aS=aS, aR=aR,
                         T_sigma_external=ts_ext, T_R_external=tr_ext,
                         continuum=mp.mpf(float(cv[j]))))
    return rows


def model_matrix(H, sigma, response):
    Q = response['Q']
    pi = response['Pi']
    fr = response['F_R']
    # On-gap trace: T=-m2 F+(3xi-1/2) Box F+A.
    # Hence delta T = b delta F + aS delta sigma + aR delta R.
    b = -m2-(3*xi-mp.mpf(1)/2)*Q
    ts = -b*pi+response['aS']
    tr = b*fr+response['aR']
    A11 = 1+lam*pi/6
    A12 = -xi-lam*fr/6
    M = mp.matrix([[A11, A12], [-kappa*ts, -1-kappa*tr]])
    # Flip the Einstein row: D=-det(M), with no s-, q-, or D(0)-division.
    # Both perturbation scales and both residual scales are H_b^2.
    D = A11*(1+kappa*tr)-kappa*A12*ts
    return M, D, ts, tr


DERIVATION = r'''MODEL-SPECIFIC STEP C

All matter quantities are per scalar. At leading N, kappa=8*pi*(G_N N).
The Lorentzian auxiliary action is Gamma_ext+integral sqrt(-g) U,
 U=3(sigma-m2-xi R)^2/(2 lambda).
Here Gamma_ext and its mixed sigma R counterterm are precisely the supplied
F-compatible corrected Step B prescription. No extra R^2 or Weyl^2 is added.
This is not the unmodified geometric H0 subtraction.

The auxiliary stationarity equation is
 g=sigma-m2-xi R-lambda F/6=0.
Metric variation at fixed auxiliary sigma gives
 Ttot=Text+4U-2R U_R-6 Box U_R,
 Text=-sigma F-(1/2)Box F+A.
Using g=0 gives the conserved on-gap trace
 Ttot=-m2 F+(3xi-1/2)Box F+A,
 A=(sigma-R/6)^2/(32*pi^2)
   +(Rabcd Rabcd-Rab Rab)/(2880*pi^2)+11 Box R/(2880*pi^2).
Thus on de Sitter Ttot=-m2 F+A_dS, rho=-Ttot/4, and
 E=4 Lambda-12 H^2-kappa Ttot=0,
 3H^2=Lambda-kappa Ttot/4.
The correction from the external trace to this interacting trace is essential.

For exp(s H t), q=s(s+3), Q=H^2 q, Box=-Q. Use physical variables
(delta sigma,delta R), not (delta sigma,omega). In Step B notation,
 delta F=-Pi delta sigma+f_R delta R,
 b=-m2-(3xi-1/2)Q,
 t_sigma=-b Pi+a_sigma, t_R=b f_R+a_R.
The two linearized equations are
 (1+lambda Pi/6)delta sigma+(-xi-lambda f_R/6)delta R=0,
 -kappa t_sigma delta sigma+(-1-kappa t_R)delta R=0.
The on-gap trace equation is an allowed row reduction of the original
auxiliary-action equations: differences are proportional to the gap equation
and its spacetime derivatives. Its use does not discard a physical constraint.

NORMALIZATION
Define A11=1+lambda Pi/6 and A12=-xi-lambda f_R/6. Choose
 D=-det(M)=A11(1+kappa t_R)-kappa A12 t_sigma.
This flips the Einstein row; dimensionless variables and residuals are both
scaled by H_b^2, so their scale factors cancel. In the decoupled gravity limit
D=1+lambda Pi/6. No division by s, q, q-4, D(0), or A11 is used to DEFINE D.
It is finite at s=0 and retains any genuine static zero. At s=1 f_R is exactly
the corrected Step B analytic continuation, with the Ward residual reported
separately. No contact or bubble normalization is fitted to force cancellation.

CONSTRAINT
For conserved on-gap stress, (s+4)delta rho+delta T=0 and
 delta R=6H(s+4)delta H. The Friedmann constraint
 6H delta H=kappa delta rho is equivalent to the trace equation for the
requested s>=0. The separate s=-4 integration mode is not in this table.
The conformal-coordinate q-4 gauge factor is absent in (delta sigma,delta R).

STATIC BRANCH CHECK
At s=0 M is the Jacobian of (g,E) with respect to (sigma,R). For A11!=0,
 sigma'(H)=-g_H/g_sigma,
 d Lambda/dH along g=0 = 6H D(0)/A11(0),
 d E/dH along g=0 = -24H D(0)/A11(0).
A regular Lambda(H) fold has D(0)=0, with usual nondegeneracy conditions.
The code compares these identities against direct high-precision derivatives
and against finite differences on independently solved neighboring gap roots.

NUMERICAL SCOPE
Historical A/B outputs embedded here are explicitly labeled historical and
are used as regression checks. The full supplied spectral density and pole
are evaluated anew; the continuum uses float64 and local arithmetic 85 digits.
Refinement differences are empirical, not certified errors. The candidate
self-consistency verdict uses 1e-11 absolute tolerances on both mass-squared
residuals, allowing for its quoted rounding. The nearby solve uses the supplied
candidate as its initial guess; no exhaustive branch count or uniqueness is
claimed. There is no determinant zero search, root finder in s, or stability
classification based on unsearched determinant zeros.
'''

EQUATIONS = r'''\begin{gathered}
\kappa=8\pi G,\quad G=G_NN=10^{-4},\quad m^2=0.1201,\quad
\xi=-0.01,\quad\lambda=10^{-6},\quad\mu=1,\\
\Lambda=2.980095932692044,\quad R=12H^2,\quad
U=\frac{3}{2\lambda}(\sigma-m^2-\xi R)^2,\\
\nu=\sqrt{\frac94-\frac{\sigma}{H^2}},\quad
F=\frac{\sigma-2H^2}{16\pi^2}
\left[\psi(\tfrac32+\nu)+\psi(\tfrac32-\nu)+2\gamma_E-1+
\log\frac{H^2}{\mu^2}\right],\\
g=\sigma-m^2-\xi R-\frac{\lambda}{6}F=0,\\
\mathcal A=\frac{(\sigma-R/6)^2}{32\pi^2}
+\frac{R_{abcd}R^{abcd}-R_{ab}R^{ab}}{2880\pi^2}
+\frac{11\Box R}{2880\pi^2},\\
T=-m^2 F+(3\xi-\tfrac12)\Box F+\mathcal A,\quad
\mathcal A_{\rm dS}=\frac{(\sigma-2H^2)^2}{32\pi^2}-\frac{H^4}{240\pi^2},\\
E=4\Lambda-12H^2-\kappa[-m^2F+\mathcal A_{\rm dS}]=0,
\quad3H^2=\Lambda-\frac{\kappa T_{\rm dS}}4,\\
Q=H^2s(s+3),\quad b=-m^2-(3\xi-\tfrac12)Q,\\
a_\sigma=\frac{\sigma-2H^2}{16\pi^2},\quad
a_R=-\frac{\sigma-2H^2}{96\pi^2}-\frac{H^2}{1440\pi^2}-\frac{11Q}{2880\pi^2},\\
f_\omega=-2F+(Q-2\sigma)\Pi-\frac{\sigma-2H^2}{8\pi^2},\quad
f_R=\frac{f_\omega}{6(Q-4H^2)}\quad(Q\ne4H^2),\\
f_R(4H^2)=\frac{\Pi(4H^2)+(4H^2-2\sigma)\partial_Q\Pi(4H^2)}6,\\
t_\sigma=-b\Pi+a_\sigma,\quad t_R=b f_R+a_R,\quad
A_{11}=1+\frac\lambda6\Pi,\quad A_{12}=-\xi-\frac\lambda6 f_R,\\
M=\begin{pmatrix}A_{11}&A_{12}\\-\kappa t_\sigma&-1-\kappa t_R\end{pmatrix},\quad
D(s)=-\det M=A_{11}(1+\kappa t_R)-\kappa A_{12}t_\sigma,\\
\left.\frac{d\Lambda}{dH}\right|_{g=0}=\frac{6H D(0)}{A_{11}(0)},\quad
\left.\frac{dE}{dH}\right|_{g=0}=-\frac{24H D(0)}{A_{11}(0)}.
\end{gathered}'''


def run():
    save('model_specific_step_c_derivation.txt', DERIVATION)
    save('model_specific_step_c_equations.tex', EQUATIONS)
    print('MODEL-SPECIFIC CONSTRAINED DE SITTER DETERMINANT')
    print('BD; signature (-,+,+,+); leading N; mu=1; corrected Step B baseline.')
    print('m2='+fmt(m2)+' xi='+fmt(xi)+' lambda='+fmt(lam))
    print('G_N N='+fmt(G)+' Lambda='+fmt(Lambda)+' kappa='+fmt(kappa))
    print('See derivation for auxiliary action, contacts, normalization, and constraints.')

    # Literal historical A/B regression, before computing the model determinant.
    historical_rows = responses(H_candidate, sigma_candidate)
    regression = []
    for j, r in enumerate(historical_rows):
        errors = [r['Pi']-mp.mpf(historical_pi[j]),
                  r['F_R']-mp.mpf(historical_fR[j]),
                  r['T_sigma_external']-mp.mpf(historical_tS[j]),
                  r['T_R_external']-mp.mpf(historical_tR[j])]
        regression.append(dict(s=s_labels[j], Pi_difference=fmt(errors[0]),
                               F_R_difference=fmt(errors[1]),
                               external_T_sigma_difference=fmt(errors[2]),
                               external_T_R_difference=fmt(errors[3])))
        if max(abs(e) for e in errors) > mp.mpf('1e-9'):
            raise ArithmeticError('Supplied A/B regression failed at s='+s_labels[j])
    save_csv('step_c_prior_output_regression.csv', regression)
    print('\nHistorical A/B regression: all absolute differences below 1e-9.')

    g0 = gap(H_candidate, sigma_candidate)
    e0 = einstein(H_candidate, sigma_candidate)
    efull0 = 4*Lambda-12-kappa*full_off_gap_trace(1, sigma_candidate)
    tolerance = mp.mpf('1e-11')
    consistent = abs(g0)<tolerance and abs(e0)<tolerance and abs(efull0)<tolerance
    print('\nQUOTED CANDIDATE: H=1, sigma='+fmt(sigma_candidate))
    print('gap residual = '+fmt(g0))
    print('reduced Einstein trace residual = '+fmt(e0))
    print('full auxiliary Einstein trace residual = '+fmt(efull0))
    print('Friedmann residual (full auxiliary) = '+fmt(-efull0/4))
    print('Lambda required by reduced trace = '+fmt(lambda_on_gap(1, sigma_candidate)))
    print('Self-consistent within stated 1e-11 rounding tolerance: '+str(consistent))

    # Solve BACKGROUND equations only. There is no search in s or D.
    # Log coordinates maintain H>0 and sigma>0.
    def background_log(u, v):
        h, mass = mp.exp(u), mp.exp(v)
        return gap(h, mass), einstein(h, mass)
    u, v = mp.findroot(background_log,
                       (mp.log(H_candidate), mp.log(sigma_candidate)),
                       tol=mp.mpf('1e-65'), maxsteps=100)
    Hb, sb = mp.exp(u), mp.exp(v)
    if abs(Hb-1)>mp.mpf('0.05'):
        raise ArithmeticError('Background solve did not return a nearby branch.')
    print('\nNEARBY BACKGROUND AT THE SPECIFIED LAMBDA')
    print('H = '+fmt(Hb)+'; sigma = '+fmt(sb)+'; sigma/H^2 = '+fmt(sb/Hb**2))
    print('Delta H = '+fmt(Hb-1)+'; Delta sigma = '+fmt(sb-sigma_candidate))
    print('gap residual = '+fmt(gap(Hb, sb)))
    print('Einstein trace residual = '+fmt(einstein(Hb, sb)))
    efull = 4*Lambda-12*Hb**2-kappa*full_off_gap_trace(Hb, sb)
    print('full auxiliary Einstein residual = '+fmt(efull))
    print('Friedmann residual = '+fmt(-efull/4))
    if max(abs(gap(Hb, sb)), abs(efull))>mp.mpf('1e-55'):
        raise ArithmeticError('Background residual check failed.')

    background_rows = []
    for name, h, mass in [('quoted_candidate', H_candidate, sigma_candidate),
                          ('nearby_solved_branch', Hb, sb)]:
        background_rows.append(dict(background=name, H=fmt(h), sigma=fmt(mass),
            F=fmt(F_of(h, mass)), trace_on_gap=fmt(trace_on_gap(h, mass)),
            gap_residual=fmt(gap(h, mass)),
            reduced_Einstein_residual=fmt(einstein(h, mass)),
            full_Einstein_residual=fmt(4*Lambda-12*h*h-kappa*full_off_gap_trace(h, mass))))
    save_csv('step_c_backgrounds.csv', background_rows)

    branches = [('nearby_solved_branch', Hb, sb)]
    if consistent:
        branches.insert(0, ('quoted_H1_rounding_consistent', H_candidate, sigma_candidate))
    else:
        print('No physical determinant is assigned to the inconsistent H=1 candidate.')

    determinant_rows, static_rows, refinement_rows, finite_difference_rows = [], [], [], []
    for name, h, mass in branches:
        rr = responses(h, mass, 96)
        rr48 = responses(h, mass, 48)
        print('\nDETERMINANT: '+name)
        print('Normalization D=-det M; D -> 1+lambda Pi/6 as G -> 0.')
        print('s          D(s)                              |D96-D48|')
        for j, r in enumerate(rr):
            M, D, ts, tr = model_matrix(h, mass, r)
            _, D48, _, _ = model_matrix(h, mass, rr48[j])
            indicator = abs(D-D48)
            print(s_labels[j].ljust(11)+fmt(D).ljust(36)+mp.nstr(indicator, 8))
            determinant_rows.append(dict(background=name, s=s_labels[j],
                H=fmt(h), sigma=fmt(mass), Q=fmt(r['Q']), Pi=fmt(r['Pi']),
                F_R=fmt(r['F_R']), model_T_sigma=fmt(ts), model_T_R=fmt(tr),
                M11=fmt(M[0, 0]), M12=fmt(M[0, 1]),
                M21=fmt(M[1, 0]), M22=fmt(M[1, 1]), D=fmt(D),
                quadrature_refinement_indicator=fmt(indicator)))
            refinement_rows.append(dict(background=name, s=s_labels[j],
                Pi96_minus_Pi48=fmt(r['Pi']-rr48[j]['Pi']),
                F_R96_minus_F_R48=fmt(r['F_R']-rr48[j]['F_R']),
                D96_minus_D48=fmt(D-D48)))
        ward = rr[5]['F_omega']
        print('s=1 external spectral Ward residual = '+fmt(ward))
        if abs(ward)>mp.mpf('1e-8')*max(1, h*h):
            raise ArithmeticError('Spectral gauge Ward check failed.')

        M0, D0, ts0, tr0 = model_matrix(h, mass, rr[0])
        A11 = M0[0, 0]
        gs = mp.diff(lambda z: gap(h, z), mass)
        gh = mp.diff(lambda z: gap(z, mass), h)
        sigma_prime = -gh/gs
        ls = mp.diff(lambda z: lambda_on_gap(h, z), mass)
        lh = mp.diff(lambda z: lambda_on_gap(z, mass), h)
        slope_direct = lh+ls*sigma_prime
        slope_D = 6*h*D0/A11
        es = mp.diff(lambda z: einstein(h, z), mass)
        eh = mp.diff(lambda z: einstein(z, mass), h)
        Eprime_direct = eh+es*sigma_prime
        errors = [A11-gs,
                  M0[0, 1]-gh/(24*h),
                  M0[1, 0]-es,
                  M0[1, 1]-eh/(24*h),
                  slope_D-slope_direct,
                  -24*h*D0/A11-Eprime_direct]
        print('STATIC CHECK: direct dLambda/dH = '+fmt(slope_direct))
        print('STATIC CHECK: 6H D(0)/A11 = '+fmt(slope_D))
        print('STATIC CHECK: maximum Jacobian/slope discrepancy = '+fmt(max(map(abs, errors))))
        if max(map(abs, errors))>mp.mpf('1e-55'):
            raise ArithmeticError('Static Jacobian or slope identity failed.')
        static_rows.append(dict(background=name, D0=fmt(D0), A11=fmt(A11),
            sigma_prime=fmt(sigma_prime), direct_Lambda_slope=fmt(slope_direct),
            determinant_Lambda_slope=fmt(slope_D),
            slope_difference=fmt(slope_D-slope_direct),
            max_Jacobian_and_slope_discrepancy=fmt(max(map(abs, errors)))))
        for step_text in ['1e-4', '1e-6', '1e-8']:
            dh = h*mp.mpf(step_text)
            masses = []
            for sign in [-1, 1]:
                hn = h+sign*dh
                initial = mass+sign*dh*sigma_prime
                root = mp.findroot(lambda z: gap(hn, mp.exp(z)), mp.log(initial),
                                   tol=mp.mpf('1e-65'), maxsteps=100)
                masses.append(mp.exp(root))
            fd = (lambda_on_gap(h+dh, masses[1])
                  -lambda_on_gap(h-dh, masses[0]))/(2*dh)
            print('gap-branch finite difference step '+step_text+': slope='+fmt(fd)
                  +'; error='+fmt(fd-slope_direct))
            finite_difference_rows.append(dict(background=name, relative_H_step=step_text,
                branch_Lambda_slope=fmt(fd), error=fmt(fd-slope_direct),
                lower_gap_residual=fmt(gap(h-dh, masses[0])),
                upper_gap_residual=fmt(gap(h+dh, masses[1]))))

    save_csv('step_c_constrained_determinant.csv', determinant_rows)
    save_csv('step_c_determinant_refinement.csv', refinement_rows)
    save_csv('step_c_static_branch_slope.csv', static_rows)
    save_csv('step_c_gap_branch_finite_differences.csv', finite_difference_rows)
    status = dict(candidate_consistent_with_rounding=bool(consistent),
        candidate_absolute_tolerance='1e-11', nearby_background_found=True,
        exhaustive_background_branch_count=False, determinant_zero_search=False,
        scheme='Corrected supplied-F-compatible Step B; zero extra R2/Weyl2',
        determinant_normalization='D=-det M; equal perturbation/residual scales H_b^2',
        continuum_precision='float64; empirical order-48/order-96 comparison',
        local_precision_digits=mp.mp.dps)
    save('step_c_validation.json', json.dumps(status, indent=2))
    print('\nCompleted requested determinant samples and static slope checks.')
    print('No determinant zero/root search; no exhaustive background branch count.')
    print('Continuum refinement indicators are not certified error bounds.')


captured = io.StringIO()
try:
    with contextlib.redirect_stdout(captured):
        run()
except Exception:
    traceback.print_exc(file=captured)
    raise
finally:
    actual_stdout = captured.getvalue()
    print(actual_stdout, end='')
    save('step_c_actual_execution_stdout.txt', actual_stdout)