import theo
import mpmath
import numpy
import scipy

# The saved scientific program is standalone. This outer adapter exists only
# to deliver its source and actual execution products to the browser UI.
STANDALONE = r'''import contextlib
import io
import json
import math
import traceback
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, root
from scipy.special import loggamma, roots_legendre

mp.mp.dps = 65
ASSETS = {}

def save(name, text):
    ASSETS[name] = text
    Path(name).write_text(text, encoding='utf-8')

def text(x):
    return mp.nstr(x, 30)

def cjson(z):
    return {'real': text(mp.re(z)), 'imag': text(mp.im(z))}

m2 = mp.mpf('0.1201')
xi = mp.mpf('-0.01')
lam = mp.mpf('1e-6')
kappa = 8*mp.pi*mp.mpf('1e-4')
Lambda = mp.mpf('2.980095932692044')
HLO, HHI = mp.mpf('0.9'), mp.mpf('1.1')

class Blocker(RuntimeError):
    pass


def F(H, sigma):
    # This real background function is never used as a complex bubble.
    nu = mp.sqrt(mp.mpf(9)/4-sigma/H**2)
    return mp.re((sigma-2*H**2)*(mp.digamma(mp.mpf('1.5')+nu)
        +mp.digamma(mp.mpf('1.5')-nu)+2*mp.euler-1+mp.log(H**2))
        /(16*mp.pi**2))

def anomaly(H, sigma):
    return (sigma-2*H**2)**2/(32*mp.pi**2)-H**4/(240*mp.pi**2)

def gap(H, sigma):
    return sigma-m2-12*xi*H**2-lam*F(H, sigma)/6

def einstein(H, sigma):
    return 4*Lambda-12*H**2-kappa*(-m2*F(H, sigma)+anomaly(H, sigma))


def algebraic_masses(H):
    # On g=0 replace F by 6(sigma-m2-12xi H^2)/lambda in E.
    # Every simultaneous solution must lie on one of these TWO quadratics'
    # roots. This also bounds sigma without an arbitrary mass cutoff.
    A = -kappa/(32*mp.pi**2)
    B = 6*kappa*m2/lam+4*kappa*H**2/(32*mp.pi**2)
    C = (4*Lambda-12*H**2-6*kappa*m2*(m2+12*xi*H**2)/lam
         -kappa*(4*H**4/(32*mp.pi**2)-H**4/(240*mp.pi**2)))
    disc = B*B-4*A*C
    if disc <= 0:
        raise Blocker('Algebraic mass branches coalesce or become complex.')
    t = -mp.mpf('0.5')*(B+mp.sqrt(disc))
    return C/t, t/A


def background_search():
    print('BACKGROUND SEARCH: H in [0.9,1.1]; physical BD sector sigma>0.')
    print('Eliminate F on the gap equation, scan both algebraic mass branches.')
    found = []
    scan_records = []
    for ngrid in (1001, 2001, 4001):
        current = []
        grid = np.linspace(float(HLO), float(HHI), ngrid)
        for j in (0, 1):
            def fun(h):
                hm = mp.mpf(h)
                sig = algebraic_masses(hm)[j]
                return float(gap(hm, sig)) if sig > 0 else np.nan
            vals = np.array([fun(h) for h in grid])
            guesses = []
            for a, b, fa, fb in zip(grid[:-1], grid[1:], vals[:-1], vals[1:]):
                if np.isfinite(fa) and np.isfinite(fb) and fa*fb < 0:
                    # Exclude false brackets through the sigma=0 singularity.
                    if algebraic_masses(mp.mpf((a+b)/2))[j] > 0:
                        guesses.append((a, b))
            # Systematic local-minimum starts also look for non-sign-changing
            # zeros. These supplement, rather than replace, the full scan.
            finite = np.isfinite(vals)
            local = [i for i in range(1, ngrid-1)
                     if finite[i-1:i+2].all()
                     and abs(vals[i]) <= min(abs(vals[i-1]), abs(vals[i+1]))]
            guesses += [(grid[i-1], grid[i+1]) for i in local]
            for a, b in guesses:
                try:
                    def fmp(h):
                        sig = algebraic_masses(h)[j]
                        if sig <= 0:
                            raise ValueError('nonpositive mass')
                        return gap(h, sig)
                    h = mp.findroot(fmp, (mp.mpf(a), mp.mpf(b)),
                                    tol=mp.mpf('1e-48'), maxsteps=100)
                    sig = algebraic_masses(h)[j]
                    if not (HLO <= h <= HHI and sig > 0):
                        continue
                    residual = max(abs(gap(h, sig)), abs(einstein(h, sig)))
                    if residual > mp.mpf('1e-38'):
                        continue
                    if not any(abs(h-h0) < mp.mpf('1e-25')
                               and abs(sig-s0) < mp.mpf('1e-20')
                               for h0, s0 in current):
                        current.append((h, sig))
                except (ValueError, ZeroDivisionError):
                    pass
            valid = vals[finite]
            scan_records.append({'grid_points': ngrid, 'algebraic_branch': j,
                'positive_mass_points': int(finite.sum()),
                'gap_min': float(valid.min()) if len(valid) else None,
                'gap_max': float(valid.max()) if len(valid) else None,
                'seed_intervals': len(guesses)})
        current.sort(key=lambda pair: pair[0])
        print('  grid', ngrid, ':', len(current), 'verified backgrounds')
        if found and (len(current) != len(found) or any(
            abs(a[0]-b[0]) > mp.mpf('1e-25') for a,b in zip(current, found))):
            raise Blocker('Background discovery changed under scan refinement.')
        found = current
    # Negative sigma is excluded: no regular de Sitter-invariant positive BD
    # scalar state is supplied there. No additional condensate saddle is assumed.
    return found, scan_records


class Spectral:
    def __init__(self, H, sigma, order=64, split=32.):
        self.H, self.sigma = H, sigma
        self.x = sigma/H**2
        if not (0 < self.x < mp.mpf(27)/16):
            raise Blocker('Background lies outside the supplied light-mass spectral representation.')
        self.nu = mp.sqrt(mp.mpf(9)/4-self.x)
        self.nuc = 2*self.nu-mp.mpf('1.5')
        self.c = (mp.mpf('1.5')-self.nuc)*(mp.mpf('1.5')+self.nuc)
        self.B = (mp.gamma(mp.mpf('1.5'))*mp.gamma(mp.mpf('1.5')-self.nu)**2
            *mp.gamma(self.nu)**2/(2*mp.pi**3*mp.gamma(3-2*self.nu)*mp.gamma(self.nuc)))
        self.F = F(H, sigma)
        self.p0 = -mp.diff(lambda mass: F(H, mass), sigma)
        nodes, weights = roots_legendre(order)
        edges = np.linspace(0, split, int(np.ceil(split))+1)
        half, mid = np.diff(edges)/2, (edges[:-1]+edges[1:])/2
        u = (mid[:,None]+half[:,None]*nodes).ravel()
        w = (half[:,None]*weights).ravel()
        v = (nodes+1)/2
        u = np.concatenate((u, split/v))
        w = np.concatenate((w, weights*split/(2*v*v)))
        n, z = float(self.nu), .5j*u
        L = (2*np.real(loggamma(.75+n+z))+2*np.real(loggamma(.75-n+z))
             +4*np.real(loggamma(.75+z))-2*np.real(loggamma(1.5+1j*u))
             -2*np.real(loggamma(1j*u))-np.log(8*np.pi**4))
        self.a = u*u+2.25
        self.wr = w*np.exp(L)
        if not np.isfinite(self.wr).all():
            raise Blocker('Nonfinite full spectral density.')
        self.p4 = self.pi(mp.mpf(4))[0]
        self.ward = (-2*self.F+(4*H**2-2*sigma)*self.p4
                     -(sigma-2*H**2)/(8*mp.pi**2))

    def pi(self, q):
        q = mp.mpc(q)
        qc = complex(q)
        # The spectral variable u stays REAL. Its real gamma density need not
        # be continued. It is the resolvent kernel in COMPLEX q that must be
        # continued, and no real-part or float projection is applied to it.
        cv = np.sum(self.wr*(-qc/(self.a*(self.a+qc))))
        dv = -np.sum(self.wr/(self.a+qc)**2)
        p = self.p0-self.B*q/(self.c*(self.c+q))+mp.mpc(complex(cv))
        dp = -self.B/(self.c+q)**2+mp.mpc(complex(dv))
        return p, dp

    def fr(self, q):
        q = mp.mpc(q)
        qc = complex(q)
        # Exact spectral divided difference (Pi(q)-Pi(4))/(q-4).
        # The independently established Ward identity makes q=4 removable;
        # no contact coefficient or bubble normalization is fitted.
        dd = (-self.B/((self.c+q)*(self.c+4))
              -mp.mpc(complex(np.sum(self.wr/((self.a+qc)*(self.a+4))))))
        ddd = (self.B/((self.c+q)**2*(self.c+4))
               +mp.mpc(complex(np.sum(self.wr/((self.a+qc)**2*(self.a+4))))))
        return ((self.p4+(q-2*self.x)*dd)/6,
                (dd+(q-2*self.x)*ddd)/6)

    def value(self, z, auxiliary=False):
        z = mp.mpc(z)
        q = z*(z+3)
        p, dp = self.pi(q)
        if auxiliary:
            return complex(1+lam*p/6), complex(lam*dp*(2*z+3)/6)
        fr, dfr = self.fr(q)
        H, sig = self.H, self.sigma
        Q = H**2*q
        aS = (sig-2*H**2)/(16*mp.pi**2)
        aR = -(sig-2*H**2)/(96*mp.pi**2)-H**2/(1440*mp.pi**2)-11*Q/(2880*mp.pi**2)
        daR = -11*H**2/(2880*mp.pi**2)
        b = -m2-(3*xi-mp.mpf('.5'))*Q
        db = -(3*xi-mp.mpf('.5'))*H**2
        # Algebraically expanded determinant. Pi*f_R terms cancel identically;
        # consequently a simple bubble pole cannot become a spurious double pole.
        C0 = 1+kappa*aR+kappa*xi*aS
        Cp = lam*(1+kappa*aR)/6-kappa*xi*b
        Cf = kappa*b+kappa*lam*aS/6
        D = C0+Cp*p+Cf*fr
        Dq = (kappa*daR+(lam*kappa*daR/6-kappa*xi*db)*p+Cp*dp
              +kappa*db*fr+Cf*dfr)
        return complex(D), complex(Dq*(2*z+3))


def contour(model, auxiliary=False, tolerance=2e-7, phase_limit=.15):
    # Positive orientation: right semicircle bottom->top, then imaginary
    # diameter top->bottom. This is EXACTLY the Re(z)>=0, |z|<=3 half-disk.
    arc = lambda t: (3*np.exp(1j*t), 3j*np.exp(1j*t))
    line = lambda y: (1j*y, 1j)
    pieces = [(arc, -np.pi/2, np.pi/2)]
    ys = np.unique(np.r_[-3., -np.geomspace(1e-9,3,40), 0.,
                         np.geomspace(1e-9,3,40), 3.])[::-1]
    pieces += [(line, float(a), float(b)) for a,b in zip(ys[:-1],ys[1:])]
    samples = {}
    def ev(z):
        key = complex(z)
        if key not in samples:
            d, dp = model.value(key, auxiliary)
            if not (np.isfinite(d.real) and np.isfinite(d.imag)) or abs(d) < 1e-10:
                raise Blocker('Contour touches or approaches a zero/singularity.')
            samples[key] = d, dp
        return samples[key]
    def refine(fun, a, b, depth=0):
        m = (a+b)/2
        za, _ = fun(a); zm, _ = fun(m); zb, _ = fun(b)
        da, dpa = ev(za); dm, dpm = ev(zm); db, dpb = ev(zb)
        angles = max(abs(np.angle(dm/da)), abs(np.angle(db/dm)))
        dz = max(abs(zm-za), abs(zb-zm))
        variation = dz*max(abs(dpa/da),abs(dpm/dm),abs(dpb/db))
        curvature = abs(dm-(da+db)/2)/max(1e-30,min(abs(da),abs(dm),abs(db)))
        if angles > phase_limit or variation > .3 or curvature > .04:
            if depth >= 35:
                raise Blocker('Adaptive winding exhausted depth near the boundary.')
            left = refine(fun,a,m,depth+1)
            right = refine(fun,m,b,depth+1)
            return left[:-1]+right
        return [za,zm,zb]
    path = []
    for fun,a,b in pieces:
        segment = refine(fun,a,b)
        path += segment if not path else segment[1:]
    path[-1] = path[0]
    ds = np.array([ev(z)[0] for z in path])
    winding = float(np.sum(np.angle(ds[1:]/ds[:-1]))/(2*np.pi))
    # Independent adaptive quadrature of D'/D, with error estimates.
    total, err = 0j, 0.
    for fun,a,b in pieces:
        def integrand(t):
            z,dz = fun(t)
            d,dp = ev(z)
            return dp/d*dz
        re,er = quad(lambda t: integrand(t).real,a,b,epsabs=tolerance/len(pieces),
                     epsrel=tolerance,limit=200)
        im,ei = quad(lambda t: integrand(t).imag,a,b,epsabs=tolerance/len(pieces),
                     epsrel=tolerance,limit=200)
        total += re+1j*im; err += er+ei
    ap = total/(2j*np.pi)
    integer = int(round(winding))
    if (abs(winding-integer)>1e-7 or abs(ap-integer)>20*tolerance
        or err/(2*np.pi)>20*tolerance):
        raise Blocker('Argument-principle integral and winding did not converge.')
    if integer < 0:
        raise Blocker('Negative winding contradicts the supplied pole inventory.')
    return {'zeros_minus_poles': integer, 'winding': winding,
            'log_derivative_integral': {'real': ap.real,'imag': ap.imag},
            'quadrature_error_estimate': err/(2*np.pi),
            'minimum_sampled_modulus': float(np.min(abs(ds))),
            'boundary_samples': len(samples)}


def polish_roots(models, expected):
    fine = models[-1]
    seeds = [complex(x,y) for x in np.r_[np.geomspace(1e-7,.1,12),np.linspace(.2,2.9,9)]
             for y in np.linspace(-2.9,2.9,15) if x*x+y*y<9]
    roots = []
    for seed in seeds:
        def fun(v):
            d = fine.value(complex(*v))[0]
            return [d.real,d.imag]
        sol = root(fun,[seed.real,seed.imag],tol=1e-11)
        z = complex(*sol.x)
        if z.real<=0 or abs(z)>=3 or abs(fine.value(z)[0])>1e-9:
            continue
        # Complex Newton uses the analytic derivative, not real sign changes.
        for unused in range(20):
            d,dp = fine.value(z)
            if abs(dp)==0:
                break
            step = d/dp; z -= step
            if abs(step)<2e-15*max(1,abs(z)):
                break
        if not any(abs(z-r)<1e-8 for r in roots):
            roots.append(z)
    roots.sort(key=lambda z:(z.real,z.imag))
    if len(roots)!=expected:
        raise Blocker('Complex polishing found %d distinct roots for count %d; multiplicities/root accounting unresolved.'
                      %(len(roots),expected))
    output=[]
    for z in roots:
        d,dp=fine.value(z)
        if abs(dp)<1e-8:
            raise Blocker('Possible multiple root needs separate multiplicity certification.')
        alternate=z
        for unused in range(12):
            da,dpa=models[-2].value(alternate)
            alternate-=da/dpa
        shift=abs(alternate-z)
        if shift>1e-10*max(abs(z),1e-6):
            raise Blocker('Root digits do not converge under spectral quadrature refinement.')
        radius=min(z.real/4,(3-abs(z))/4,1e-3)
        if radius<=0:
            raise Blocker('Root lies on the half-disk boundary.')
        phases=[]
        for theta in np.linspace(0,2*np.pi,513):
            phases.append(fine.value(z+radius*np.exp(1j*theta))[0])
        local=float(np.sum(np.angle(np.array(phases[1:])/np.array(phases[:-1])))/(2*np.pi))
        if abs(local-1)>1e-6:
            raise Blocker('Root local multiplicity check failed.')
        output.append({'s_over_H_real':format(z.real,'.16g'),
            's_over_H_imag':format(z.imag,'.16g'),
            'absolute_D_residual':abs(d),'newton_error_indicator':abs(d/dp),
            'quadrature_root_shift':shift,'local_winding':local,
            'physical_growth_rate_real':float(fine.H)*z.real,
            'physical_e_folding_time':1/(float(fine.H)*z.real),
            'scale_factor_e_folds_per_growth_e_fold':1/z.real})
    return output


def validate_reference():
    ref=Spectral(mp.mpf(1),mp.mpf('1.4397800187e-4'),96)
    zs=['0','1e-4','1e-3','1e-2','0.1','1','3']
    pis=['1832901.9708894133576','897655.33764822733011','160472.64067018339751',
         '17368.298355037226771','1700.9671283425538955','131.93717152982282301','29.310341347928696351']
    Ds=['-4.2402929531749844219271031731255','-1.5628108192668087322151069070004',
        '0.5476415778158904281110567767117','0.95732955546524534766001340160347',
        '1.0021827083091237439400374810583','1.0066657065523528783894999492622',
        '1.0068945039894261748366252915767']
    rows=[]
    for z,p0,d0 in zip(zs,pis,Ds):
        zz=mp.mpf(z); p=ref.pi(zz*(zz+3))[0]; d=ref.value(zz)[0]
        pe=abs(p-mp.mpf(p0)); de=abs(d-complex(float(d0)))
        print('REFERENCE z=',z,' |Delta Pi|=',text(pe),' |Delta D|=',de)
        if pe>mp.mpf('1e-8') or de>2e-9:
            raise Blocker('Step C real-axis regression failed.')
        rows.append({'z':z,'Pi_error':text(pe),'D_error':de})
    if abs(ref.ward)>mp.mpf('1e-8'):
        raise Blocker('Independent Ward validation failed.')
    # Complex conjugation is necessary but not by itself sufficient for analyticity.
    for z in [.2+.4j,1.1+1.3j,2+.1j]:
        d,dp=ref.value(z)
        if abs(ref.value(z.conjugate())[0]-d.conjugate())>1e-10:
            raise Blocker('Complex conjugation check failed.')
        h=1e-5
        fd=(ref.value(z+h)[0]-ref.value(z-h)[0])/(2*h)
        if abs(fd-dp)>1e-7*max(1,abs(dp)):
            raise Blocker('Complex derivative validation failed.')
    return {'real_axis':rows,'Ward_residual':cjson(ref.ward)}


def run():
    report={'status':'in_progress','backgrounds':[], 'blockers':[]}
    print('STEP D: retarded complex spectrum; corrected Step C model and contacts.')
    print('z=s_phys/H is dimensionless; q=z(z+3); Re(z)>0, |z|<=3.')
    print('For exp(s_phys t), physical growth e-folding time = 1/(H Re(z)).')
    print('The same duration in scale-factor e-folds Ht is 1/Re(z), NOT 1/(H Re(z)).')
    try:
        backgrounds, scans=background_search()
        report['background_scan']=scans
        if not backgrounds:
            raise Blocker('No verified background was discovered; completeness is not certified.')
        report['reference_validation']=validate_reference()
        for index,(H,sig) in enumerate(backgrounds):
            item={'index':index,'H':text(H),'sigma':text(sig),'sigma_over_H2':text(sig/H**2),
                  'gap_residual':text(gap(H,sig)), 'Einstein_residual':text(einstein(H,sig))}
            report['backgrounds'].append(item)
            print('\nBRANCH',index,'H=',text(H),'sigma=',text(sig))
            print(' residuals',item['gap_residual'],item['Einstein_residual'])
            try:
                models=[Spectral(H,sig,32,16.),Spectral(H,sig,64,32.),Spectral(H,sig,96,64.)]
                model=models[-1]
                if abs(model.ward)>mp.mpf('1e-8')*max(1,H**2):
                    raise Blocker('Branch Ward residual is too large.')
                poles=[-mp.mpf('1.5')+model.nuc,-mp.mpf('1.5')-model.nuc]
                item['bubble_discrete_poles_z']=[cjson(z) for z in poles]
                item['continuum_singular_set']='z=-3/2 +/- i u, u>=0; outside the closed right half-disk'
                item['Ward_removable_points_z']=['1','-4']
                item['Ward_residual']=cjson(model.ward)
                item['determinant_poles_inside']=0
                item['pole_reason']='D is linear in Pi and f_R; all supplied spectral poles are left of Re(z)=0; q=4 is Ward-removable; no A11 division.'
                if any(mp.re(p)>=0 for p in poles):
                    raise Blocker('A discrete spectral pole reaches the right half-plane.')
                counts=[]
                for k,mod in enumerate(models):
                    counts.append(contour(mod,tolerance=2e-7/(k+1),phase_limit=.18/(k+1)))
                    print('  contour refinement',k,json.dumps(counts[-1]))
                if len(set(c['zeros_minus_poles'] for c in counts))!=1:
                    raise Blocker('Count changed under spectral/contour refinement.')
                item['argument_principle_refinements']=counts
                item['numerical_zero_count']=counts[-1]['zeros_minus_poles']
                # A11 zeros are NOT determinant poles. Inventory their count
                # without eliminating the auxiliary variable or dividing by A11.
                item['A11_zero_count_diagnostic']=contour(model,auxiliary=True)
                item['roots']=polish_roots(models,item['numerical_zero_count'])
                item['status']='numerically_converged_not_rigorously_certified'
                for r in item['roots']:
                    print('  ROOT',json.dumps(r))
            except Exception as exc:
                item['status']='blocked'
                item['blocker']=str(exc)
                print('  BLOCKER:',str(exc))
        report['blockers'].append('Background scan refinement is empirical, not an interval proof excluding all tangent or narrowly separated branches, even inside [0.9,1.1].')
        report['blockers'].append('Spectral-tail, floating-point and contour error estimates are not rigorous enclosures. A formally certified stability verdict is therefore withheld; numerical counts are labeled as such.')
        report['status']='numerical_results_with_certification_blockers'
    except Exception as exc:
        report['status']='blocked'
        report['blockers'].append(str(exc))
        print('BLOCKER:',str(exc))
        traceback.print_exc()
    print('\nFINAL STATUS:',report['status'])
    for blocker in report['blockers']:
        print('CERTIFICATION BLOCKER:',blocker)
    print('No global completeness claim outside [0.9,1.1]; no stability claim from real sign changes.')
    save('step_d_spectrum_report.json',json.dumps(report,indent=2))
    terms=[]
    for b in report['backgrounds']:
        terms.append(r'H_{%d}=%s,\quad \sigma_{%d}=%s'%(b['index'],b['H'],b['index'],b['sigma']))
        for j,r in enumerate(b.get('roots',[])):
            terms.append(r'\frac{s_{%d,%d}}{H_{%d}}=%s+(%s)i,\quad |D|=%.8g'
                         %(b['index'],j,b['index'],r['s_over_H_real'],r['s_over_H_imag'],r['absolute_D_residual']))
    if terms:
        # Valid display-math content only; no prose or delimiters.
        save('step_d_numerical_backgrounds_and_roots.tex',
             '\\begin{gathered}\n'+'\\\\\n'.join(terms)+'\n\\end{gathered}')
    save('step_d_scope.txt',
         'The physical sector searched is the symmetric, sigma>0 BD saddle. '
         'Both algebraic mass roots required by the on-gap Einstein equation are scanned on H in [0.9,1.1]. '
         'Scan refinement and local-minimum starts do not prove completeness. '
         'The full gamma-density continuum is integrated on a real spectral variable with a complex resolvent; no complex response is projected to float. '
         'The retarded Laplace continuation is analytic in the right half-plane because the listed spectral singularities lie on the left. '
         'The exact Ward divided difference removes q=4 without changing any contact. '
         'Numerical argument-principle counts use the actual half-disk, independent winding and log-derivative integration, spectral and contour refinement, and root-accounting tests. '
         'They are not interval-certified counts. Root digits are numerical estimates, with refinement shifts and residuals reported. '
         'A zero on the boundary or a failed check is a blocker. No global stability verdict is claimed. '
         'Physical growth e-folding time is 1/(H Re(s/H)); its duration in scale-factor e-folds is 1/Re(s/H).')


if __name__=='__main__':
    capture=io.StringIO()
    with contextlib.redirect_stdout(capture), contextlib.redirect_stderr(capture):
        try:
            run()
        finally:
            actual_stdout=capture.getvalue()
            save('step_d_actual_stdout.txt',actual_stdout)
    print(actual_stdout,end='')
'''

theo.save_artifact('step_d_standalone.py', STANDALONE)
namespace = {'__name__': '__main__'}
try:
    exec(compile(STANDALONE, 'step_d_standalone.py', 'exec'), namespace)
finally:
    for name, content in namespace.get('ASSETS', {}).items():
        theo.save_artifact(name, content)