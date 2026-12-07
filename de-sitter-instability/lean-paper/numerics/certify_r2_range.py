"""Certify result 5.4 as the real coefficient alpha of R^2 varies.

Normalization: Delta Gamma / N = alpha * integral sqrt(-g) R^2. Thus
D_alpha = D0 + alpha*k*q*A11, k=12*kappa*H^2, q=z(z+3). Same leading
homogeneous model, subtracted BD spectrum and closed outer arc as Step D.
Run with the Step D Python environment, e.g. python -B certify_r2_range.py.
"""

import json
from fractions import Fraction

from certify_step_d import ARCHIVE, I, KAPPA, LAM, M2, PI2, XI
from certify_step_d import background, certify, iv, outward_text


def make_branch(row):
    reference_count, data = certify(row)
    h = data["H"]
    sigma, x, _, p0, _, _ = background(h)
    c = data["c"]
    atom = data["atom B"]
    p_inf = p0 - atom/c
    a_sigma = (sigma-2*h**2)/(16*PI2)
    ar0 = -a_sigma/6 - h**2/(1440*PI2)
    ar1 = -11*h**2/(2880*PI2)
    b1 = (I("0.5")-3*XI)*h**2
    cp0 = LAM*(1+KAPPA*ar0)/6 + KAPPA*XI*M2
    cp1 = LAM*KAPPA*ar1/6 - KAPPA*XI*b1
    cf0 = KAPPA*(-M2+LAM*a_sigma/6)
    cf1 = KAPPA*b1
    slope = KAPPA*ar1 + (cp1+cf1/6)*p_inf
    return dict(count=reference_count, h=h, x=x, p0=p0, c=c, atom=atom,
                p_inf=p_inf, cp0=cp0, cp1=cp1, cf0=cf0, cf1=cf1, ar0=ar0,
                a_sigma=a_sigma, ar1=ar1, slope=slope, A=data["A"], m=data["m"],
                J=data["J upper-bound expression"], k=12*KAPPA*h**2)


def exclude_nonreal_crossings(b):
    """Bound every boundary point with Im z > 0 for all alpha >= -2.

    A zero requires D0/(q*A11) real. For u=Re q, v=Im q let
    T=Re(D0*conj(A11)), V=Im(D0*conj(A11))/v. Its imaginary part
    has the sign of u*V-T. If that can vanish, exclude alpha >= -2
    by proving Re(D0/(q*A11)) > 2*k. Divide out v analytically so
    shrinking boxes up to the real endpoints still tests directions.
    """
    J = b["J"]
    sqrt2 = iv.sqrt(2)
    # Write a=t^2+9/4 for the spectral variable t. The positive measure
    # dmu=rho(t) dt/[a(a+4)] has total mass J_actual<=J.
    # Pcont=-q int (a+4)/(a+q) dmu
    # fcont=-[4 J_actual+(q-2x) int a/(a+q) dmu]/6
    # Use |a+q|>=a/sqrt(2), |q|<=18 and (a+4)/a<=25/9.
    ep = 18*sqrt2*I(25)/9*J
    ef = (4+(18+2*b["x"])*sqrt2)*J/6
    sym = I([-1, 1])
    neg = I([-1, 0])
    pi_c = neg*2*I(25)/9*J     # Im Pcont/v
    fi_c = neg*2*(1+2*b["x"]*4/9)*J/6  # Im fcont/v
    dr_error = (abs(b["cp0"])+18*abs(b["cp1"]))*ep
    dr_error += (abs(b["cf0"])+18*abs(b["cf1"]))*ef
    res = b["A"]*(b["m"]-b["c"])
    box_counts = {}
    for side in ("diameter", "arc"):
        boxes = [(Fraction(0), Fraction(3), 0)]
        accepted = 0
        while boxes:
            left, right, depth = boxes.pop()
            lo, hi = I(left.numerator)/left.denominator, I(right.numerator)/right.denominator
            t = I([lo.a, hi.b])
            if side == "diameter":
                u, v2 = -t**2, 9*t**2
            else:
                u, v2 = 2*t**2+3*t-9, (2*t+3)**2*(9-t**2)

            shifted = u+b["c"]
            den = shifted**2+v2
            if den > 0:
                # Real part and imaginary part divided by v of D0, A11.
                dr = b["A"] + res*shifted/den + b["slope"]*u + sym*dr_error
                di = -res/den+b["slope"]
                di += (b["cp0"]+b["cp1"]*u)*pi_c + b["cp1"]*sym*ep
                di += (b["cf0"]+b["cf1"]*u)*fi_c + b["cf1"]*sym*ef
                ar = 1+LAM*(b["p_inf"]+b["atom"]*shifted/den+sym*ep)/6
                ai = LAM*(-b["atom"]/den+pi_c)/6
                T, V = dr*ar+v2*di*ai, di*ar-dr*ai
                sign = u*V-T
                if sign > 0 or sign < 0:
                    accepted += 1
                    continue
                if u*T+v2*V > 2*b["k"]*(u**2+v2)*(ar**2+v2*ai**2):
                    accepted += 1
                    continue
            if depth >= 60:
                raise ArithmeticError(f"Unresolved boundary box {side} {left} {right}")
            mid = (left+right)/2
            boxes.extend(((left,mid,depth+1),(mid,right,depth+1)))
        box_counts[side] = accepted
    return box_counts


def sphere_bubbles(b, terms=8192):
    """Bound P(4), P(18) by finite subtracted Euclidean harmonic moments.

    The shared BD spectral kernel gives the same difference P(0)-P(l(l+3))
    as integrating G^2*(1-P_l) on the unit S^4. P_l is the zonal harmonic
    normalized to one at coincidence. See step2-mixed-response/outputs/
    ward-audit/bd_normalization_and_independent_transform.tex.
    For g_n=1/(n(n+3)+x), degeneracy d_n and V=8*pi^2/3, this equals
    sum_{n,j>0} d_n [P_{n+j}](P_l P_n) (g_n-g_{n+j})^2 / V.
    This difference follows from orthogonality, detailed balance of the real
    multiplication matrix and unit row sums. A hard cutoff on G leaves only
    finitely many extra edge terms O(1/n), which vanish. The difference
    series converges absolutely. Equivalently the cutoff converges in the
    weighted L^2 norm with weight 1-P_l, which removes the coincidence pole.
    """
    if terms < 18:
        raise ValueError("Tail estimate requires at least 18 terms")
    vol = 8*PI2/3
    g = [1/(n*(n+3)+b["x"]) for n in range(terms+3)]
    up = [I(n+3)/(2*n+3) for n in range(terms+2)]
    down = [I(n)/(2*n+3) for n in range(terms+3)]
    mom1, mom3 = I(0), I(0)
    for n in range(terms):
        degeneracy = (2*n+3)*(n+1)*(n+2)//6
        d1 = g[n]-g[n+1]
        d3 = g[n]-g[n+3]
        mom1 += degeneracy*up[n]*d1**2
        # P_3(Z)=(7Z^3-3Z)/4, Z P_n=up[n] P_{n+1}+down[n] P_{n-1}.
        paths = up[n+1]*down[n+2]+up[n]*down[n+1]
        if n:
            paths += down[n]*up[n-1]
        near = up[n]*(7*paths-3)/4
        far = 7*up[n]*up[n+1]*up[n+2]/4
        mom3 += degeneracy*(near*d1**2+far*d3**2)
    # All linearization coefficients are nonnegative (addition theorem),
    # with row sum 1. For n>=18 and j<=3, d_n<=n^3 and
    # |g_n-g_{n+j}|=j*(2*n+j+3)*g_n*g_{n+j}<=7/n^3.
    tail = I([0,49])/(2*(terms-1)**2)
    return b["p0"]-(mom1+tail)/vol, b["p0"]-(mom3+tail)/vol


def real_edge(b):
    p4, p18 = sphere_bubbles(b)
    f18 = (p4+(18-2*b["x"])*(p18-p4)/14)/6
    cf = b["cf0"]+18*b["cf1"]
    cp = b["cp0"]+18*b["cp1"]
    c0 = 1+KAPPA*(b["ar0"]+18*b["ar1"]+XI*b["a_sigma"])
    d18 = c0+cp*p18+cf*f18
    a18 = 1+LAM*p18/6
    assert a18 > 0
    # At q=0, D_alpha(0)=D0(0). Evaluate from the same p0,p4.
    f0 = (p4-2*b["x"]*(p4-b["p0"])/4)/6
    d0 = 1+KAPPA*(b["ar0"]+XI*b["a_sigma"])+b["cp0"]*b["p0"]+b["cf0"]*f0
    if b["count"] == 0:
        assert d0 > 0
    else:
        assert d0 < 0
    return -d18/(18*b["k"]*a18)


if __name__ == "__main__":
    thresholds = []
    for row in json.loads(ARCHIVE.read_text())["backgrounds"]:
        branch = make_branch(row)
        boxes = exclude_nonreal_crossings(branch)
        threshold = real_edge(branch)
        assert threshold > -2 and threshold < 0
        thresholds.append(threshold)
        print("branch", row["index"], "nonreal boundary cover", boxes,
              "real-edge alpha", outward_text(threshold, 12))
    # Baseline counts transfer by homotopy for alpha above both thresholds.
    # At the lower branch threshold z=3 itself is in the stated band. Below
    # it, D_alpha(3)<0<D_alpha(0), so that branch always has a positive root.
    assert thresholds[0] > thresholds[1]
    print("Joint range: alpha strictly above the lower-branch real-edge value.")

