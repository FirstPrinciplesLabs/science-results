"""Local sign check for the upper Step D root at zero additional R^2 coupling.

Uses the same on-shell background, static subtraction and Ward value as the
paper. Only positivity and the continuum threshold enter the spectral bound.
Run with the theo-export Python environment and with assertions enabled.
"""

import json
import sys
from pathlib import Path

NUMERICS = Path(__file__).resolve().parent
sys.path.insert(0, str(NUMERICS))
from certify_step_d import (
    ARCHIVE, I, KAPPA, LAM, M2, PI2, XI, ZETA3, background, certify, outward_text,
)


def atom_weight(delta):
    # 4 pi^2 delta B is a product of two midpoint gamma ratios. Minus their
    # logarithm is the sum of triangular averages of trigamma, each of
    # mass delta^2, centered at 1+delta and 3/2-delta. Taylor expand
    # about 1 and 3/2. The endpoint sums of trigamma and the signed sum
    # of its first derivative are 2 pi^2/3 - 4 and 12 zeta(3) - 16.
    # |psi'''(v)| <= 6 zeta(4) < 8 for v >= 1. With both displacements
    # at most 2 delta this bounds the total remainder by 32 delta^4.
    log_ratio = -(2*PI2/3-4)*delta**2 - (12*ZETA3-16)*delta**3
    log_ratio += I([-32, 32])*delta**4
    assert I(-1) < log_ratio and log_ratio < 0
    # Taylor remainder of exp(L) for L < 0 is between 0 and L^2/2.
    ratio = 1 + log_ratio + I([0, 1])*log_ratio**2/2
    return ratio/(4*PI2*delta)


def compare_legacy_contact():
    """Compare the old Schur complement and 6 D0/A11 at H=1, on gap."""
    from sympy import Rational, cancel, symbols

    q, s, p, f, xi, lam, k, a = symbols("q sigma P F xi lambda kappa a")
    # s denotes sigma here, and a = 1/(16 pi^2). Use the gap and Ward
    # identities to express the mass parameter and the common bubble at 4.
    mass2 = s-12*xi-lam*f/6
    p4 = -f/(s-2)-a
    v = q-4
    a11 = 1+lam*p/6
    response = (q-2*s)*p-2*f-2*a*(s-2)
    # In nonminimal_growth_bracket.py r0 = -d_H F at fixed sigma.
    # Differentiating H^2 times the dimensionless Wick square, including
    # its log H^2 term, gives r0 = -2F-2 sigma P(0)-2a(sigma-2).
    contact0 = 2*s*f+2*a*s**2-Rational(116, 15)*a
    contact1 = -((2*s-4)**2*p4/2+contact0)/4
    chi = (2*s-q)**2*p/2+contact0+contact1*q-lam*response**2/(12*a11)
    chi += (-6*xi*v*response+18*xi**2*v**2*p)/a11-6*xi*f*v
    legacy = 6+k*chi/v

    f_r = (p4+(q-2*s)*(p-p4)/v)/6
    a_sigma = (s-2)*a
    a_r = -a_sigma/6-a/90-11*q*a/180
    b = -mass2-(3*xi-Rational(1, 2))*q
    d0 = a11*(1+k*(b*f_r+a_r))+k*(xi+lam*f_r/6)*(-b*p+a_sigma)
    assert cancel(legacy-6*d0/a11-6*k*11*q*a/180) == 0
    print("H = 1: legacy - 6 D0/A11 = 6 kappa * 11 q/(2880 pi^2)")


def main():
    compare_legacy_contact()
    upper = json.loads(ARCHIVE.read_text())["backgrounds"][1]
    count, data = certify(upper)
    assert upper["index"] == 1 and count == 1
    h = data["H"]
    sigma, x, delta, p0, _, _ = background(h)
    wick = 6*(sigma-M2-12*XI*h**2)/LAM
    p4 = (2*wick+(sigma-2*h**2)/(8*PI2))/(4*h**2-2*sigma)
    atom = atom_weight(delta)
    c = data["c"]
    heavy0 = p0-atom/c
    drop = heavy0-(p4-atom/(4+c))
    assert drop > 0
    threshold = I("2.25")
    for z_text, sign in [("0.00040409469848", -1), ("0.00040409469851", 1)]:
        z = I(z_text)
        q = z*(z+3)
        assert q > 0 and q < 4
        # For a >= 9/4, 1 <= (a+4)/(a+q) <= (9/4+4)/(9/4+q).
        # The heavy decrement from 0 to q is (q/4) * drop times an
        # average of this ratio against the positive subtracted measure.
        ratio = I([1, ((threshold+4)/(threshold+q)).b])
        p = atom/(q+c)+heavy0-q*drop*ratio/4
        f_r = (p4+(q-2*x)*(p-p4)/(q-4))/6
        a_sigma = (sigma-2*h**2)/(16*PI2)
        a_r = -a_sigma/6-h**2/(1440*PI2)-11*h**2*q/(2880*PI2)
        b = -M2-(3*XI-I(".5"))*h**2*q
        d = (1+LAM*p/6)*(1+KAPPA*(b*f_r+a_r))
        d += KAPPA*(XI+LAM*f_r/6)*(-b*p+a_sigma)
        print(f"z = {z_text}   D0 = {outward_text(d, 18)}")
        assert sign*d > 0


if __name__ == "__main__":
    main()
