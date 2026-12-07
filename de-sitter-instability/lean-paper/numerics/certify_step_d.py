"""Whole-boundary enclosure for the Step D analytic gamma-density model.

Run from theo-export with .venv/bin/python -IB repo/paper/lean-f16/numerics/certify_step_d.py.
Only the two candidate H centers come from the archived numerical run.
Analytic bounds, orientation and reference zero counts are in lean-f16.md.
"""

import hashlib
import json
import os
from pathlib import Path

os.environ["MPMATH_NOGMPY"] = os.environ["MPMATH_NOSAGE"] = "1"
os.environ.pop("MPMATH_SAGE", None)

from mpmath import __version__, iv
from mpmath.libmp.backend import BACKEND

if BACKEND != "python" or not __debug__:
    raise RuntimeError("Run with mpmath's pure-Python backend and assertions enabled.")

iv.dps = 55
I = iv.mpf


def atan_reciprocal(n, terms):
    """Bracket arctan(1/n) between successive partial sums."""
    partial = sum((I((-1)**j) / ((2*j+1)*n**(2*j+1)) for j in range(terms)), I(0))
    next_term = I((-1)**terms) / ((2*terms+1)*n**(2*terms+1))
    return partial + I([0, 1])*next_term


PI = 16*atan_reciprocal(5, 40) - 4*atan_reciprocal(239, 14)
PI2 = PI**2
M2, XI, LAM = I("0.1201"), I("-0.01"), I("1e-6")
KAPPA = 8 * PI * I("1e-4")
LAMBDA = I("2.980095932692044")
RUN = ("level5-two-universes__step4-mode-search__code__"
       "complex_de_sitter_mode_search_v3")
# Archived Step D report, copied unchanged from local-runs/<RUN>/ (sha256 printed below).
ARCHIVE = Path(__file__).resolve().parent / "data" / "step_d_spectrum_report.json"


def zeta3():
    """Integral-test tail after 128 terms."""
    n = 128
    partial = sum((I(1) / k**3 for k in range(1, n + 1)), I(0))
    return partial + I([(I(1) / (2*(n+1)**2)).a, (I(1) / (2*n**2)).b])


ZETA3 = zeta3()


def log_near_one(v):
    t = v - 1
    assert abs(t) < I("0.01")
    terms = 12
    poly = sum(((-1)**(j-1)*t**j / j for j in range(1, terms+1)), I(0))
    remainder = abs(t)**(terms+1) / ((terms+1)*(1-abs(t)))
    return poly + I([-1, 1])*remainder


def background(h):
    """Small algebraic mass root, its on-branch gap and derivative, and Pi(0)."""
    h2 = h**2
    a = -KAPPA / (32 * PI2)
    b = 6 * KAPPA * M2 / LAM - 4 * h2 * a
    uv = KAPPA * (I(1)/8 - I(1)/240) / PI2
    c = 4*LAMBDA - 12*h2 - 6*KAPPA*M2*(M2 + 12*XI*h2)/LAM - uv*h2**2
    discriminant = b**2 - 4*a*c
    assert discriminant > 0 and b > 0
    sigma = -2*c / (b + iv.sqrt(discriminant))
    db = -8*a*h
    dc = -24*h - 144*KAPPA*M2*XI*h/LAM - 4*uv*h**3
    d_sigma = -(db*sigma + dc) / (2*a*sigma + b)
    x = sigma/h2
    d_x = (d_sigma - 2*h*x)/h2
    nu = iv.sqrt(I("2.25") - x)
    delta = x / (I("1.5") + nu)
    assert delta > 0 and delta < I(".001")

    # After recurrence, the digamma sum is elementary minus
    # 2 sum_(k>=1) zeta(2k+1) delta^(2k). Bound zeta(2k+1) < 2.
    w = delta**2
    tail = I([0, 1]) * 4*w**2 / (1-w)
    dtail = I([0, 1]) * 8*delta*w*(2-w) / (1-w)**2
    s = (-1/delta + 1/(1-delta) + 1/(2-delta) - 1 + log_near_one(h2)
         - 2*ZETA3*w - tail)
    s_delta = (1/delta**2 + 1/(1-delta)**2 + 1/(2-delta)**2
               - 4*ZETA3*delta - dtail)
    wick = (sigma-2*h2)*s/(16*PI2)
    d_wick = ((d_sigma-4*h)*s + (sigma-2*h2)*(s_delta*d_x/(2*nu) + 2/h))/(16*PI2)
    gap = sigma - M2 - 12*XI*h2 - LAM*wick/6
    d_gap = d_sigma - 24*XI*h - LAM*d_wick/6
    p0 = -(s + (x-2)*s_delta/(2*nu))/(16*PI2)
    return sigma, x, delta, p0, gap, d_gap


def moment_cap(delta):
    """Beta-integral bounds on gamma ratios, valid for the whole spectral half-line."""
    # See the duplication/recurrence identity and beta bound in lean-f16.md.
    ratio_bound = (4/PI) * (4/iv.sqrt(PI)) * (I(4)/3)
    rational_sq = ((I("1.25")-delta)/(I(".75")-delta))**2
    assert ratio_bound < 5 and rational_sq < 3
    # rho <= 75*u^2/(16*pi^2);
    # integral u^2/[(u^2+9/4)(u^2+25/4)] du = pi/8.
    return 75 / (128*PI)


def certify(row):
    center, radius = I(row["H"]), I("1e-17")
    left, right = center - radius, center + radius
    h = I([left.a, right.b])
    left_gap = background(left)[4]
    right_gap = background(right)[4]
    sigma, x, delta, p0, _, gap_prime = background(h)
    lower_branch = row["index"] == 0
    if lower_branch:
        assert left_gap < 0 and right_gap > 0 and gap_prime > 0
    else:
        assert row["index"] == 1 and left_gap > 0 and right_gap < 0 and gap_prime < 0

    # Gamma recurrence expresses 4*pi^2*delta*B as two midpoint ratios
    # of Gamma at arguments >= 1. Each log ratio belongs to [-2*delta^2,0]
    # since 0 < trigamma(v) <= zeta(2) < 2 there. See lean-f16.md.
    atom = (1-I([0, 1])*4*delta**2) / (4*PI2*delta)
    c = 2*delta*(3-2*delta)
    p_const = p0 - atom/c
    a_sigma = (sigma-2*h**2)/(16*PI2)
    ar0 = -(sigma-2*h**2)/(96*PI2) - h**2/(1440*PI2)
    ar1 = -11*h**2/(2880*PI2)
    b0, b1 = -M2, -(3*XI-I(".5"))*h**2

    c00 = 1 + KAPPA*ar0 + KAPPA*XI*a_sigma
    c01 = KAPPA*ar1
    cp0, cp1 = LAM*(1+KAPPA*ar0)/6-KAPPA*XI*b0, LAM*KAPPA*ar1/6-KAPPA*XI*b1
    cf0, cf1 = KAPPA*(b0+LAM*a_sigma/6), KAPPA*b1
    r = (c+2*x)/(6*(c+4))
    t0, t1 = cp0+r*cf0, cp1+r*cf1
    amplitude = c00 + (cp0+cf0/6)*p_const + atom*t1
    slope = c01 + (cp1+cf1/6)*p_const
    m = c + atom*(t0-c*t1)/amplitude
    assert amplitude > 0 and c > 0 and c < I("2.25")

    # Full continuum and residual affine term relative to A (q+m)/(q+c).
    moment = moment_cap(delta)
    pi_error = 18*iv.sqrt(2)*I(25)/9*moment
    fr_error = (4 + (18+2*x)*iv.sqrt(2))*moment/6
    # |q+c| >= c for Re(z)>=0 and c < 9/2.
    auxiliary_error = LAM*(abs(p_const) + atom/c + pi_error)/6
    assert auxiliary_error < 1
    continuum = (abs(cp0)+18*abs(cp1))*pi_error + (abs(cf0)+18*abs(cf1))*fr_error
    affine = 18*abs(slope)
    if m > 0:
        assert m < c
        floor = amplitude*m/c
        reference_count = 0
    else:
        assert -m > c and -m < 9
        floor = amplitude*(9-abs(m))/(9+c)
        reference_count = 1
    assert floor > continuum + affine
    return reference_count, {
        "H": h, "sigma": sigma, "gap(left)": left_gap, "gap(right)": right_gap,
        "gap derivative": gap_prime, "atom B": atom, "c": c, "A": amplitude, "m": m,
        "J upper-bound expression": moment, "A11 displacement cap from 1": auxiliary_error,
        "continuum error cap": continuum,
        "affine error cap": affine, "total error cap": continuum + affine,
        "reference lower-bound expression": floor, "raw lower-bound expression": floor-continuum-affine,
    }


def outward_text(box, places=30):
    """Enclose the scaled endpoints by integers before formatting in base ten."""
    scale = 10**places
    scaled = box * scale
    lo, hi = int(scaled.a), int(scaled.b)
    if scaled.a < lo:
        lo -= 1
    if scaled.b > hi:
        hi += 1

    def decimal(n):
        whole, fraction = divmod(abs(n), scale)
        return f"{'-' if n < 0 else ''}{whole}.{fraction:0{places}d}"

    return f"[{decimal(lo)}, {decimal(hi)}]"


if __name__ == "__main__":
    archive_data = ARCHIVE.read_bytes()
    rows = json.loads(archive_data)["backgrounds"]
    assert [row["index"] for row in rows] == [0, 1]
    print("mpmath", __version__, "backend", BACKEND, "iv.dps", iv.dps)
    print("archive sha256", hashlib.sha256(archive_data).hexdigest())
    for row in rows:
        count, values = certify(row)
        print("branch", row["index"])
        for name, value in values.items():
            print(f"  {name} = {outward_text(value)}")
        print("  quadrature and contour interpolation errors = 0 (analytic comparison)")
        print("  root count including multiplicities =", count)
        assert count == row["numerical_zero_count"]
