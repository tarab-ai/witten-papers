"""Pure mathematics (spectral geometry, Ric >= 0).
Convex-order test of three_flat.py (vertex coupling, reflected part) with the series error of the mean removed:
cbar is shifted by the difference of the means before comparing call functions with psi_n on [-1, c_*].
Reports the largest excess (must be <= 0 up to discretisation) and the smallest margin on the inner part of [-1, c_*]."""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0] or '.')
from three_points import setup
from three_flat import psi, reflected

for n in [3, 7]:
    S = setup(n, 3200); worst = -9; inner = 9; at = None
    for s in np.linspace(0.1, 1.0, 19):
        for u in np.linspace(0.1, 1.0, 19):
            if u < s or s + u <= 1.02: continue
            rf = 2 - s - u; cs = (s * s + u * u - rf * rf) / (2 * s * u)
            r, p, cb = reflected(S, s, u)
            p = np.clip(p, 0, None); p = p / p.sum()
            c = np.linspace(-1, cs, 6001); q = psi(n, c); q = q / np.trapezoid(q, c)
            shift = np.trapezoid(q * c, c) - (p * cb).sum(); x = cb + shift
            kap = np.linspace(-1, cs, 401)
            UL = np.array([(p * np.clip(x - k, 0, None)).sum() for k in kap])
            Up = np.array([np.trapezoid(q * np.clip(c - k, 0, None), c) for k in kap])
            d = UL - Up
            if d.max() > worst: worst, at = d.max(), (round(s, 2), round(u, 2), round(kap[np.argmax(d)], 3))
            m = (kap > -1 + 0.1 * (1 + cs)) & (kap < cs - 0.1 * (1 + cs))
            inner = min(inner, (-d[m]).min())
    print(f"n = {n}, K = 3200, 109 pairs (s,u): after removing the mean error, max excess {worst:.1e} at (s,u,kappa) = {at}; "
          f"smallest margin Up - UL on the inner 80% of [-1, c_*]: {inner:.2e}", flush=True)
