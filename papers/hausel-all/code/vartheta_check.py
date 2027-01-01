# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, math/9805071). It has nothing to do with cryptography, code-breaking or security.
"""Test of the derivative of the holonomy of an eigenline (paper, Section "Averaged holonomies", part (a)).
Along a closed curve: E = C^2 with a unitary connection d + A, phi a trace free matrix function, L_+ = ker(phi - lam).
Data (A + s A1, phi + s psi).  Claim: d/ds of the phase of the holonomy of L_+ (compression of the connection) is the
integral of  -i p (A1 + nabla B) p,  B = beta - beta^*,  beta = -(phi-lam)^+ (psi - dlam) on L_+,  and
|p (nabla B) p| <= C |S| |beta|,  |beta| <= |psi - dlam| / 2|lam|."""
import numpy as np
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, math/9805071). It has nothing to do with cryptography, code-breaking or security.")
rng = np.random.default_rng(1)
n = 4096; al = np.arange(n) / n; h = 1.0 / n
def fourier(k=3):
    c = rng.normal(size=(2 * k + 1, 2, 2)) + 1j * rng.normal(size=(2 * k + 1, 2, 2))
    e = np.exp(2j * np.pi * np.outer(al, np.arange(-k, k + 1)))
    m = np.einsum('aj,jkl->akl', e, c) / (2 * k + 1)
    return m - 0.5 * np.trace(m, axis1=1, axis2=2)[:, None, None] * np.eye(2)
dag = lambda m: np.conj(np.swapaxes(m, -1, -2))
def der(m):                                   # spectral derivative along the circle
    k = np.fft.fftfreq(n, d=h)
    return np.fft.ifft(np.fft.fft(m, axis=0) * (2j * np.pi * k)[:, None, None], axis=0)
def eig(phi, ref=None):                       # continuous branch of lam and the projection to L_+
    q = 0.5 * np.einsum('akl,alk->a', phi, phi); lam = np.sqrt(q + 0j)
    for j in range(1, n):
        if abs(lam[j] - lam[j - 1]) > abs(lam[j] + lam[j - 1]): lam[j] = -lam[j]
    assert abs(lam[0] - lam[-1]) < abs(lam[0] + lam[-1]), "double cover not trivial"
    if ref is not None and abs(lam[0] - ref) > abs(lam[0] + ref): lam = -lam
    w = phi + lam[:, None, None] * np.eye(2)  # image of phi + lam = L_+
    u = np.where(np.linalg.norm(w[:, :, 0], axis=1)[:, None] > np.linalg.norm(w[:, :, 1], axis=1)[:, None], w[:, :, 0], w[:, :, 1])
    u = u / np.linalg.norm(u, axis=1)[:, None]
    return lam, u
def phase(A, phi, ref):                       # - log of the holonomy of the compressed connection / i
    lam, u = eig(phi, ref); Am = 0.5 * (A + np.roll(A, -1, axis=0))
    X = -h * Am; T = np.eye(2) + X + X @ X / 2 + X @ X @ X / 6
    z = np.einsum('ak,akl,al->a', np.conj(np.roll(u, -1, axis=0)), T, u)
    return np.angle(np.prod(z / abs(z)))
worst = 0; ratio = 0
for trial in range(6):
    s0 = np.diag([1.0, -1.0]) * 2.0
    phi = s0 + 1.0 * fourier(); A = fourier(); A = A - dag(A); A1 = fourier(); A1 = A1 - dag(A1); psi = fourier()
    lam, u = eig(phi); ref = lam[0]
    dl = 0.5 * np.einsum('akl,alk->a', phi, psi) / lam
    p = np.einsum('ak,al->akl', u, np.conj(u)); one = np.eye(2)
    M = phi - lam[:, None, None] * one
    beta = -np.linalg.pinv(M, rcond=1e-8) @ (psi - dl[:, None, None] * one) @ p
    beta = (one - p) @ beta @ p
    B = beta - dag(beta)
    nab = lambda m: der(m) + A @ m - m @ A
    dens = np.einsum('ak,akl,al->a', np.conj(u), A1 + nab(B), u)
    pred = np.sum(-dens * h / 1j).real
    e = 1e-4
    num = (phase(A + e * A1, phi + e * psi, ref) - phase(A - e * A1, phi - e * psi, ref)) / (2 * e)
    S = np.linalg.norm((one - p) @ nab(p) @ p, axis=(1, 2)); bn = np.linalg.norm(beta, axis=(1, 2))
    t = abs(np.einsum('ak,akl,al->a', np.conj(u), nab(B), u))
    ratio = max(ratio, np.max(t / (S * bn + 1e-12)))
    b2 = np.max(bn * 2 * abs(lam) / np.linalg.norm(psi - dl[:, None, None] * one, axis=(1, 2)))
    worst = max(worst, abs(pred - num))
    print(f"trial {trial}: formula {pred:+.8f}  finite difference {num:+.8f}  max |beta| 2|lam|/|psi-dlam| = {b2:.4f} (claim <= 1)")
print(f"largest difference {worst:.1e};  max |p(nabla B)p| / (|S||beta|) = {ratio:.4f} (claim <= 2)")
print("dimension 2n = 2(N - delta) against dim H^1(normalization)^-:")
for g in range(2, 7):
    N = 3 * g - 3; print(f"  genus {g}: trivial cover {2*(N-(2*g-3))} = {2*g};  connected cover {2*(N-(2*g-2))} = {2*(2*g-1)-2*g}")
