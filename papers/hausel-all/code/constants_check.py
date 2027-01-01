# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable (L2) harmonic
# forms on Hitchin's moduli spaces of Higgs bundles (Hausel's Conjecture 1, math/9805071; rank 2, odd degree, fixed determinant).
# It has nothing to do with cryptography, code-breaking or security.
#
# forms.md version 5. (A) 5.1a (c): z^m + sum_{j >= h} (eps x bounded) z^j + higher terms, h = [m/2]: flat size of the cluster of its
# zeros <= C eps^{(m+2)/2(m-h)}, exponent >= 1+1/(m+1). So sigma_P' <= C eps^{1+c} s, and no power eps^{C_2} is needed for the box.
# (B) the table of constants in 7.2 as a directed graph, for a small tree of tower types; is there a cycle? The arrows are typed in
# by hand from the table: the program tests the graph, not the reading of the text.
import numpy as np
print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: square-integrable (L2) harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's Conjecture 1). It has nothing to do with cryptography, code-breaking or security.")
rng = np.random.default_rng(5)
print("(A) sup over 400 samples of (flat size of the cluster)/eps^{(m+2)/2(m-h)}, eps = 1e-2, 1e-4, 1e-6, 1e-8; last column: exponent - 1 against 1/(m+1)")
for m in range(2, 10):
    h = m//2; ex = (m+2)/(2*(m-h)); row = []
    for eps in (1e-2, 1e-4, 1e-6, 1e-8):
        best = 0
        for _ in range(400):
            c = np.zeros(m+4, complex)                      # c[j] = coefficient of z^j, two orders above m
            c[m] = 1; c[m+1:m+4] = 0.2*(rng.normal(size=3)+1j*rng.normal(size=3))/3
            u = rng.normal(size=m+2-h)+1j*rng.normal(size=m+2-h); u /= np.abs(u).max()
            c[h:m+2] += eps*u
            z = np.roots(c[::-1]); z = np.sort(np.abs(z))[:m]
            best = max(best, z[-1]**((m+2)/2)/eps**ex)
        row.append(best)
    print("  m=%d h=%d exponent %.3f : " % (m, h, ex)+"  ".join("%.2f" % x for x in row)+"   | %.3f >= %.3f: %s" % (ex-1, 1/(m+1), ex-1 >= 1/(m+1)-1e-12))
def cycle(E):
    """a cycle of the graph (dict node -> set of nodes it depends on), or None"""
    col = {}; stack = []
    def go(v):
        col[v] = 1; stack.append(v)
        for w in sorted(E.get(v, ())):
            if col.get(w) == 1: return stack[stack.index(w):]+[w]
            if w not in col:
                r = go(w)
                if r: return r
        col[v] = 2; stack.pop(); return None
    for v in sorted(E):
        if v not in col:
            r = go(v)
            if r: return r
    return None
def graph(one_set=False, from_centres=False, box_on_eps=False):
    """types = strings of depths, e.g. '32' = tower with patterns of depth 3, 2; '' = the empty tower (start). Two pieces per depth."""
    E = {}
    def dep(a, *b): E.setdefault(a, set()).update(b)
    n = lambda c, t: c if one_set else c+"("+t+")"
    def types(t, top):
        yield t
        for f in range(top):
            for p in "ab": yield from types(t+str(f)+p, f)
    rows = ["c_z", "c_7", "c_1", "c_s", "c_a", "c_6", "c_3", "A_M", "c_d", "A", "c_+", "c'", "c_tau", "eta", "gaps"]
    for t in types("", 4):
        top = 4 if t == "" else int(t[-2])
        if t:
            par = t[:-2]; f = int(t[-2])
            dep(n("pieces", t), "Lambda_%d of the list at (%s)" % (f, par))
            if from_centres: dep(n("pieces", t), "centres_%d of the list at (%s)" % (f, par))
            dep(n("c_*", t), n("pieces", t)); dep(n("c_z", t), n("c_*", t), "A_0")
            if par and not one_set: dep(n("c_z", t), n("c_z", par))
            for a, b in zip(rows[1:], rows): dep(n(a, t), n(b, t))
            dep(n("c_tau", t), n("c_*", t))
            if par and not one_set: dep(n("c_tau", t), n("gaps", par))
            if box_on_eps: dep(n("c_tau", t), "eps_%d of the list at (%s)" % (f, par))
            dep(n("C_1", t), n("A", t))
        for f in range(top-1, -1, -1):
            L, e, x = ["%s_%d of the list at (%s)" % (w, f, t) for w in ("Lambda", "eps", "centres")]
            if t: dep(L, n("gaps", t))
            else: dep(L, "A_0")
            if f < top-1: dep(L, "centres_%d of the list at (%s)" % (f+1, t), "eps_%d of the list at (%s)" % (f+1, t))
            dep(e, L); dep(x, e, L)
            for p in "ab":
                ti = t+str(f)+p; dep(e, n("c'", ti), n("A", ti), n("c_+", ti), n("gaps", ti) if not box_on_eps else n("A", ti))
                if t: dep(n("C_1", t), e, *([n("C_1", ti)] if not one_set else []))
        if t: dep("eps, eps_tau", n("C_1", t))
    return E
print("(B) cycles in the graph of the constants")
for name, kw in (("version 4: one set of constants for all patterns", dict(one_set=True)),
                 ("types, but the pieces are made from the centres x_I", dict(from_centres=True)),
                 ("version 5, table in 7.2", {}),
                 ("version 5 with c_tau depending on eps_I of the preceding list, gaps after eps_I", dict(box_on_eps=True))):
    E = graph(**kw); c = cycle(E)
    print("  %-82s nodes %4d  cycle: %s" % (name, len(set(E) | set().union(*E.values())), "none" if c is None else " <- ".join(c[:14])))
