# Context (true and complete): this is pure mathematics, hyperkaehler geometry: square-integrable (L2) harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, math/9805071). It has nothing to do with cryptography, code-breaking or security.
# a5_order.py: the order of the constants of metric.md 12.0 and forms.md 5.2, 6.4, 7.2 as a directed graph (a -> b: b is chosen after a and depends on a). A cycle = a circle.
# Like r11_fifth.py (C) of the referee, but (1) with the FIRST cover (proof of Theorem F, forms.md section 8), whose centres are the starting points x^0 of the towers;
# (2) with the centres x_I as nodes of their own: they are barycentres of the triangulation T_f, which is chosen after eps_f and mu_f.
# The arrows are typed in by hand from the texts: the program checks the graph, not the reading. Four orders are compared.
print("Context (true and complete): pure mathematics, Hitchin's L2 metric (Hausel's conjecture); nothing to do with cryptography, code-breaking or security.")
def cycle(E):
    col, path = {}, []
    def go(v):
        col[v] = 1; path.append(v)
        for w in E.get(v, []):
            if col.get(w) == 1: return path[path.index(w):] + [w]
            if w not in col:
                r = go(w)
                if r: return r
        col[v] = 2; path.pop()
    for v in list(E):
        if v not in col:
            r = go(v)
            if r: return r
CH = ["c_z", "c_7", "c_1", "c_s", "c_y", "c_6", "c_3", "A", "A'", "eta,gaps"]
def graph(pieces_start, pieces_step, F=3):
    # a type = the sequence of the depths f of its steps (one type for each depth: enough for the order); list at a type of last depth g: f = g-1, .., 0; first list: f = F-1, .., 0
    E = {}; add = lambda a, b: E.setdefault(a, []).append(b)
    def lst(tau):
        L = "list(%s)" % (tau,)
        for f in range((tau[-1] if tau else F) - 1, -1, -1):
            new = tau + (f,); mode = pieces_step if tau else pieces_start
            c = ["%s%s" % (x, new) for x in CH]; Y, eps, pts, pc = ["%s_%d %s" % (x, f, L) for x in ("c_*(L n Y)", "eps,mu", "T, centres x_I", "pieces")]
            if tau: add("eta,gaps%s" % (tau,), Y)
            for a, b in zip(c, c[1:]): add(a, b)
            for x in ("c_z", "c_y", "A", "A'"): add("A_0", x + str(new))
            add(Y, eps); add("A'%s" % (new,), eps); add(eps, pts)                 # sigma <= eps s/2A' in 5.1a; mu_f < g_f(eps_f); x_I = barycentres of T_f
            if mode == "cover": add(Y, pc)                                      # the pieces cover the compact set L_f n Y_f
            else: add(pts, pc)                                                  # the pieces (or the points x^0) are found from the centres
            add(pc, "c_z%s" % (new,))                                           # c_z small against the distance from the deeper patterns
            if f: add(pts, "c_*(L n Y)_%d %s" % (f - 1, L))
            add(eps, "R%s" % (tau,)); add("A'%s" % (tau,) if tau else "A_0", "R%s" % (tau,)); add("R%s" % (new,), "R%s" % (tau,)); add("A'%s" % (new,), "R%s" % (new,))
            add("R%s" % (tau,), "eps(last)"); lst(new)
    lst(()); return E
for name, a, b in (("x^0 = points of the first list, later pieces from the centres  ", "centres", "centres"),
                   ("x^0 = points of the first list, later pieces cover L_f n Y_f   ", "centres", "cover"),
                   ("x^0 in pieces which cover L_f n Y_f, later pieces from centres ", "cover", "centres"),
                   ("all pieces, piece_0 too, cover L_f n Y_f (version 5.4)          ", "cover", "cover")):
    E = graph(a, b); c = cycle(E)
    print("%s nodes %4d  cycle: %s" % (name, len(set(E) | {w for v in E.values() for w in v}), " -> ".join(c) if c else "none"))
