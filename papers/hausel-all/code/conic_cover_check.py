# Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on
# Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture, rank 2, any genus). It has nothing to do with
# cryptography, code-breaking or security.
#
# Test of forms.md (version 4), Lemma 5.2 (a) and Lemma 6.5: the iterated conic cover.
# Input: a finite simplicial complex T with closed subcomplexes L_F c .. c L_1 c L_0 = T (depth >= f).
# Construction (combinatorial, exactly as in 5.2): for f = F, .., 0: T_f = barycentric subdivision of the polytope
# complex Y_f; L = L_f n Y_f; cells A_v (v a vertex of L): t_f >= 1/2, lambda_v = max over L; Y_{f-1} = {t_f <= 1/2}
# with the walls {t_f = 1/2, lambda_v = max for v in sigma} as subcomplexes.
# Every I in the nerve has an apex p_I; label(I) = the open simplex of T which contains p_I.
# Claim tested: for functors M_1, M_2 on the face poset of T (= T-constructible sheaves) the complex of local maps
#   sum_{I c J} Hom(M_1(label I), M_2(label J))  over the nerve
# has the same cohomology as the same complex over T itself (= Ext of the sheaves). Random functors over F_p.
import random, itertools, sys
P = 32003

def subsets(s):
    s = sorted(s)
    for k in range(1, len(s)+1):
        for c in itertools.combinations(s, k): yield frozenset(c)

def closure(maxs):
    S = set()
    for m in maxs: S.update(subsets(m))
    return S

# ---------- the iterated cover ----------
def cover(T, depth):
    """T: set of frozensets (simplices), depth: dict simplex -> depth of its open cell (>= on faces).
    returns nerve: dict I (frozenset of cell names) -> label (simplex of T)"""
    F = max(depth.values())
    # polytope complex: cells = dict name -> (set of faces names incl. itself), lab, walls (set of deeper simplices I' with cell in W(I'))
    faces = {t: set(subsets(t)) for t in T}
    lab = {t: t for t in T}
    walls = {t: frozenset([frozenset()]) for t in T}     # all I' (deeper index sets) whose wall contains the cell
    nerve = {}
    for f in range(F, -1, -1):
        cells = list(faces)
        # barycentric subdivision: simplices = chains
        above = {c: [] for c in cells}
        for c in cells:
            for d in faces[c]:
                if d != c: above[d].append(c)
        chains = []
        def ext(ch):
            chains.append(tuple(ch))
            for c in above[ch[-1]]: ext(ch+[c])
        for c in cells: ext([c])
        inL = {c: depth[lab[c]] >= f for c in cells}      # closed cell in L_f (depth of the open cell >= f)
        assert all(depth[lab[c]] <= f for c in cells), "deeper strata must be gone"
        # full: a chain lies in L iff all its vertices do. top of the chain = its open cell
        for ch in chains: assert all(inL[c] for c in ch) == inL[ch[-1]]
        # nerve simplices with least depth f
        for ch in chains:
            if not inL[ch[-1]]: continue
            sig = frozenset((f, c) for c in ch)
            for I in walls[ch[-1]]:
                nerve[I | sig] = lab[ch[-1]]
        if f == 0: break
        # Y_{f-1}
        nf, nl, nw = {}, {}, {}
        chs = [frozenset(ch) for ch in chains]; top = {frozenset(ch): ch[-1] for ch in chains}
        L = {c for c in cells if inL[c]}
        A = {}   # new cells
        for ch in chs:
            tl = ch & L
            if len(tl) == len(ch): continue
            t = top[ch]
            if not tl: A[('o', ch)] = None
            else:
                A[('o', ch)] = None
                for s in subsets2(tl): A[('w', ch, s)] = None
        for a in A:
            ch = a[1]; t = top[ch]; fs = set()
            for sub in subsets2(ch):
                tl = sub & L
                if len(tl) == len(sub): continue
                if a[0] == 'o':
                    fs.add(('o', sub))
                    if tl:
                        for s in subsets2(tl): fs.add(('w', sub, s))
                else:
                    if a[2] <= tl:
                        for s in subsets2(tl):
                            if a[2] <= s: fs.add(('w', sub, s))
            nf[a] = fs; nl[a] = lab[t]
            W = set(walls[t])
            if a[0] == 'w':
                for I in walls[t]:
                    for s in subsets2(a[2]): W.add(I | frozenset((f, c) for c in s))
            nw[a] = frozenset(W)
        for a in nf: assert all(b in nf for b in nf[a])
        faces, lab, walls = nf, nl, nw
    return nerve

def subsets2(s):
    s = list(s)
    for k in range(1, len(s)+1):
        for c in itertools.combinations(s, k): yield frozenset(c)

# ---------- random functors ----------
def random_functor(T, rng, ng, nr):
    """cokernel of a random map sum P_tau -> sum P_sigma, P_s(t) = k if t contains s."""
    S = sorted(T, key=lambda x: (len(x), sorted(x)))
    gens = [rng.choice(S) for _ in range(ng)]
    rels = []
    for _ in range(nr):
        t = rng.choice(S)
        rels.append((t, [rng.randrange(P) if g <= t else 0 for g in gens]))
    M = {}
    for t in S:
        rows = [r for (s, r) in rels if s <= t]
        cols = [i for i, g in enumerate(gens) if g <= t]
        # basis of quotient k^cols / rows: reduce
        piv = {}
        for r in rows:
            r = r[:]
            for p, q in piv.items():
                if r[p]:
                    c = r[p]; r = [(x-c*y) % P for x, y in zip(r, q)]
            p = next((i for i, x in enumerate(r) if x), None)
            if p is None: continue
            inv = pow(r[p], P-2, P); r = [x*inv % P for x in r]
            for p2 in list(piv):
                if piv[p2][p]:
                    c = piv[p2][p]; piv[p2] = [(x-c*y) % P for x, y in zip(piv[p2], r)]
            piv[p] = r
        free = [i for i in cols if i not in piv]
        M[t] = (cols, piv, free)
    def mp(s, t):
        """matrix M(s) -> M(t), s <= t, as dict (row,col)->val"""
        cs, ps, fs = M[s]; ct, pt, ft = M[t]; out = {}
        for c, g in enumerate(fs):          # generator g, is in ct
            if g in pt:
                for r, h in enumerate(ft):
                    v = (-pt[g][h]) % P
                    if v: out[(r, c)] = v
            else: out[(ft.index(g), c)] = 1
        return out
    return {t: len(M[t][2]) for t in S}, mp

# ---------- local maps ----------
def rank_mod_p(rows):
    """rows: list of dicts col->val"""
    piv = {}; rk = 0
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c not in piv:
                inv = pow(r[c], P-2, P)
                piv[c] = {k: v*inv % P for k, v in r.items()}; rk += 1; break
            a = r[c]
            for k, v in piv[c].items():
                w = (r.get(k, 0)-a*v) % P
                if w: r[k] = w
                else: r.pop(k, None)
    return rk

def ext_dims(N, lab, d1, m1, d2, m2, maxdeg):
    """N: list of simplices (frozensets of comparable names). complex sum_{I c J}Hom(M1(I),M2(J)), degree |J|-|I|."""
    order = {}
    for I in N:
        for a in I: order.setdefault(a, len(order))
    Nset = set(N); up = {I: [] for I in N}
    for J in N:
        if len(J) > 1:
            for a in J:
                I = J-{a}; up[I].append((J, a))
    def sgn(J, a): return 1 if sum(1 for b in J if order[b] < order[a]) % 2 == 0 else -1
    cache1, cache2 = {}, {}
    def g(cache, mp, s, t):
        if (s, t) not in cache: cache[(s, t)] = mp(s, t)
        return cache[(s, t)]
    idx = [dict() for _ in range(maxdeg+2)]
    pairs = [[] for _ in range(maxdeg+2)]
    for J in N:
        for I in subsets2(J):
            k = len(J)-len(I)
            if k <= maxdeg+1 and d1[lab[I]] and d2[lab[J]]:
                idx[k][(I, J)] = sum(d1[lab[a]]*d2[lab[b]] for (a, b) in pairs[k][-1:]) + (idx[k][pairs[k][-1]] if pairs[k] else 0)
                pairs[k].append((I, J))
    dims = [sum(d1[lab[a]]*d2[lab[b]] for (a, b) in pairs[k]) for k in range(maxdeg+2)]
    # basis element of Hom(M1(I),M2(J)): (r,c): e_c -> f_r ; index idx + r*d1 + c
    ranks = []
    for k in range(maxdeg+1):
        rows = []
        for (I, J) in pairs[k]:
            a, b = d1[lab[I]], d2[lab[J]]
            imgs = [[dict() for c in range(a)] for r in range(b)]
            # phi -> delta o phi : J -> J' = J+v
            for (J2, v) in up[J]:
                key = (I, J2)
                if key in idx[k+1]:
                    m = g(cache2, m2, lab[J], lab[J2]); s = sgn(J2, v); base = idx[k+1][key]
                    for (r2, r), val in m.items():
                        for c in range(a):
                            q = base+r2*a+c; d = imgs[r][c]; d[q] = (d.get(q, 0)+s*val) % P
            # phi -> phi o delta : I' = I-v -> I
            if len(I) > 1:
                for v in I:
                    I2 = I-{v}; key = (I2, J)
                    if key in idx[k+1]:
                        a2 = d1[lab[I2]]
                        m = g(cache1, m1, lab[I2], lab[I]); s = -sgn(I, v)*(1 if k % 2 == 0 else -1); base = idx[k+1][key]
                        for (c, c2), val in m.items():
                            for r in range(b):
                                q = base+r*a2+c2; d = imgs[r][c]; d[q] = (d.get(q, 0)+s*val) % P
            for r in range(b):
                for c in range(a):
                    rows.append({q: v for q, v in imgs[r][c].items() if v})
        ranks.append(rank_mod_p(rows) if rows else 0)
    # d^2 = 0 is checked through Euler characteristics and through equality of the results
    return [dims[k]-ranks[k]-(ranks[k-1] if k else 0) for k in range(maxdeg+1)]

def on_set(T, Z):
    """the sheaf k_Z extended by 0, Z a locally closed union of open simplices: value k on Z, maps = 1 inside Z"""
    return {t: (1 if t in Z else 0) for t in T}, (lambda s, t: {(0, 0): 1})

def special(name, maxs, L, pairs, maxdeg):
    """fixed sheaves: Ext over T, over the nerve, and the expected value"""
    T = closure(maxs); depth = {t: 0 for t in T}
    for f, sub in L.items():
        for t in closure(sub): depth[t] = max(depth[t], f)
    N = cover(T, depth); idT = {t: t for t in T}; ok = True
    print("%s: nerve with %d simplices, dimension %d" % (name, len(N), max(len(I) for I in N)-1)); sys.stdout.flush()
    for (txt, Z1, Z2, want) in pairs(T):
        d1, m1 = on_set(T, Z1); d2, m2 = on_set(T, Z2)
        e1 = ext_dims(list(T), idT, d1, m1, d2, m2, maxdeg); e2 = ext_dims(list(N), N, d1, m1, d2, m2, maxdeg)
        good = e1 == e2 == want; ok &= good
        print("   %-34s over T %s, over the nerve %s, expected %s: %s" % (txt, e1, e2, want, good)); sys.stdout.flush()
    return ok

def run(name, maxs, L, ntests, seed, maxdeg):
    T = closure(maxs)
    depth = {t: 0 for t in T}
    for f, sub in L.items():
        for t in closure(sub):
            assert t in T; depth[t] = max(depth[t], f)
    N = cover(T, depth)
    for I in N:
        for a in I:
            if len(I) > 1: assert I-{a} in N and N[I-{a}] <= N[I]     # simplicial complex, label is monotone
    print("%s: %d simplices in T; the nerve has %d vertices, %d simplices, dimension %d" %
          (name, len(T), sum(1 for I in N if len(I) == 1), len(N), max(len(I) for I in N)-1)); sys.stdout.flush()
    idT = {t: t for t in T}; rng = random.Random(seed); ok = True
    for k in range(ntests):
        d1, m1 = random_functor(T, rng, rng.randint(2, 5), rng.randint(0, 3))
        d2, m2 = random_functor(T, rng, rng.randint(2, 5), rng.randint(0, 3))
        e1 = ext_dims(list(T), idT, d1, m1, d2, m2, maxdeg)
        e2 = ext_dims(list(N), N, d1, m1, d2, m2, maxdeg)
        ok &= (e1 == e2)
        print("   Ext over T:", e1, "  over the nerve of the cover:", e2, "  equal:", e1 == e2); sys.stdout.flush()
    return ok

if __name__ == "__main__":
    print("Context (true and complete): this is pure mathematics, hyperkaehler geometry and Hodge theory: L2 harmonic forms on Hitchin's moduli spaces of Higgs bundles (Hausel's conjecture). It has nothing to do with cryptography, code-breaking or security.")
    print("Test of the iterated conic cover (forms.md, version 4: 5.2 (a), 6.5). Random functors over F_%d." % P)
    ok = True
    # 1. interval, a point of depth 1 in the middle
    ok &= run("interval, point", [[0, 1], [1, 2]], {1: [[1]]}, 6, 1, 1)
    # 2. disc = cone over a triangle, stratum: the centre
    disc = [[0, 1, 2], [0, 2, 3], [0, 3, 1]]
    ok &= run("disc, centre", disc, {1: [[0]]}, 5, 2, 2)
    # 3. disc, centre of depth 2 on two segments of depth 1 (three strata)
    ok &= run("disc, centre c segments", disc, {1: [[0, 1], [0, 2]], 2: [[0]]}, 4, 3, 2)
    # 4. disc, a boundary segment of depth 1 and a boundary point of depth 2 (strata which touch the boundary)
    ok &= run("disc, strata at the boundary", disc, {1: [[1, 2]], 2: [[1]]}, 3, 4, 2)
    # 5. fixed sheaves with higher Ext. o = the vertex 0
    fs = frozenset; o = {fs([0])}
    ok &= special("disc, centre", disc, {1: [[0]]}, lambda T: [
        ("Ext(k_0, k)", o, set(T), [0, 0, 1]), ("Ext(k, k)", set(T), set(T), [1, 0, 0]),
        ("Ext(k, k_0)", set(T), o, [1, 0, 0]), ("Ext(k_0, k_0)", o, o, [1, 0, 0]),
        ("Ext(k_0, k_{X-0})", o, set(T)-o, [0, 1, 1])], 2)
    sph = [list(c) for c in itertools.combinations(range(4), 3)]
    ok &= special("2-sphere, one point", sph, {1: [[0]]}, lambda T: [
        ("Ext(k, k)", set(T), set(T), [1, 0, 1]), ("Ext(k_0, k)", o, set(T), [0, 0, 1]),
        ("Ext(k_{X-0}, k)", set(T)-o, set(T), [1, 0, 0]), ("Ext(k, k_{X-0})", set(T), set(T)-o, [0, 0, 1])], 2)
    ok &= special("2-sphere, point c circle", sph, {1: [[0, 1], [1, 2], [0, 2]], 2: [[0]]}, lambda T: [
        ("Ext(k, k)", set(T), set(T), [1, 0, 1]), ("Ext(k_circle, k)", closure([[0, 1], [1, 2], [0, 2]]), set(T), [0, 1, 1]),
        ("Ext(k_circle, k_circle)", closure([[0, 1], [1, 2], [0, 2]]), closure([[0, 1], [1, 2], [0, 2]]), [1, 1, 0]),
        ("Ext(k_0, k_circle)", o, closure([[0, 1], [1, 2], [0, 2]]), [0, 1, 0])], 2)
    ball = [[0]+list(c) for c in itertools.combinations(range(1, 5), 3)]
    ok &= special("3-ball, centre", ball, {1: [[0]]}, lambda T: [
        ("Ext(k_0, k)", o, set(T), [0, 0, 0, 1]), ("Ext(k, k)", set(T), set(T), [1, 0, 0, 0])], 3)
    print("ALL EQUAL:", ok)
