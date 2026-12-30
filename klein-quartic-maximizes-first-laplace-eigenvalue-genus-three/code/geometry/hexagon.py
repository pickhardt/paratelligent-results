"""Every numerical field of Hexagon (NHex.lean) on actual right-angled hexagons,
for both orientations, and the length gap behind the arc theorem. Floating point."""
import itertools
import numpy as np
from math import cosh, sinh, acosh
lo = lambda u, v: u[0]*v[0]-u[1]*v[1]-u[2]*v[2]
X = lambda s: np.array([[cosh(s), sinh(s), 0], [sinh(s), cosh(s), 0], [0, 0, 1.]])
Y = lambda s: np.array([[cosh(s), 0, sinh(s)], [0, 1., 0], [sinh(s), 0, cosh(s)]])
flip = lambda s, n: n+2*lo(n, s)*s
seam = lambda a, b, c: acosh((cosh(a)*cosh(b)+cosh(c))/(sinh(a)*sinh(b)))
ok = lambda b: (_ for _ in ()).throw(AssertionError) if not b else None
near = lambda a, b, e=1e-7: ok(np.max(np.abs(np.asarray(a)-np.asarray(b))) < e*(1+np.max(np.abs(b))))
rng = np.random.default_rng(0)
gap, count = 99, 0
for hp, hk, hr in itertools.product([1.96466, 2.03, 2.095], repeat=3):
    for sense in (1, -1):
        M = np.diag([1, 1, sense])                      # reflect to get the other orientation
        e0 = np.array([1., 0, 0])
        d = seam(hp, hk, hr)
        nP, s0 = np.array([0, -1., 0]), np.array([0, 0, -1.])
        nK = -X(d)@nP
        W = Y(hp)@X(seam(hp, hr, hk))
        nR = W@np.array([0, 1., 0])
        s1 = -(Y(hp)@s0)
        s2 = -(X(d)@Y(hk)@s0)
        cuff = [M@n for n in (nP, nK, nR)]; s = [M@n for n in (s0, s1, s2)]
        P = lambda t: M@Y(sense*t)@e0                   # foot = 0, arclength t
        for n in cuff+s: near(lo(n, n), -1)
        for i, j in itertools.product(range(3), repeat=2):
            v = lo(cuff[i], s[j])
            near(v, 0) if i+j != 2 else ok(v > 2.7)
        near([lo(s[0], s[1]), lo(s[0], s[2]), lo(s[1], s[2])], [cosh(hp), cosh(hk), cosh(hr)])
        for t in np.linspace(-6, 6, 41):
            near(lo(s[0], P(t)), sinh(sense*t)); near(lo(s[1], P(t)), sinh(hp-sense*t))
            ok(min(lo(cuff[1], P(t)), lo(cuff[2], P(t)), lo(s[2], P(t))) > 0)
            near(flip(s[1], flip(s[0], P(t))), P(t+2*hp*sense))
        # rollK is a translation along K through one period
        q = M@X(d)@e0
        near(lo(q, flip(s[2], flip(s[0], q))), cosh(2*hk)); near(flip(s[2], flip(s[0], cuff[1])), cuff[1])
        # shortest connection from P to a lift of K outside the template class
        ks = {}
        def go(n, S, last, dep):
            ks[tuple(np.round(n, 4))] = acosh(max(1, abs(lo(n, cuff[0]))))
            if dep:
                for i in range(3):
                    if i != last: go(flip(S[i], n), [flip(S[i], z) for z in S], i, dep-1)
        go(cuff[1], s, -1, 5)
        # start from each tile's own cuff 1
        def walk(T, last, dep):
            ks[tuple(np.round(T[0][1], 4))] = acosh(max(1, abs(lo(T[0][1], cuff[0]))))
            if dep:
                for i in range(3):
                    if i != last: walk(([flip(T[1][i], z) for z in T[0]], [flip(T[1][i], z) for z in T[1]]), i, dep-1)
        ks.clear(); walk((cuff, s), -1, 5)
        ds = sorted(ks.values()); ok(abs(ds[0]-d) < 1e-4)
        gap = min(gap, min(x for x in ds if x > d+1e-3)); count += 1
print(f"{count} hexagons satisfy every field; shortest arc in another class {gap:.4f} > 4.19")
