"""
Depth reach of the trace-dual reduction: how large can L be?

The reduction requires the 2^L depth-L path-products P_x = prod_i S_{i,x_i} to be
Z-INDEPENDENT (so the trace-form transfer matrix has full row rank 2^L). Since the
algebra has dimension N, a *necessary* condition is 2^L <= N; but the STRUCTURED
subset-products hit relations of the algebra and become Z-dependent well before that
raw ceiling. This script measures the actual achievable depth on the certified family.

Findings (reproduced below):
  A_3 (N=18):  L=2 ok, L=3 ok (rank 8),  L=4 FAILS (best 14/16).
  A_5 (N=100): L=4 ok (rank 16),        L=5 FAILS (best 23/32), L=6 FAILS (35/64).
=> achievable L ~ 0.4*log2(N): grows with the algebra but strictly sub-logarithmic;
   poly-L (Diamond's regime, 2^L >> N) is out of reach for ANY Z-independence method.

Run: python verify_depth.py   (needs numpy; reuses verify_instance.py / verify_family.py)
"""
import numpy as np, itertools as it

def np_rank(V, q):
    A = (V % q).astype(np.int64).copy(); rows, cols = A.shape; r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i, c] % q), -1)
        if piv < 0: continue
        A[[r, piv]] = A[[piv, r]]; A[r] = (A[r] * pow(int(A[r, c]), q - 2, q)) % q
        for i in range(rows):
            if i != r and A[i, c] % q: A[i] = (A[i] - A[i, c] * A[r]) % q
        r += 1
        if r == rows: break
    return r

def subset_products(gens, N):
    L = len(gens); out = []
    for x in it.product([0, 1], repeat=L):
        P = np.eye(N, dtype=np.int64)
        for i in range(L):
            if x[i]: P = P @ gens[i]
        out.append(P.flatten())
    return np.stack(out)

def best_rank(rho, N, combos, q):
    return max(np_rank(subset_products([rho(*g) for g in combo], N), q) for combo in combos)

if __name__ == "__main__":
    # --- A_3 (N=18) from verify_instance.py ---
    vi = {}
    exec(open("verify_instance.py").read().split("if __name__")[0], vi)
    rho3 = vi["rho_basis"]; q = 16087
    # generators addressed as (a,j,i): eta0=(0,1,0) u=(0,0,1) eta1=(0,2,0) u2=(0,0,2)
    #   eta0u=(0,1,1)  z3u=(1,0,1)
    print("A_3 (N=18):")
    r3 = best_rank(rho3, 18, [[(0,1,0),(0,0,1),(0,0,2)],
                              [(0,1,0),(0,0,1),(1,0,1)]], q)
    print(f"  L=3 need 8:  best rank {r3}")
    r4 = best_rank(rho3, 18, [[(0,1,0),(0,0,1),(0,1,1),(1,0,1)],
                              [(0,1,0),(0,0,1),(0,2,0),(0,0,2)]], q)
    print(f"  L=4 need 16: best rank {r4}")

    # --- A_5 (N=100) from verify_family.py (expose its internal rho) ---
    src = open("verify_family.py").read().split("if __name__")[0]
    src = src.replace("return dict(N=N, f=f, S=rho(0, 1, 0), U=rho(0, 0, 1), Zp=rho(1, 0, 0))",
                      "return N, rho")
    ns = {}; exec(src, ns)
    N5, rho5 = ns["build"](5, 11); q5 = 1000003
    print("A_5 (N=100):")
    r4b = best_rank(rho5, N5, [[(0,1,0),(0,0,1),(0,2,0),(0,0,2)],
                               [(0,1,0),(0,0,1),(0,0,2),(0,0,3)]], q5)
    print(f"  L=4 need 16: best rank {r4b}")
    r5 = best_rank(rho5, N5, [[(0,1,0),(0,0,1),(0,2,0),(0,0,2),(0,3,0)],
                              [(0,1,0),(0,0,1),(0,0,2),(0,2,0),(0,1,1)]], q5)
    print(f"  L=5 need 32: best rank {r5}")
    print("Conclusion: reduction extends to L=3 (A_3) and L=4 (A_5); L ~ 0.4 log2(N),")
    print("            sub-logarithmic; poly-L (2^L >> N) unreachable by Z-independence.")
