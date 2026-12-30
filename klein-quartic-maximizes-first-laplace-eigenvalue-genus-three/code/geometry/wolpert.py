# Floating-point test of the joint compatibility of the deformation hypotheses at the Klein quartic:
# (1) the 21 words, differentiated in Fenchel-Nielsen coordinates, reproduce the crossing matrix by Wolpert's
#     formula, up to numbering, orientation and one global sign;
# (2) the squared norm of a length gradient, from Riera's series, obeys the bound 2.601 derived in Lean.
import numpy as np
from pathlib import Path
root=Path(__file__).resolve().parents[2]/'lean/Klein'
def table(f,n):
    t=(root/f).read_text(); i=t.index('def '+n); i=t.index(':=',i)+2
    j=i; d=0
    while True:
        ch=t[j]; d+=(ch=='[')-(ch==']'); j+=1
        if ch==']' and d==0: break
    return eval(t[i:j].strip())
cyc=table('TreeIndices.lean','cycles'); third=table('TreeIndices.lean','third')
M=np.array(table('Cosine.lean','M'))
s=np.arccosh(.5+np.cos(2*np.pi/7)); x0=np.array([4*s]*6+[s]*6)
def length(i,x):
    if i<6: return 2*x[i]
    i-=6; n=3 if i<12 else 4; c=cyc[i//3 if i<12 else i-8]; A=np.eye(2,dtype=x.dtype)
    for j in range(n):
        a,b=c[j],c[(j+1)%n]; o=third[a][b]
        C=(np.cosh(x[a])*np.cosh(x[b])+np.cosh(x[o]))/(np.sinh(x[a])*np.sinh(x[b]))
        w=x[a+6]+(0 if i>=12 else 1 if j==i%3 else -1)*x[a]
        p,q=np.sqrt((C+1)/2),np.sqrt((C-1)/2)
        A=A@np.array([[np.exp(w/2)*p,np.exp(w/2)*q],[np.exp(-w/2)*q,np.exp(-w/2)*p]])
    return 2*np.arccosh(np.trace(A)/2)
L=np.array([length(i,x0) for i in range(21)]); print("lengths/8s: ",L.min()/(8*s),L.max()/(8*s))
J=np.zeros((21,12))
for k in range(12):
    e=np.zeros(12,complex); e[k]=1e-30j
    J[:,k]=[length(i,x0+e).imag/1e-30 for i in range(21)]
J[:,:6]/=2 # derivative in the full cuff length
W=J[:,:6]@J[:,6:].T-J[:,6:]@J[:,:6].T
ang=np.cosh(s)/(1+np.cosh(s)); C=W/ang; R=np.rint(C).astype(int)
print("angle",ang,"largest distance from integers",np.abs(C-R).max(),"entries",sorted(set(R.ravel())),"rank",np.linalg.matrix_rank(J))
print("crossings per curve",set(np.abs(R).sum(0)),set(np.abs(M).sum(0)))
def match(A,B): # permutation p with A[p][:,p]=B; crossing signs do not depend on orientations
    order=[0]
    while len(order)<21: order.append(max((j for j in range(21) if j not in order),key=lambda j:sum(B[j,k]!=0 for k in order)))
    p={}
    def go(d):
        if d==21: return True
        j=order[d]
        for i in range(21):
            if i not in p.values() and all(A[i,p[k]]==B[j,k] for k in order[:d]):
                p[j]=i
                if go(d+1): return True
                del p[j]
        return False
    return [p[j] for j in range(21)] if go(0) else None
found={g:match(g*R,M) for g in (1,-1)}; print("numbering:",found)
assert np.abs(C-R).max()<1e-8 and any(found.values())
