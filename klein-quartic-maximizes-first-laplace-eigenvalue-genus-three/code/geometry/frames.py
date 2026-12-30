# Floating-point test: glue four pairs of pants with random lengths and twists, then compare each
# circuit's holonomy length with the word formula used by the comparison.
import itertools
import numpy as np
rng=np.random.default_rng(1)
lo=lambda u,v:u[0]*v[0]-u[1]*v[1]-u[2]*v[2]
cr=lambda u,v:np.array([u[1]*v[2]-u[2]*v[1],u[0]*v[2]-u[2]*v[0],-(u[0]*v[1]-u[1]*v[0])])
def roll(n,a):
    f=lambda v:np.cosh(a)*v+(np.cosh(a)-1)*lo(v,n)*n+np.sinh(a)*cr(n,v)
    return np.array([f(e) for e in np.eye(3)]).T
edge=[[0,1,2],[0,4,3],[1,3,5],[2,5,4]]
org=[(0,0),(0,1),(0,2),(1,2),(1,1),(2,2)]; tgt=[(1,0),(2,0),(3,0),(2,1),(3,2),(3,1)]
def leg(x,n):
    c=lo(x,n); return (x+c*n)/np.sqrt(c*c-1)
worst=0
for trial in range(100):
    h=rng.uniform(1.965,2.095,6); u=rng.uniform(-1,1,6)
    # normals of each hexagon, fixed handedness
    N=[]
    for v in range(4):
        a=[h[edge[v][i]] for i in range(3)]
        c=lambda i,j:(np.cosh(a[i])*np.cosh(a[j])+np.cosh(a[3-i-j]))/(np.sinh(a[i])*np.sinh(a[j]))
        c01,c02,c12=c(0,1),c(0,2),c(1,2); n0=np.array([0,1.,0]); s=np.sqrt(c01**2-1)
        n1=np.array([s,-c01,0]); y=-c02; x=(c12-c01*y)/s
        z=np.sqrt(1+x*x-y*y); n2=np.array([x,y,z])
        n=[n0,n1,n2]
        assert abs(lo(n1,n2)-c12)<1e-9 and abs(lo(n0,n2)-c02)<1e-9
        if lo(cr(n0,n1),n2)>0: n[2]=np.array([x,y,-z])
        N.append(n)
    f0=lambda p:leg(N[p[0]][(p[1]+2)%3],N[p[0]][p[1]]); f1=lambda p:leg(N[p[0]][(p[1]+1)%3],N[p[0]][p[1]])
    for v in range(4):
        for i in range(3):
            assert np.abs(f1((v,i))-roll(N[v][i],-h[edge[v][i]])@f0((v,i))).max()<1e-8
    fr=lambda p,f:np.array([f,N[p[0]][p[1]],cr(N[p[0]][p[1]],f)]).T
    def cross(s,t,e): # motion carrying side t to side s
        tf=roll(-N[s[0]][s[1]],u[e])@f0(s); n=-N[s[0]][s[1]]
        return np.array([tf,n,cr(n,tf)]).T@np.linalg.inv(fr(t,f0(t)))
    for path in ([0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,1,2,3],[0,1,3,2],[0,2,1,3]):
        W=np.eye(2); k=len(path)
        for i in range(k):
            v,w,x=path[i],path[(i+1)%k],path[(i+2)%k]
            e=(set(edge[v])&set(edge[w])).pop()
            g=(set(edge[w])&set(edge[x])).pop()
            b=1 if k==3 else 0; d=u[e]+b*h[e]; o=({0,1,2,3,4,5}&set(edge[w])-{e,g}).pop()
            C=(np.cosh(h[e])*np.cosh(h[g])+np.cosh(h[o]))/(np.sinh(h[e])*np.sinh(h[g]))
            q=np.arccosh(C)/2
            W=W@np.diag([np.exp(d/2),np.exp(-d/2)])@np.array([[np.cosh(q),np.sinh(q)],[np.sinh(q),np.cosh(q)]])
        # A power of the boundary translation is free on each cuff, so try the nearby laps.
        want=np.trace(W)**2-1
        best=9e9
        for laps in itertools.product((-1,0,1),repeat=k):
            M=np.eye(3)
            for i in range(k):
                v,w=path[i],path[(i+1)%k]; e=(set(edge[v])&set(edge[w])).pop()
                s,t=(org[e],tgt[e]) if org[e][0]==v else (tgt[e],org[e])
                M=M@roll(N[s[0]][s[1]],-2*h[e]*laps[i])@cross(s,t,e)
            best=min(best,abs(np.trace(M)-want)/want)
        worst=max(worst,best)
print("largest relative trace error",worst)
assert worst<1e-6
