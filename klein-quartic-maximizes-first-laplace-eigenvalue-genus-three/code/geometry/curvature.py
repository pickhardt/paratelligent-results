import sympy as sp
x,y=sp.symbols('x y',real=True)
z=x+sp.I*y
def check(phi,pt):
    m=sp.conjugate(phi)*y**2            # metric |dz+m dzbar|^2/y^2
    # coframe theta = (dz+m dzbar)/y = (1+m)/y dx + i(1-m)/y dy
    a=sp.expand((1+m)/y); b=sp.expand(sp.I*(1-m)/y)
    E=sp.re(a)**2+sp.im(a)**2; G=sp.re(b)**2+sp.im(b)**2; F=sp.re(a)*sp.re(b)+sp.im(a)*sp.im(b)
    g=sp.Matrix([[E,F],[F,G]]); gi=g.inv(); X=[x,y]
    Gam=lambda i,j,k: sum(gi[i,l]*(sp.diff(g[l,j],X[k])+sp.diff(g[l,k],X[j])-sp.diff(g[j,k],X[l])) for l in range(2))/2
    G3=[[[Gam(i,j,k) for k in range(2)] for j in range(2)] for i in range(2)]
    R=lambda i,j,k,l: sp.diff(G3[i][j][l],X[k])-sp.diff(G3[i][j][k],X[l])+sum(G3[i][k][n]*G3[n][j][l]-G3[i][l][n]*G3[n][j][k] for n in range(2))
    K=(g[0,0]*R(0,1,0,1)+g[0,1]*R(1,1,0,1))/g.det()
    s={x:pt[0],y:pt[1]}
    e=sp.N(sp.Abs(phi)**2*y**4,20).subs(s)
    return sp.N(K.subs(s),12), sp.N(e,12)
for phi,pt in [(sp.Rational(1,5),(0.3,1.1)),((x**2-y**2+2*sp.I*x*y)/20,(0.3,1.1)),(sp.Rational(1,10)*(x+sp.I*y),(0.7,0.9))]:
    K,e=check(sp.sympify(phi),pt); print("K",K,"e",e,"K*(1-e)",sp.N(K*(1-e),12))
