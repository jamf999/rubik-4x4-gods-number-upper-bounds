from gen4 import *
def spatial():
    out={}
    for ax in range(3):
        for nm,L in ((('L','D','B')[ax],(0,)),(('R','U','F')[ax],(3,)),(('l','d','b')[ax]+'w',(0,1)),(('r','u','f')[ax]+'w',(2,3))):
            for t in (1,2,3): out[nm+('' if t==1 else str(t))]=layerperm(ax,L,t)
    return out
SP=spatial(); I=list(range(24))
def orbits(gens,k):
    seen={};c=0
    for i in range(24):
        if i in seen: continue
        st_=[i];seen[i]=c
        while st_:
            a=st_.pop()
            for g in gens:
                b=SP[g][k][a]
                if b not in seen: seen[b]=c;st_.append(b)
        c+=1
    return [seen[i] for i in range(24)]
if __name__=="__main__":
    o=orbits(['U','D','R','L','F2','B2'],1); print('wing classes',o)
    pres=[g for g in SP if all((o[SP[g][1][i]]==o[SP[g][1][j]])==(o[i]==o[j]) for i in range(24) for j in range(24))]
    fix=[g for g in pres if all(o[SP[g][1][i]]==o[i] for i in range(24))]
    print('preserve partition',pres); print('fix classes',fix)
    # centre orbit under moves of fixed classes, with only half slices
    H2=[g for g in fix if not(g.endswith('w') or g.endswith('w3'))]; print('H2',H2)
    s0=tuple(color)
    def orb(gens):
        seen={s0};fr=[s0];d=0;c=[1]
        while fr:
            nx=[]
            for s in fr:
                for g in gens:
                    p=SP[g][2];t=[0]*24
                    for i in range(24): t[p[i]]=s[i]
                    t=tuple(t)
                    if t not in seen: seen.add(t);nx.append(t)
            fr=nx;c.append(len(nx))
        return len(seen),c
    print('centre orbit H2',orb(H2))
    print('U,D,R2,L2,F2,B2 + half wides',orb(['U','U3','D','D3','U2','D2','R2','L2','F2','B2','uw2','rw2','fw2']))
    print('squares',orb(['U2','D2','R2','L2','F2','B2','uw2','rw2','fw2']))
