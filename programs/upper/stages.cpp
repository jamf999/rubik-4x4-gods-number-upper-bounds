// Exhaustive staged upper bound for the 4x4x4, metric = 0 SSTM, 1 OBTM, 2 BTM.
// Every stage is a complete breadth-first search of a coset space, backwards from its goal set.
#include "up4.h"
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <atomic>
#include <algorithm>
#include <functional>
#include <set>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; const int T=10;
template<class F> void par(size_t N,F f){atomic<size_t> nx(0);size_t ch=max<size_t>(1,N/400);vector<thread> th;for(int t=0;t<T;t++)th.emplace_back([&,t]{for(;;){size_t a=nx.fetch_add(ch);if(a>=N)return;f(a,min(N,a+ch),t);}});for(auto&t:th)t.join();}
int met; int cost(const BM&m){bool outer=m.i==0||m.j==3;int w=m.j-m.i+1;return met==2?1:met==1?(outer?1:2):w;}
struct MT{u32 t[3][256];u32 operator()(u32 s)const{return t[0][s&255]|t[1][s>>8&255]|t[2][s>>16];}};
MT mk(const uint8_t*d){MT r;for(int b=0;b<3;b++)for(int v=0;v<256;v++){u32 o=0;for(int k=0;k<8;k++)if(v>>k&1)o|=1u<<d[b*8+k];r.t[b][v]=o;}return r;}
u32 maskof(const uint8_t*a,function<bool(int)> f){u32 r=0;for(int i=0;i<24;i++)if(f(a[i]))r|=1u<<i;return r;}
u32 pext(u32 v,u32 m){u32 r=0;int k=0;for(;m;m&=m-1,k++)if(v&(m&-m))r|=1u<<k;return r;}
u32 pdep(u32 v,u32 m){u32 r=0;for(;m;m&=m-1,v>>=1)if(v&1)r|=m&-m;return r;}
struct Rank{vector<u32> r;vector<u32> u;Rank(int n,int k){r.assign(1u<<n,~0u);for(u32 m=0;m<(1u<<n);m++)if(__builtin_popcount(m)==k){r[m]=u.size();u.push_back(m);}}};
bool singleOuter(const BM&m){return m.i==m.j&&(m.i==0||m.i==3);}
bool H2(const BM&m){return m.t==2||(singleOuter(m)&&m.ax!=2);}          // L,R,D,U free; everything else half turns
bool H3(const BM&m){return m.t==2||(singleOuter(m)&&m.ax==1);}          // U,D free; everything else half turns
bool S2(const BM&m){return H2(m)||(m.ax==2&&m.i>=1&&m.j<=2);}           // H2 plus quarter turns of inner F/B slices
int sgn(const vector<int>&p){vector<bool> v(p.size());int s=0;for(size_t i=0;i<p.size();i++){size_t j=i;int l=0;while(!v[j]){v[j]=1;j=p[j];l++;}if(l)s^=(l-1)&1;}return s;}
vector<u32> closure(vector<u32> s,const vector<MT>&g){set<u32> D(s.begin(),s.end());for(size_t k=0;k<s.size();k++)for(auto&m:g){u32 t=m(s[k]);if(D.insert(t).second)s.push_back(t);}return s;}
u32 FBs,UDs,RLs,Bm,Dm,Lm,LOW; vector<MT> X,W; vector<u32> patFB,patRL; // patterns are the masks of colour B (L) on the FB (RL) spots
// generic byte BFS with move costs 1/2
int bfs(const char*nm,size_t N,const vector<size_t>&goals,int nm_,function<int(int)> cst,function<size_t(size_t,int)> mv,vector<uint8_t>&D){
  D.assign(N,255);for(size_t g:goals)D[g]=0;int last=0;size_t tot=0;printf("%s:",nm);
  for(int d=0;d<=last+2;d++){atomic<size_t> c(0);
    for(int k=2;k>=1;k--)par(N,[&](size_t a,size_t b,int){size_t cc=0;for(size_t i=a;i<b;i++)if(D[i]==d){cc++;for(int m=0;m<nm_;m++)if(cst(m)==k){size_t t=mv(i,m);if(D[t]>d+k)D[t]=d+k;}}if(k==1)c+=cc;});
    if(c){last=d;tot+=c;printf(" %zu",(size_t)c);}}
  printf(" | total %zu of %zu, max %d\n",tot,N,last);fflush(stdout);return last;}
void stage1(){
  Rank R8(24,8),R4(8,4);size_t N=R8.u.size()*70;vector<MT> g;vector<int> c;for(int m=0;m<NBM;m++){g.push_back(X[m]);c.push_back(cost(BMV[m]));}
  auto idx=[&](u32 s,u32 b){return (size_t)R8.r[s]*70+R4.r[pext(b,s)];};
  vector<size_t> goals;set<pair<u32,u32>> gs;for(int s=0;s<48;s++)if(SYM[s].det==1){MT q=mk(SYM[s].x);for(u32 p:patFB)gs.insert({q(FBs),q(p)});}
  for(auto&p:gs)goals.push_back(idx(p.first,p.second));vector<uint8_t> D;
  int mx=bfs("stage1  centre pair, coloured",N,goals,g.size(),[&](int m){return c[m];},[&](size_t i,int m){u32 s=R8.u[i/70],b=pdep(R4.u[i%70],s);return idx(g[m](s),g[m](b));},D);
  // Free choice of colour pair: the three opposite-colour pairs occupy three disjoint 8-sets of centre spots.
  // If no three disjoint 8-sets are all at the maximum depth, some pair is always one move cheaper.
  set<u32> deep;for(size_t i=0;i<N;i++)if(D[i]==mx)deep.insert(R8.u[i/70]);vector<u32> v(deep.begin(),deep.end());
  if(v.size()>20000){printf("stage1  %zu centre sets at max depth: free choice not used\n",v.size());return;}
  size_t tri=0;for(size_t i=0;i<v.size();i++)for(size_t j=i+1;j<v.size();j++)if(!(v[i]&v[j])&&deep.count(0xffffff^v[i]^v[j]))tri++;
  printf("stage1  %zu centre sets at max depth, %zu disjoint triples: max with free choice of colour pair %d\n",v.size(),tri,tri?mx:mx-1);
}
void stage2(){
  Rank R(24,12),C(16,8);const int NC=12870;u32 spots=~FBs&0xffffff;auto cidx=[&](u32 m){return C.r[pext(m,spots)];};
  vector<int> mv;for(int m=0;m<NBM;m++)if(S2(BMV[m]))mv.push_back(m);
  struct Y{MT w,x;bool cw,cx;};vector<Y> sy;
  for(int s=0;s<48;s++){MT x=mk(SYM[s].x);if(x(FBs)!=FBs)continue;MT w=mk(SYM[s].w);sy.push_back({w,x,w(LOW)!=LOW,x(UDs)!=UDs});if(w(LOW)!=LOW&&w(LOW)!=(0xffffff^LOW))abort();}
  int G=sy.size();vector<vector<uint16_t>> cs(G,vector<uint16_t>(NC)),cm(mv.size(),vector<uint16_t>(NC));
  for(int c=0;c<NC;c++){u32 m=pdep(C.u[c],spots);for(int s=0;s<G;s++){u32 t=sy[s].x(m);if(sy[s].cx)t^=spots;cs[s][c]=cidx(t);}for(size_t k=0;k<mv.size();k++)cm[k][c]=cidx(X[mv[k]](m));}
  auto ap=[&](int s,u32 S){u32 t=sy[s].w(S);return sy[s].cw?t^0xffffff:t;};
  vector<u32> rep;vector<u32> ro(R.u.size(),~0u);vector<uint8_t> rs(R.u.size());vector<vector<int>> stab;
  for(size_t i=0;i<R.u.size();i++)if(ro[i]==~0u){vector<int> st;for(int s=0;s<G;s++){u32 j=R.r[ap(s,R.u[i])];if(j==i)st.push_back(s);}
     for(int s=0;s<G;s++){u32 j=R.r[ap(s,R.u[i])];if(ro[j]==~0u){ro[j]=rep.size();}} rep.push_back(R.u[i]);stab.push_back(st);}
  par(R.u.size(),[&](size_t a,size_t b,int){for(size_t i=a;i<b;i++)for(int s=0;s<G;s++)if(ap(s,R.u[i])==rep[ro[i]]){rs[i]=s;break;}});
  size_t n=rep.size(),WD=(2*NC+63)/64;typedef vector<atomic<u64>> BV;BV V(n*WD),q0(n*WD),q1(n*WD),q2(n*WD);BV*Q[3]={&q0,&q1,&q2};
  printf("stage2  %d symmetries, %zu wing classes, bitmaps 4 x %zu MB, moves %zu\nstage2  wing split + centre sort:",G,n,n*WD*8>>20,mv.size());
  // goals: solved cube turned about the F axis (all have even wing parity)
  for(int s=0;s<48;s++)if(SYM[s].det==1){MT x=mk(SYM[s].x);if(x(FBs)!=FBs)continue;u32 S=mk(SYM[s].w)(LOW);vector<int> p(24);for(int i=0;i<24;i++)p[i]=SYM[s].w[i];if(sgn(p))abort();
     u32 i=R.r[S];int c=cs[rs[i]][cidx(x(UDs))];for(int t:stab[ro[i]]){int c2=cs[t][c];(*Q[0])[ro[i]*WD+c2/32]|=1ull<<(2*(c2%32));}}
  int last=0;double all=0;double Ntot=2.0*NC*R.u.size();
  for(int d=0;d<=last+2;d++){BV&q=*Q[d%3];atomic<u64> cnt(0);vector<double> cn(T,0);
    par(n,[&](size_t a,size_t b,int t){double c=0;for(size_t r=a;r<b;r++){u64 k=0;for(size_t w=r*WD;w<(r+1)*WD;w++){u64 z=q[w]&~V[w];q[w]=z;V[w]|=z;k+=__builtin_popcountll(z);}c+=(double)k*G/stab[r].size();}cn[t]+=c;});
    double c=0;for(double z:cn)c+=z;if(c>0){last=d;all+=c;printf(" %.0f",c);fflush(stdout);}
    par(n,[&](size_t a,size_t b,int){for(size_t r=a;r<b;r++){bool e=true;for(size_t w=r*WD;w<(r+1)*WD;w++)e&=!q[w];if(e)continue;
      for(size_t k=0;k<mv.size();k++){const BM&m=BMV[mv[k]];u32 i=R.r[W[mv[k]](rep[r])];int s=rs[i];size_t r2=ro[i];BV&o=*Q[(d+cost(m))%3];
        int pf=(m.t!=2&&!singleOuter(m)&&m.i==m.j)?1:0; // single inner quarter slice = odd wing permutation; inner pair = even
        u64 loc[512]={0};for(size_t w=0;w<WD;w++)for(u64 z=q[r*WD+w];z;z&=z-1){int b2=w*64+__builtin_ctzll(z);int c2=cs[s][cm[k][b2>>1]]*2+((b2&1)^pf);loc[c2>>6]|=1ull<<(c2&63);}
        if(stab[r2].size()>1){u64 l2[512]={0};for(size_t w=0;w<WD;w++)for(u64 z=loc[w];z;z&=z-1){int b2=w*64+__builtin_ctzll(z);for(int t:stab[r2]){int c2=cs[t][b2>>1]*2+(b2&1);l2[c2>>6]|=1ull<<(c2&63);}}memcpy(loc,l2,sizeof loc);}
        for(size_t w=0;w<WD;w++)if(loc[w]&~V[r2*WD+w].load(memory_order_relaxed)&~o[r2*WD+w].load(memory_order_relaxed))o[r2*WD+w].fetch_or(loc[w],memory_order_relaxed);}}});
    par(n*WD,[&](size_t a,size_t b,int){for(size_t w=a;w<b;w++)q[w]=0;});
    // Labelling freedom.  One wing of each pair is called "low"; the cube's own labelling is WCLASS of the home
    // position.  A labelling that differs from it in k pairs ends with k flipped edge pairs, so k must be even for the
    // reduced cube to be a legal 3x3x3 (and for the pairing permutation of stage 3 to be even).  That leaves 2^11
    // labellings, all giving different wing sets.  If fewer than 2048 wing sets are unreached for every
    // (centres,parity), every real position has a valid labelling that is already reached.
    if(all>0.99*Ntot){vector<vector<double>> U(T,vector<double>(2*NC,0));
      par(n,[&](size_t a,size_t b,int t){for(size_t r=a;r<b;r++)for(int b2=0;b2<2*NC;b2++)if(!(V[r*WD+(b2>>6)]>>(b2&63)&1))for(int s=0;s<G;s++)U[t][cs[s][b2>>1]*2+(b2&1)]+=1.0/stab[r].size();});
      double mx=0;for(int b2=0;b2<2*NC;b2++){double z=0;for(int t=0;t<T;t++)z+=U[t][b2];mx=max(mx,z);}printf("\n   depth %d: worst (centres,parity) has %.0f unreached wing sets%s\n  ",d,mx,mx<2048?"  <2048 => stage bound may stop here":"");}
  }
  printf(" | total %.0f of %.0f, max %d\n",all,Ntot,last);fflush(stdout);}
struct Sl{vector<int> lo,hi;}; // slot numbering: slot k has low position lo[k], high position hi[k]; E slots are 0..3
Sl slots(){Sl s;for(int e=1;e>=0;e--)for(int i=0;i<24;i++)if((LOW>>i&1)&&WE[i]==e){s.lo.push_back(i);s.hi.push_back(PARTNER[i]);}return s;}
int permrank(const int*p,int n){int r=0;for(int i=0;i<n;i++){int c=0;for(int j=i+1;j<n;j++)c+=p[j]<p[i];r=r*(n-i)+c;}return r;}
void permun(int r,int*p,int n){int d[12];for(int i=n-1;i>=0;i--){d[i]=r%(n-i);r/=(n-i);}vector<int> v;for(int i=0;i<n;i++)v.push_back(i);for(int i=0;i<n;i++){p[i]=v[d[i]];v.erase(v.begin()+d[i]);}}
// Stage 3a. State: positions A of four low wings, positions B of their partners, the matching between them
// (24), and the RL centre pattern (70).  Goal: all in the middle layer, matching in V4 (stage 3b can only
// reach matchings in V4, which is checked there by an exact count), RL pattern in its 12-orbit.
bool inV4(int r){int p[4];permun(r,p,4);for(int i=0;i<4;i++)if(p[p[i]]!=i)return false;int f=0;for(int i=0;i<4;i++)f+=p[i]==i;return f==0||f==4;}
void stage3a(){
  Sl S=slots();vector<int> inL(24,-1),inH(24,-1);for(int k=0;k<12;k++){inL[S.lo[k]]=k;inH[S.hi[k]]=k;}
  Rank R4(12,4),P(8,4);vector<int> mv;for(int m=0;m<NBM;m++)if(H2(BMV[m])&&cost(BMV[m])==1)mv.push_back(m);int M=mv.size();
  vector<vector<int>> a(M,vector<int>(495)),b=a,oa=a,ob=a,c(M,vector<int>(70));
  auto act=[&](u32 set,function<int(int)> f,int&t,int&ord){int q[4],n=0;u32 o=0;for(int j=0;j<12;j++)if(set>>j&1){q[n]=f(j);o|=1u<<q[n];n++;}int p[4];for(int i=0;i<4;i++){p[i]=0;for(int j=0;j<4;j++)p[i]+=q[j]<q[i];}t=R4.r[o];ord=permrank(p,4);};
  for(int k=0;k<M;k++){auto&m=BMV[mv[k]];for(int i=0;i<495;i++){act(R4.u[i],[&](int j){return inL[m.w[S.lo[j]]];},a[k][i],oa[k][i]);act(R4.u[i],[&](int j){return inH[m.w[S.hi[j]]];},b[k][i],ob[k][i]);}
    for(int i=0;i<70;i++)c[k][i]=P.r[pext(X[mv[k]](pdep(P.u[i],RLs)),RLs)];}
  static int nw[24][24][24]; // sigma' = pb . sigma . pa^-1
  for(int x=0;x<24;x++)for(int y=0;y<24;y++)for(int z=0;z<24;z++){int p[4],q[4],r[4],o[4];permun(x,p,4);permun(y,q,4);permun(z,r,4);for(int j=0;j<4;j++)o[p[j]]=q[r[j]];nw[x][y][z]=permrank(o,4);}
  int E=R4.r[15];vector<size_t> g;for(u32 p:patRL)for(int s=0;s<24;s++)if(inV4(s))g.push_back((((size_t)E*495+E)*24+s)*70+P.r[pext(p,RLs)]);vector<uint8_t> D;
  bfs("stage3a four pairs to middle layer (matching in V4) + RL centres",(size_t)495*495*24*70,g,M,[](int){return 1;},[&](size_t i,int m){int r=i%70;i/=70;int s=i%24;i/=24;int A=i/495,B=i%495;return (((size_t)a[m][A]*495+b[m][B])*24+nw[oa[m][A]][ob[m][B]][s])*70+c[m][r];},D);
  int bd=0;for(int r=0;r<70;r++){int best=99;for(int A=0;A<495;A++){int w=0;for(size_t B=0;B<495*24;B++)w=max<int>(w,D[((size_t)A*495*24+B)*70+r]);best=min(best,w);}bd=max(bd,best);}
  printf("stage3a with free choice of the four pairs: max %d\n",bd);fflush(stdout);}
void stage3b(){
  Sl S=slots();vector<int> inL(24,-1),inH(24,-1);for(int k=0;k<12;k++){inL[S.lo[k]]=k;inH[S.hi[k]]=k;}
  vector<int> mv;for(int m=0;m<NBM;m++)if(H3(BMV[m])&&cost(BMV[m])==1)mv.push_back(m);int M=mv.size();
  // centres: product of UD pattern (70) and the two 12-orbits
  Rank P(8,4);vector<int> rl(70,-1),fb(70,-1);vector<u32> prl,pfb;for(u32 p:patRL){rl[P.r[pext(p,RLs)]]=prl.size();prl.push_back(p);}for(u32 p:patFB){fb[P.r[pext(p,FBs)]]=pfb.size();pfb.push_back(p);}
  int nr=prl.size(),nf=pfb.size(),NC=70*nr*nf;auto cx=[&](u32 d,u32 l,u32 b){int x=rl[P.r[pext(l,RLs)]],y=fb[P.r[pext(b,FBs)]];if(x<0||y<0)return -1;return (int)(P.r[pext(d,UDs)]*nr+x)*nf+y;};
  vector<vector<int>> cm(M,vector<int>(NC));for(int c=0;c<NC;c++){u32 d=pdep(P.u[c/nf/nr],UDs),l=prl[c/nf%nr],b=pfb[c%nf];for(int k=0;k<M;k++){int t=cx(X[mv[k]](d),X[mv[k]](l),X[mv[k]](b));if(t<0)abort();cm[k][c]=t;}}
  // pairing permutation pi on E slots (S4) x other slots (S8), pi'(mL i)=mH(pi i); sgn(piE)=sgn(piU) always (even wing parity)
  vector<vector<int>> e(M,vector<int>(24)),u(M,vector<int>(40320));vector<int> pb(M);vector<int> s4(24),s8(40320),half(40320);
  for(int i=0;i<24;i++){int p[4];permun(i,p,4);s4[i]=sgn(vector<int>(p,p+4));}{int c[2]={0,0};for(int i=0;i<40320;i++){int p[8];permun(i,p,8);s8[i]=sgn(vector<int>(p,p+8));half[i]=c[s8[i]]++;}}
  vector<int> un[2];for(int i=0;i<40320;i++)un[s8[i]].push_back(i);
  auto cubie=[&](const uint8_t*c){vector<int> q(8);for(int i=0;i<24;i++)q[CCUB[i]]=CCUB[c[i]];return sgn(q);};
  for(int k=0;k<M;k++){auto&m=BMV[mv[k]];int L[12],Hh[12];for(int j=0;j<12;j++){L[j]=inL[m.w[S.lo[j]]];Hh[j]=inH[m.w[S.hi[j]]];if(L[j]<0||Hh[j]<0||(j<4)!=(L[j]<4)||(j<4)!=(Hh[j]<4))abort();}
    pb[k]=sgn(vector<int>(L,L+12))^cubie(m.c);if(sgn(vector<int>(L,L+12))!=sgn(vector<int>(Hh,Hh+12)))abort();
    for(int i=0;i<24;i++){int p[4],q[4];permun(i,p,4);for(int j=0;j<4;j++)q[L[j]]=Hh[p[j]];e[k][i]=permrank(q,4);}
    for(int i=0;i<40320;i++){int p[8],q[8];permun(i,p,8);for(int j=0;j<8;j++)q[L[j+4]-4]=Hh[p[j]+4]-4;u[k][i]=permrank(q,8);}}
  size_t n=24*20160,WD=(2*NC+63)/64;typedef vector<atomic<u64>> BV;BV V(n*WD),q0(n*WD),q1(n*WD);BV*cur=&q0,*nx=&q1;
  int ng=0;for(int s=0;s<48;s++)if(SYM[s].det==1){MT x=mk(SYM[s].x);u32 f[6];for(int k=0;k<6;k++)f[k]=x(maskof(FACE,[&](int z){return z==k;}));
     // colours of the turned solved cube, expressed as (mask of colour D on UD spots, L on RL spots, B on FB spots) - only turns keeping each colour pair on its axis
     if((f[2]|f[3])!=UDs||(f[0]|f[1])!=RLs)continue;int c=cx(f[2],f[0],f[4]);if(c<0)continue;
     vector<int> sl(12);for(int j=0;j<12;j++){int w=SYM[s].w[S.lo[j]];sl[j]=inL[w]>=0?inL[w]:inH[w];}int b=sgn(sl)^cubie(SYM[s].c);
     (*cur)[(0*20160+half[0])*WD+(2*c+b)/64]|=1ull<<((2*c+b)%64);ng++;}
  printf("stage3b pair wings + solve centres (%zu states, %d goals, %d moves, bitmaps 3 x %zu MB):",n*NC*2,ng,M,n*WD*8>>20);size_t tot=0;int last=0;
  for(int d=0;;d++){atomic<u64> cnt(0);par(n*WD,[&](size_t a,size_t b,int){u64 c=0;for(size_t w=a;w<b;w++){u64 z=(*cur)[w]&~V[w];(*cur)[w]=z;V[w]|=z;c+=__builtin_popcountll(z);}cnt+=c;});
    if(!cnt)break;last=d;tot+=cnt;printf(" %llu",(u64)cnt);fflush(stdout);
    par(n,[&](size_t a,size_t b,int){for(size_t r=a;r<b;r++){bool em=true;for(size_t w=0;w<WD;w++)em&=!(*cur)[r*WD+w];if(em)continue;int pe=r/20160,pu=un[s4[pe]][r%20160];
      for(int k=0;k<M;k++){int e2=e[k][pe],u2=u[k][pu];if(s4[e2]!=s8[u2])abort();size_t r2=(size_t)e2*20160+half[u2];u64 loc[512]={0};
        for(size_t w=0;w<WD;w++)for(u64 z=(*cur)[r*WD+w];z;z&=z-1){int b2=w*64+__builtin_ctzll(z);int c2=cm[k][b2>>1]*2+((b2&1)^pb[k]);loc[c2>>6]|=1ull<<(c2&63);}
        for(size_t w=0;w<WD;w++)if(loc[w]&~V[r2*WD+w].load(memory_order_relaxed)&~(*nx)[r2*WD+w].load(memory_order_relaxed))(*nx)[r2*WD+w].fetch_or(loc[w],memory_order_relaxed);}}});
    par(n*WD,[&](size_t a,size_t b,int){for(size_t w=a;w<b;w++)(*cur)[w]=0;});swap(cur,nx);}
  size_t want=(size_t)4*20160*NC*2;bool ok=tot==want;for(size_t r=0;r<n&&ok;r++)if(inV4(r/20160))for(size_t w=0;w<WD&&ok;w++)ok=V[r*WD+w]==((w==WD-1&&(2*NC)%64)?(1ull<<((2*NC)%64))-1:~0ull);
  printf(" | total %zu, max %d; every state with middle matching in V4 reached: %s\n",tot,last,ok?"yes":"NO");}
int main(int ac,char**av){met=atoi(av[1]);setvbuf(stdout,0,_IOLBF,0);
  for(int m=0;m<NBM;m++){X.push_back(mk(BMV[m].x));W.push_back(mk(BMV[m].w));}
  Lm=maskof(FACE,[](int f){return f==0;});RLs=maskof(FACE,[](int f){return f<2;});Dm=maskof(FACE,[](int f){return f==2;});UDs=maskof(FACE,[](int f){return f==2||f==3;});Bm=maskof(FACE,[](int f){return f==4;});FBs=maskof(FACE,[](int f){return f>3;});LOW=maskof(WCLASS,[](int f){return f==0;});
  vector<MT> h2,h3;for(int m=0;m<NBM;m++){if(H2(BMV[m]))h2.push_back(X[m]);if(H3(BMV[m]))h3.push_back(X[m]);}
  patFB=closure({Bm},h2);patRL=closure({Lm},h3);printf("metric %d  FB patterns %zu  RL patterns %zu\n",met,patFB.size(),patRL.size());
  for(int s=0;s<48;s++)if(SYM[s].det==1){MT x=mk(SYM[s].x);if(x(FBs)==FBs)for(u32 p:patFB)if(!count(patFB.begin(),patFB.end(),x(p)))printf("WARNING FB pattern set not closed under rotation %d\n",s);}
  for(int k=2;k<ac;k++){string z=av[k];if(z=="1")stage1();if(z=="2")stage2();if(z=="3a")stage3a();if(z=="3b")stage3b();}}
