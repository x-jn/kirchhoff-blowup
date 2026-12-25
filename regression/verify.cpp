// Section 1. First-order equations with a complex-time tail bound.
// Integers, fixed-point intervals, outward rounding. Every check is active with -DNDEBUG.
// Local rigorous flow and section enclosures.
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <algorithm>
#include <stdexcept>
using Z=mpz_class;
constexpr int PREC=170, NS=160, N=70;
const Z one=Z(1)<<PREC;
#define check(b) do{if(!(b)){std::cerr<<__LINE__<<std::endl;throw std::runtime_error("enclosure failed");}}while(0)
struct I{
 Z a,b;
 I():a(0),b(0){}
 I(long x):a(one*x),b(a){}
 I(Z a_, Z b_):a(a_),b(b_){check(a<=b);}
};
I operator+(const I&x,const I&y){return {x.a+y.a,x.b+y.b};}
I operator-(const I&x){return {-x.b,-x.a};}
I operator-(const I&x,const I&y){return x+(-y);}
I operator*(const I&x,const I&y){
 Z u=x.a*y.a,v=x.a*y.b,w=x.b*y.a,t=x.b*y.b;
 Z l=std::min(std::min(u,v),std::min(w,t)),h=std::max(std::max(u,v),std::max(w,t));
 Z lo=l>>PREC, hi=-((-h)>>PREC);
 return {lo,hi};
}
I operator/(const I&x,long d){
 check(d>0);
 Z l,h;
 mpz_fdiv_q_ui(l.get_mpz_t(),x.a.get_mpz_t(),d);
 mpz_cdiv_q_ui(h.get_mpz_t(),x.b.get_mpz_t(),d);
 return {l,h};
}
I inv(I x){
 if(x.b<0)return -inv(-x);
 check(x.a>0);
 Z u=one*one;
 return {u/x.b,(u+x.a-1)/x.a};
}
Z mag(const I&x){Z m=-x.a;return std::max(m,x.b);}
I mid(const I&x){Z m=(x.a+x.b)>>1;return {m,m};}
I ball(const Z&r){return {-r,r};}
bool inside(const I&x,const I&l,const I&h){return x.a>l.b&&x.b<h.a;}
void show(const I&x){ // only presentation uses doubles
 std::cout<<"["<<x.a.get_d()/one.get_d()<<", "<<x.b.get_d()/one.get_d()<<"]";
}
using Series=std::array<I,N+1>;
I conv(const Series& x,const Series& y,int k){
 // interval products are accumulated before rounding
 Z l=0,h=0;
 for(int i=0;i<=k;i++){
  const I& X=x[i]; const I& Y=y[k-i];
  Z a=X.a*Y.a,b=X.a*Y.b,c=X.b*Y.a,d=X.b*Y.b;
  l+=std::min(std::min(a,b),std::min(c,d));
  h+=std::max(std::max(a,b),std::max(c,d));
 }
 return {l>>PREC,-((-h)>>PREC)};
}

#include <fstream>
#include <sstream>
#include <vector>
#include <string>
using namespace std;
I sqrti(I a){check(a.a>0);Z l=a.a*one,r=a.b*one;return {sqrt(l),sqrt(r)+1};}
const I b=I(1)/2000,E=b+I(1)/2,r=I(18)/5;
using State=array<I,20>;
struct Node {I y,v,t;};
I dec(const string&s){return I(Z(s,10),Z(s,10));}
State init(Node a,bool full){
 I y=a.y,v=a.v,c=sqrti(b*b+2*(E-v*v)),x=sqrti(c-b-y*y);
 State u{};u[0]=x;u[1]=y;u[3]=v;
 if(full){
  u[4]=-y*inv(x);u[5]=1;u[8]=-v*inv(c*x);u[11]=1;
  for(int j:{0,1}){I z=inv(u[j]*u[j]+u[2+j]*u[2+j]);u[12+j]=-u[2+j]*z;u[14+j]=u[j]*z;}
 }
 return u;
}
void step(State&u,I h,bool full,int n){
 check(n<=N && mag(h)*40<=one);
 check(mag(u[0])<=one*101/100&&mag(u[1])<=one*40/100&&mag(u[2])<=one*72/100&&mag(u[3])<=one*33/100);
 // complex radius 1/10: |x|<1.11, |p|<.95, |y|<.70, |v|<.80.
 // |c|<1.724; variational row sums <=16, passive <=7.
 int d=full?20:4;
 Z mx=one;
 array<Series,20> U;
 for(int j=0;j<d;j++){U[j][0]=u[j];if(j>=4)mx=max(mx,mag(u[j]));}
 Series C,A,B,L;
 I hr=h*r;
 for(int k=0;k<n;k++){
  I xx=conv(U[0],U[0],k),yy=conv(U[1],U[1],k);
  C[k]=xx+yy+(k==0?b:I(0));
  U[0][k+1]=h*U[2][k]/(k+1);
  U[1][k+1]=hr*U[3][k]/(k+1);
  U[2][k+1]=-h*conv(C,U[0],k)/(k+1);
  U[3][k+1]=-hr*conv(C,U[1],k)/(k+1);
  if(!full)continue;
  A[k]=C[k]+2*xx;B[k]=C[k]+2*yy;L[k]=2*conv(U[0],U[1],k);
  for(int z:{4,8,12,16}){
   U[z][k+1]=h*U[z+2][k]/(k+1);U[z+1][k+1]=hr*U[z+3][k]/(k+1);
   if(z<12){
    U[z+2][k+1]=-h*(conv(A,U[z],k)+conv(L,U[z+1],k))/(k+1);
    U[z+3][k+1]=-hr*(conv(B,U[z+1],k)+conv(L,U[z],k))/(k+1);
   }else{
    U[z+2][k+1]=-h*conv(C,U[z],k)/(k+1);
    U[z+3][k+1]=-hr*conv(C,U[z+1],k)/(k+1);
    if(z==16)for(int j=0;j<4;j++)U[z+j][k+1]=U[z+j][k+1]+U[j][k+1];
   }
  }
 }
 Z tail=10*mx;for(int k=0;k<=n;k++)tail=(tail*10*mag(h)>>PREC)+1;
 for(int j=0;j<d;j++){
  for(int k=1;k<=n;k++)u[j]=u[j]+U[j][k];
  u[j]=u[j]+ball(tail);
 }
}
State hit(Node a,Z rad,bool full){
 a.y=a.y+ball(rad);a.v=a.v+ball(rad);
 State u=init(a,full);
 for(int j=0;j<NS;j++)step(u,a.t/NS,full,full?55:69);
 // enclose local event p=0 on both sides
 Z w=mag(u[2])*3+1;check(w*100<one);
 auto z=u;
 step(z,ball(w),full,6);
 I m=-(b+z[0]*z[0]+z[1]*z[1])*z[0];check(2*m.a>one);
 I dt=-u[2]*inv(m);
 step(u,dt,full,8);check(u[0].b<0);
 return u;
}
string calc(Node a,Z rad){
 ostringstream s;
 auto out=[&](I x){s<<x.a<<" "<<x.b<<" ";};
 State u=hit(a,0,false); out(-u[1]);out(-u[3]);
 if(rad>0){
  u=hit(a,rad,true);
  I x=u[0],y=u[1],v=u[3],c=b+x*x+y*y;
  for(int j:{4,8}){
   I dt=u[j+2]*inv(c*x);
   out(-(u[j+1]+r*v*dt));out(-(u[j+3]-r*c*y*dt));
  }
  for(int j:{0,1}){
   I X=u[j],V=u[2+j];
   out((X*u[12+j]+V*u[14+j])*inv(X*X+V*V));
   out(V*u[16+j]-X*u[18+j]);
  }
 }
 return s.str();
}
int main(int argc,char**argv){
 check(argc==3);
 ifstream src(argv[1]);string y,v,t;vector<Node>a;
 while(src>>y>>v>>t)a.push_back({dec(y),dec(v),dec(t)});
 check(a.size()>0);
 Z rad(argv[2],10);
 vector<string> lines(a.size());
#if defined(KIRCHHOFF_OPENMP)
 #if !defined(_OPENMP)
  #error "OpenMP support requested but not enabled by the compiler"
 #endif
 #pragma omp parallel for schedule(dynamic)
#endif
 for(int i=0;i<(int)a.size();i++)lines[i]=calc(a[i],rad);
 for(auto&l:lines)cout<<l<<"\n";
}
