// Real Taylor enclosures in second-order coordinates. GMP integers only.
// Appendix B. Each input row gives y, v, nominal time and four frame entries.
#include <string>
#include <gmpxx.h>
#include <vector>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <sstream>
using namespace std;
using Z = mpz_class;
constexpr int bits=196, maxDegree=42;
#ifdef KIRCHHOFF_LONG_FLIGHT
constexpr bool longFlight=true;
#else
constexpr bool longFlight=false;
#endif
constexpr int steps=longFlight?80:256;
const Z unit=Z(1)<<bits;
void test(bool b){if(!b)throw logic_error("failed enclosure");}
struct B{
 Z m,r;
 B():m(0),r(0){}
 B(int a):m(unit*a),r(0){}
 B(Z center,Z error):m(center),r(error){test(error>=0);}
 Z size()const{return abs(m)+r;}
 Z lo()const{return m-r;}
 Z hi()const{return m+r;}
};
B limits(Z l,Z h){test(l<=h);return {(l+h)>>1,(h-l+1)>>1};}
B operator+(const B&a,const B&b){return {a.m+b.m,a.r+b.r};}
B operator-(const B&a,const B&b){return {a.m-b.m,a.r+b.r};}
B operator*(const B&a,const B&b){
 return {(a.m*b.m)>>bits,((abs(a.m)*b.r+a.r*b.size())>>bits)+2};
}
B operator/(const B&a,int k){
 test(k>0);return {a.m/k,a.r/k+2};
}
B recip(B a){
 if(a.hi()<0)return B(0)-recip(B(0)-a);
 test(a.lo()>0);return limits(unit*unit/a.hi(),unit*unit/a.lo()+1);
}
B root(B a){
 Z l=unit*a.lo(),h=unit*a.hi();test(l>0);return limits(sqrt(l),sqrt(h)+1);
}
const B beta=B(1)/2000,g=B(18)/5;
const array<B,2> h={B(1),g};
struct State{array<B,8> q,d;array<B,2> integ;};
using Series=array<B,maxDegree+1>;
B dot(const Series&a,const Series&b,int k){
 Z x=0,t=0;
 for(int l=0;l<=k;l++){
  auto &p=a[l];auto &u=b[k-l];
  x+=p.m*u.m;t+=abs(p.m)*u.r+p.r*(abs(u.m)+u.r);
 }
 return {x>>bits,(t>>bits)+2};
}
B sum(const Series&x,int top){B s;for(int i=0;i<=top;i++)s=s+x[i];return s;}
B inflate(B a,Z error){a.r+=error;return a;}
// q=(x,y, two frame variations, two complementary passive positions), d=dq/dt
// The final event correction always uses the original short step.
void advance(State&u,B dt,bool full,bool longStep=false){
 const int N=longStep?(full?19:34):maxDegree;
 test(64*dt.size()<=(longStep?3:1)*unit);
 int n=full?8:2;
 Z M=unit;
 array<Series,8> Q;
 array<Series,2> squares, integrands;
 Series C;
 array<Series,2> DC;
 for(int i=0;i<n;i++){
  Q[i][0]=u.q[i];Q[i][1]=dt*u.d[i];
  if(i>=2)M=max(M,max(u.q[i].size(),u.d[i].size()));
 }
 B dt2=dt*dt;
 for(int k=0;k<N;k++){
  for(int i=0;i<2;i++)squares[i][k]=dot(Q[i],Q[i],k);
  C[k]=squares[0][k]+squares[1][k]+(k==0?beta:B(0));
  if(full)for(int i=0;i<2;i++){
   DC[i][k]=2*(dot(Q[0],Q[2+2*i],k)+dot(Q[1],Q[3+2*i],k));
   integrands[i][k]=dt*dot(C,squares[i],k)/(k+1);
  }
  for(int j=0;j<n;j++){
   const int i=j%2;
   B val=dot(C,Q[j],k);
   if(j>=2&&j<6)val=val+dot(DC[(j-2)/2],Q[i],k);
   B acc=(B(0)-h[i]*h[i])*val;
   if(k+2<=N)Q[j][k+2]=dt2*acc/((k+1)*(k+2));
   u.d[j]=u.d[j]+dt*acc/(k+1);
  }
 }
 // |remainder| <= 2^18 M * 8^(-N) for the selected step and degree
 Z tail=(M>>(3*N-18))+1;
 for(int i=0;i<n;i++){
  u.q[i]=inflate(sum(Q[i],N),tail);u.d[i]=inflate(u.d[i],tail);
 }
 if(full)for(int i=0;i<2;i++)u.integ[i]=inflate(u.integ[i]+sum(integrands[i],N-1),tail);
}


using Input = array<Z,7>;
B coord(Z t){return {t<<(bits-170),0};}
B frame(Z z){return {((z*unit)/Z("100000000000000")),1};}
B stiffness(const State&a){return beta+a.q[0]*a.q[0]+a.q[1]*a.q[1];}
State initial(const Input&in,bool whole){
 State a;
 Z radius=whole?Z("1496577676626844588240573268701473810"):Z(0);
 radius<<=(bits-170);
 B y=inflate(coord(in[0]),radius),v=inflate(coord(in[1]),radius);
 B c=root((1+beta)*(1+beta)-2*v*v);
 B x=root(c-beta-y*y);
 a.q[0]=x;a.q[1]=y;a.d[1]=g*v;
 if(whole)for(int i=0;i<2;i++){
  B dy=frame(in[3+i]),dv=frame(in[5+i]);
  a.q[2*i+2]=(0-y*dy-v*dv*recip(c))*recip(x);
  a.q[2*i+3]=dy; a.d[2*i+3]=g*dv;
  if(a.q[i].size()*20>unit)a.d[6+i]=h[i];
  else a.q[6+i]=-1;
 }
 return a;
}
B parallelpart(const State&a,int i){
 B x=a.q[i], v=a.d[i]*recip(h[i]);
 return (x*a.q[6+i]+v*a.d[6+i]*recip(h[i]))*recip(x*x+v*v);
}
string one(const Input&in){
 ostringstream out;auto put=[&](B x){out<<x.lo()<<" "<<x.hi()<<" ";};
 for(bool full:{false,true}){
  const State o=initial(in,full);State a=o;
  for(int k=0;k<steps;k++)advance(a,coord(in[2])/steps,full,longFlight);
  Z rad=a.d[0].size()*4+2;
  test(rad*128<unit);
  // By energy |x'|<=1, |y'|<=4 and c(t) is determined by the two positions.
  B x=inflate(a.q[0],rad),y=inflate(a.q[1],4*rad);
  B slope=(0-x)*(beta+x*x+y*y);
  test(2*slope.lo()>unit && x.hi()<0);
  advance(a,(0-a.d[0])*recip(slope),full);
  test(a.d[0].lo()<=0&&a.d[0].hi()>=0);
  if(!full){put(a.q[1]);put(a.d[1]*recip(g));continue;}
  for(int j:{2,4}){
   B time=a.d[j]*recip(a.q[0]*stiffness(a));
   put(a.q[j+1]+a.d[1]*time);
   put(a.d[j+1]*recip(g)-g*stiffness(a)*a.q[1]*time);
  }
  for(int i=0;i<2;i++){
   B determinant=(o.q[i]*o.d[6+i]-o.d[i]*o.q[6+i])*recip(h[i]);
   put((parallelpart(a,i)-parallelpart(o,i))*recip(determinant));
   put(2*h[i]*a.integ[i]+(a.q[i]*a.d[i]-o.q[i]*o.d[i])*recip(h[i]));
  }
 }
 return out.str();
}
#ifndef KIRCHHOFF_WITNESS
int main(){
 vector<Input> rows;
 Input line;
 while(cin>>line[0]){
  for(int k=1;k<7;k++){cin>>line[k];test(bool(cin));}
  rows.push_back(line);
 }
 vector<string> answers(rows.size());
#if defined(KIRCHHOFF_OPENMP)
 #if !defined(_OPENMP)
  #error "OpenMP support requested but not enabled by the compiler"
 #endif
 #pragma omp parallel for schedule(dynamic)
#endif
 for(int i=0;i<(int)rows.size();i++)answers[i]=one(rows[i]);
 for(auto& s:answers)cout<<s<<"\n";
}
#endif
