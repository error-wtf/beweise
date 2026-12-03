// Exact integer coefficient comparison: count contributions at each product.
#include <cuda_runtime.h>
#include <cstdio>
#include <numeric>
#include <vector>
#define CK(v) do {auto e=(v);if(e!=cudaSuccess){std::fprintf(stderr,"%s\n",cudaGetErrorString(e));return 2;}} while(0)
__device__ int mob(int n){int v=1;for(int p=2;p*p<=n;++p)if(n%p==0){n/=p;v=-v;if(n%p==0)return 0;}return n==1?v:-v;}
__device__ int gcd0(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
__global__ void direct(int A,int B,int d,int* out){int j=blockIdx.x*blockDim.x+threadIdx.x;if(j>=A*B)return;int r=j/B+1,s=j%B+1;if(gcd0(r,s)==1 && gcd0(r*s,d)==1)atomicAdd(out+r*s,mob(r)*mob(s));}
int main(){const int A=311,B=129,d=6,p=5,n=A*B;int *out;CK(cudaMallocManaged(&out,(n+1)*sizeof(int)));CK(cudaMemset(out,0,(n+1)*sizeof(int)));direct<<<(n+255)/256,256>>>(A,B,d,out);CK(cudaGetLastError());CK(cudaDeviceSynchronize());
// CPU inversion in the opposite direction: compute dp and subtract its two shifted boxes.
std::vector<int> mu(A+1),ref(n+1);mu[1]=1;for(int k=1;k<=A;++k)for(int j=2*k;j<=A;j+=k)mu[j]-=mu[k];
for(int r=1;r<=A;++r)for(int s=1;s<=B;++s)if(std::gcd(r,s)==1 && std::gcd(r*s,d*p)==1){int v=mu[r]*mu[s];ref[r*s]+=v;if(p*r<=A)ref[p*r*s]-=v;if(p*s<=B)ref[p*r*s]-=v;}
for(int k=1;k<=n;++k)if(ref[k]!=out[k]){std::fprintf(stderr,"difference at %d\n",k);return 1;}CK(cudaFree(out));std::printf("PASS CPU/dp vs GPU/d: %d integer product coefficients\n",n);}
