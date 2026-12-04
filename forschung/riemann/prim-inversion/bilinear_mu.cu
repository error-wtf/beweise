// bilinear_mu.cu — GPU twin of bilinear_mu.py: critical-scale signed Moebius bilinear sum
// T(X) = sum_{a,b<=B, ab/X in [1,2]} mu(a)mu(b)/(ab) K(ab/X), K(u) = exp(-((u-1.5)/0.18)^2),
// split into even/odd parity classes of Omega(a)+Omega(b) and the diagonal a=b.
// Tables mu[] (int8) and par[] (uint8) are produced by the Python sieve (B = 2*sqrt(2X)+1).
// Hierarchical summation (thread -> block -> host) keeps double-precision error ~1e-18.
// Workaround for nvcc 12.9 + glibc >= 2.41: glibc's new C23 cospi/sinpi declarations clash with
// CUDA's device functions; the implicit cuda_runtime.h comes from the command line BEFORE these
// lines, so only the glibc declarations are renamed (unused here).
#define cospi cospi_glibc_unused
#define sinpi sinpi_glibc_unused
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
extern "C" __global__ void bilat(const signed char* __restrict__ mu, const unsigned char* __restrict__ par,
                                  long long X, int B, double* __restrict__ out) {
    int a = blockIdx.x + 1;
    if (a > B || mu[a] == 0) return;
    long long bmin = (X + a - 1) / a, bmax = std::min<long long>((2 * X) / a, B);
    if (bmax < bmin) return;
    __shared__ double se[256], so[256];
    double le = 0.0, lo = 0.0;
    double invX = 1.0 / (double)X, ia = 1.0 / (double)a;
    for (long long b = bmin + threadIdx.x; b <= bmax; b += blockDim.x) {
        int mb = mu[b]; if (mb == 0) continue;
        double u = (double)a * (double)b * invX;
        double K = exp(-((u - 1.5) / 0.18) * ((u - 1.5) / 0.18));
        double w = (double)(mu[a] * mb) * ia / (double)b * K;
        if (((par[a] + par[b]) & 1) == 0) le += w; else lo += w;
    }
    se[threadIdx.x] = le; so[threadIdx.x] = lo;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (threadIdx.x < s) { se[threadIdx.x] += se[threadIdx.x + s]; so[threadIdx.x] += so[threadIdx.x + s]; }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        atomicAdd(&out[0], se[0]); atomicAdd(&out[1], so[0]);
        if (a >= bmin && a <= bmax && mu[a] != 0) {
            double u = (double)a * (double)a * invX;
            double K = exp(-((u - 1.5) / 0.18) * ((u - 1.5) / 0.18));
            atomicAdd(&out[2], (double)(mu[a] * mu[a]) * ia * ia * K);
        }
    }
}
int main(int argc, char** argv) {
    if (argc < 4) { printf("usage: bilinear_mu <table.bin> <X> <B>\n"); return 2; }
    long long X = atoll(argv[2]); int B = atoi(argv[3]);
    FILE* f = fopen(argv[1], "rb"); if (!f) { printf("no table\n"); return 2; }
    std::vector<signed char> mu(B + 1); std::vector<unsigned char> par(B + 1);
    size_t r1 = fread(mu.data(), 1, B + 1, f), r2 = fread(par.data(), 1, B + 1, f); fclose(f);
    if (r1 != (size_t)(B + 1) || r2 != (size_t)(B + 1)) { printf("short table %zu %zu\n", r1, r2); return 2; }
    signed char* d_mu; unsigned char* d_par; double* d_out;
    cudaMalloc(&d_mu, B + 1); cudaMalloc(&d_par, B + 1); cudaMalloc(&d_out, 3 * sizeof(double));
    cudaMemcpy(d_mu, mu.data(), B + 1, cudaMemcpyHostToDevice);
    cudaMemcpy(d_par, par.data(), B + 1, cudaMemcpyHostToDevice);
    cudaMemset(d_out, 0, 3 * sizeof(double));
    cudaEvent_t e0, e1; cudaEventCreate(&e0); cudaEventCreate(&e1); cudaEventRecord(e0);
    bilat<<<B, 256>>>(d_mu, d_par, X, B, d_out);
    cudaError_t err = cudaDeviceSynchronize();
    float ms = 0; cudaEventRecord(e1); cudaEventSynchronize(e1); cudaEventElapsedTime(&ms, e0, e1);
    double out[3]; cudaMemcpy(out, d_out, 3 * sizeof(double), cudaMemcpyDeviceToHost);
    double sX = sqrt((double)X), T = out[0] + out[1], O = T - out[2];
    printf("X=%lld B=%d time=%.1fms status=%s\n", X, B, ms, cudaGetErrorString(err));
    printf("sqrtX*even=%+.4f sqrtX*odd=%+.4f sqrtX*T=%+.4f sqrtX*diag=%.4f sqrtX*offdiag=%+.4f\n",
           sX * out[0], sX * out[1], sX * T, sX * out[2], sX * O);
    printf("RAW %.17g %.17g %.17g\n", out[0], out[1], out[2]);
    return 0;
}
