"""Runner for the GPU twin (bilinear_mu.cu): builds mu/par tables with the Python sieve, compiles with
nvcc, runs under the shared GPU lock, cross-checks against the CPU reference at X = 1e6.
Usage: python3 bilinear_mu_gpu.py <outdir> [X ...]"""
import math, os, subprocess, sys, shutil
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilinear_mu import sieve_mu_omega, bilinear

def main():
    out = sys.argv[1]; Xs = [int(float(x)) for x in sys.argv[2:]] or [10 ** 6, 10 ** 8, 10 ** 9, 4 * 10 ** 9]
    os.makedirs(out, exist_ok=True)
    B = int(2 * math.sqrt(2 * max(Xs))) + 2
    mu, par = sieve_mu_omega(B)
    tab = os.path.join(out, 'mu_table.bin')
    with open(tab, 'wb') as f:
        f.write(mu.astype(np.int8).tobytes()); f.write(par.astype(np.uint8).tobytes())
    exe = os.path.join(out, 'bilinear_mu')
    env = dict(os.environ, TMPDIR=out)
    ccbin = next((g for g in ('/usr/bin/gcc-14', '/usr/bin/gcc-13', '/usr/bin/gcc-12') if os.path.exists(g)), None)
    extra = ['-ccbin', ccbin] if ccbin else ['-allow-unsupported-compiler']
    r = subprocess.run(['/usr/local/cuda/bin/nvcc', '-O3', '-arch=sm_89', *extra, '-o', exe,
                        os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bilinear_mu.cu')],
                       capture_output=True, text=True, env=env)
    print('nvcc exit', r.returncode, r.stderr.strip()[:400])
    if r.returncode: return 2
    for X in Xs:
        Bi = int(2 * math.sqrt(2 * X)) + 1
        lock = os.environ.get('GPU_LOCK', os.path.expanduser('~/.local/state/local-inference/gpu.lock'))
        cmd = ['flock', lock, exe, tab, str(X), str(Bi)]
        p = subprocess.run(cmd, capture_output=True, text=True)
        print(p.stdout.strip())
        if p.returncode: print('run failed', p.returncode, p.stderr[:300])
        if X <= 10 ** 7:
            even, odd, diag = bilinear(X, mu, par)
            print(f'  CPU cross-check: sqrtX*even={math.sqrt(X) * even:+.4f} sqrtX*odd={math.sqrt(X) * odd:+.4f} sqrtX*diag={math.sqrt(X) * diag:.4f}')
    return 0

if __name__ == '__main__':
    sys.exit(main())
