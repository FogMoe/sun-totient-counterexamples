# Counterexample search for Zhi-Wei Sun's totient-exponent prime conjectures (OEIS A234309, A234337, A234344,
# A234347, A234359, A234361, A234388).  For each n, list every admissible k with its candidate value; report n with no prime.
import sys, time
from gmpy2 import mpz, is_prime
from multiprocessing import Pool
N = int(sys.argv[1]); LO = int(sys.argv[2]) if len(sys.argv) > 2 else 2
only = set(sys.argv[3].split(',')) if len(sys.argv) > 3 else None
phi = list(range(N + 1))
for i in range(2, N + 1):
    if phi[i] == i:
        for j in range(i, N + 1, i): phi[j] -= phi[j] // i
sig = [0] * (N + 1)
for i in range(1, N + 1):
    for j in range(i, N + 1, i): sig[j] += i
def two(a, b): return (mpz(1) << a) + (mpz(1) << b) - 1
# name -> (n_min, function n -> iterable of (sizekey, cachekey, thunk))
def F(name, n):
    if name == '309i':   # 2<k<=n/2 : 2^phi(k)+2^phi(n-k)-1
        for k in range(3, n // 2 + 1):
            a, b = sorted((phi[k], phi[n - k])); yield b, ('t', a, b), lambda a=a, b=b: two(a, b)
    elif name == '309iia':  # 0<k<n : 2^k+2^phi(n-k)-1
        for k in range(1, n):
            a, b = sorted((k, phi[n - k])); yield b, ('t', a, b), lambda a=a, b=b: two(a, b)
    elif name == '309iib':  # 0<j<n : 2^sigma(j)+2^phi(n-j)-1
        for k in range(1, n):
            a, b = sorted((sig[k], phi[n - k])); yield b, ('t', a, b), lambda a=a, b=b: two(a, b)
    elif name[:3] == '337':  # a in 2,3,4 ; 0<k<n-2 : a^k + a^(phi(n-k)/2) - 1
        a = int(name[4:])
        for k in range(1, n - 2):
            e = phi[n - k] // 2; yield max(k, e), ('p', a, min(k, e), max(k, e)), lambda k=k, e=e: mpz(a) ** k + mpz(a) ** e - 1
    elif name == '344':  # 0<k<n : 2^(phi(k)/2) + 3^(phi(n-k)/2), both exponents integral
        for k in range(3, n - 2):
            x, y = phi[k] // 2, phi[n - k] // 2; yield max(x, 2 * y), ('m', x, y), lambda x=x, y=y: (mpz(1) << x) + mpz(3) ** y
    elif name[:3] == '359':  # 2<k<n-2 : a^phi(k) + a^(phi(n-k)/2) - 1
        a = int(name[4:])
        for k in range(3, n - 2):
            x, y = phi[k], phi[n - k] // 2; yield max(x, y), ('p', a, min(x, y), max(x, y)), lambda x=x, y=y: mpz(a) ** x + mpz(a) ** y - 1
    elif name == '361':  # 0<k<n : 2^(phi(k)/2)*3^(phi(n-k)/4)+1, both exponents integral
        for k in range(3, n):
            if phi[n - k] % 4: continue
            x, y = phi[k] // 2, phi[n - k] // 4; yield x + 2 * y, ('q', x, y), lambda x=x, y=y: (mpz(3) ** y << x) + 1
    elif name in ('388i', '388ii'):  # n=k+m, k,m>0 : 2^k(2^phi(m)-1) +/- 1
        s = 1 if name == '388i' else -1
        for k in range(1, n):
            e = phi[n - k]; yield k + e, (name, k, e), lambda k=k, e=e: (((mpz(1) << e) - 1) << k) + s
NMIN = {'309i': 6, '309iia': 2, '309iib': 2, '337_2': 4, '337_3': 4, '337_4': 4, '344': 6, '359_2': 6, '359_3': 6, '359_4': 6,
        '359_5': 6, '359_6': 6, '359_7': 18, '359_8': 6, '361': 8, '388i': 2, '388ii': 3}
cache = {}
def work(args):
    name, lo, hi = args; res = []
    for n in range(lo, hi):
        if n < NMIN[name]: continue
        found = None; t = 0
        for _, key, th in sorted(F(name, n), key=lambda z: z[0]):
            ck = (name[:3],) + key if key[0] != 't' else key
            r = cache.get(ck)
            if r is None:
                v = th(); r = bool(v > 1 and is_prime(v, 1)); cache[ck] = r
            t += 1
            if r: found = key; break
        if found is None: res.append((name, n, t))
    return name, lo, res
if __name__ == '__main__':
    import os
    t0 = time.time(); names = [x for x in NMIN if not only or x in only]; step = 20
    donef = 'sunfam_done.txt'; hitf = 'sunfam_hits.txt'
    done = set(l.strip() for l in open(donef)) if os.path.exists(donef) else set()
    jobs = [(nm, lo, min(lo + step, N + 1)) for lo in range(LO, N + 1, step) for nm in names if f"{nm} {lo}" not in done]
    print("jobs", len(jobs), flush=True)
    with Pool(int(os.environ.get('NPROC', os.cpu_count()))) as p, open(donef, 'a') as df, open(hitf, 'a') as hf:
        for name, lo, res in p.imap_unordered(work, jobs, chunksize=1):
            for r in res:
                hf.write(f"NOWITNESS {r[0]} n={r[1]} cands={r[2]}\n"); hf.flush()
            df.write(f"{name} {lo}\n"); df.flush()
    print("done", N, f"{time.time()-t0:.0f}s", flush=True)
