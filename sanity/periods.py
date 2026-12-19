"""Independent numerical check of the compared statements, outside Lean.

For m = 2..M: the least return time of 1/m under T x = rho x - floor(rho x) (exact
coordinates of the orbit in the basis 1, rho, rho^2 with rational entries; each floor
decided from 120-digit values with a margin check), and the order of rho modulo m
(powers of rho reduced modulo m in the basis 1, rho, rho^2, using rho^3 = rho + 1).
Also: the fraction 3/4, whose return time (28) is twice the clock time for 4 (14).
Usage: python3 periods.py [M]   (default 150). Requires mpmath.
"""
import sys
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 120
RHO = mp.findroot(lambda x: x**3 - x - 1, 1.3247)

def val(t):
    return mp.mpf(t[0].numerator) / t[0].denominator + (mp.mpf(t[1].numerator) / t[1].denominator) * RHO \
        + (mp.mpf(t[2].numerator) / t[2].denominator) * RHO**2

def times_rho(t):          # (u, v, w) -> rho * (u + v rho + w rho^2) = w + (u + w) rho + v rho^2
    u, v, w = t
    return (w, u + w, v)

def tick(t):
    s = times_rho(t)
    y = val(s)
    f = mp.floor(y)
    assert min(y - f, f + 1 - y) > mp.mpf(10) ** -100, "floor too close to call"
    return (s[0] - int(f), s[1], s[2])

def return_time(m, cap=10**6, a=1):
    x0 = (F(a, m), F(0), F(0))
    t, k = x0, 0
    while True:
        t, k = tick(t), k + 1
        if t == x0:
            return k
        if k > cap:
            return None

def order(m):
    t, k = (1 % m, 0, 0), 0
    while True:
        u, v, w = t
        t, k = (w % m, (u + w) % m, v % m), k + 1
        if t == (1 % m, 0, 0):
            return k

M = int(sys.argv[1]) if len(sys.argv) > 1 else 150
bad = 0
for m in range(2, M + 1):
    r, o = return_time(m), order(m)
    if r != o:
        bad += 1
        print("MISMATCH", m, r, o)
print(f"m = 2..{M}: least return time of 1/m equals ord_m(rho) in {M - 1 - bad} of {M - 1} cases")
print("first values:", [(m, order(m)) for m in range(2, 13)])

t = (F(3, 4), F(0), F(0))
for _ in range(14):
    t = tick(t)
print("3/4: return time", return_time(4, a=3), "; clock time for 4:", order(4),
      "; T^14(3/4) = %s + %s rho + %s rho^2 = %s" % (t[0], t[1], t[2], mp.nstr(val(t), 20)))
