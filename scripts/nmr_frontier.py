"""Independent exact checks for the three WaveLib NMR models. Python stdlib."""
from fractions import Fraction as F
from itertools import product


def path(a, errors):
    t = q = 0
    scaled = 0
    n = len(errors)
    pulses = [(2*i+1)*a+x for i, x in enumerate(errors)] + [2*n*a]
    for i, x in enumerate(pulses):
        if x < t:
            return None
        p = q + (-1)**i * (x-t)
        scaled += (x-t)*(q*q+q*p+p*p)
        t, q = x, p
    return None if q else scaled  # three times integral


def jitter():
    tested = 0
    for n in range(1, 9):
        for a, delta in [(1, 1), (2, 1), (3, 2), (1, 2)]:
            e = min(a, delta)
            forecast = 2*n*a**3 + 2*a*n*(n*n-1)*e**2 - (n % 2)*6*(n-1)*(a-e)*e**2
            m = n//2
            sign = (-1)**m
            ds = [e*sign]*m + [0]*(n%2) + [-e*sign]*m
            assert path(a, [(-1)**i*x for i,x in enumerate(ds)]) == forecast
            best = 0
            for p in product(range(-delta, delta+1), repeat=n-1):
                last = (-1)**n * sum((-1)**i*x for i,x in enumerate(p))
                if abs(last) > delta:
                    continue
                score = path(a, (*p, last))
                if score is not None:
                    tested += 1
                    best = max(best, score)
            assert best == forecast
    print(tested, "ordered globally refocused schedules")


def mixtures():
    tested = 0
    for m in range(1, 22):
        for r in (F(1,2), F(2,3), F(4,5), F(9,10), F(99,100)):
            c = [F(1)]
            for k in range(2*m-1):
                # Multiply by (r^k - x).
                c = [a*r**k-b for a,b in zip(c+[0],[0]+c)]
            assert all((-1)**i*x>0 for i,x in enumerate(c))
            for k in range(2*m):
                assert (sum(w*r**((i+1)*k) for i,w in enumerate(c)) == 0) == (k < 2*m-1)
                tested += 1
    print(tested, "exact mixture comparisons")


def drift():
    tested = 0
    for a,T,k,L,e in product((0,1,2),(3,4),(1,3),(0,1,2),(0,1,2)):
        q = F(2*e,T-a)
        w = F(2*e,k*T**3)
        for u,v,z,l in product((-1,0,1),repeat=4):
            assert abs(F(e*(u-v),T-a)-L*l) <= L+q
            assert abs(F(e*(v-z),k*T**3)) <= w
        for i,j in product(range(9),repeat=2):
            t = a+F(i,8)*(T-a)
            b = F(j,8)*k*t**3
            assert abs(e-(t-a)*q) <= e and abs(e-b*w) <= e
            tested += 1
    print(tested, "drift and diffusion grid points")


if __name__ == '__main__':
    jitter()
    mixtures()
    drift()
