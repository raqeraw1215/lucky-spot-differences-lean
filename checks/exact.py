"""Exact finite counterexample search. Uses only the Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def park(word):
    """Simulate the street from scratch. Bit k means that spot k+1 was lucky."""
    occupied = lucky = 0
    for p in word:
        s = p
        while occupied >> s & 1:
            s += 1
        if s == len(word):
            return None
        occupied |= 1 << s
        if s == p:
            lucky |= 1 << s
    return lucky


def deficit(n, j):
    r = n + 1 - j
    return Q(sum(comb(n, k)*j**k*r**(n-1-k) for k in range(j-1)),
             2*j*(n+1)**(n-1))


def poly(x, j):
    return sum(comb(x-1, k)*j**k*(x-j)**(j-2-k) for k in range(j-1))


def enumeration(bound=7):
    hist = {}
    for n in range(1, bound+1):
        counts = Counter()
        fibers = {m: Counter() for m in range(1, n)}
        for w in product(range(n), repeat=n):
            mask = park(w)
            if mask is None:
                continue
            counts[mask] += 1
            # Peel one tail position at a time, retaining the actual subword.
            u = w
            for m in range(n-1, 0, -1):
                if not (mask >> m & 1):
                    break
                assert u.count(m) == 1
                u = tuple(x for x in u if x < m)
                assert len(u) == m and park(u) == mask % (1 << m)
                fibers[m][u] += 1
        hist[n] = counts
        t = counts.total()
        assert t == (n+1)**(n-1)
        p = [Q(sum(c for bits, c in counts.items() if bits >> k & 1), t)
             for k in range(n)]
        for j in range(1, n+1):
            assert p[j-1] == Q(j+1, 2*j)-deficit(n, j), (n, j)
        for m in range(1, n):
            # Check surjectivity and a constant number of preimages per word.
            assert len(fibers[m]) == hist[m].total()
            assert set(fibers[m].values()) == {factorial(n)//factorial(m)}
            # Compare the full distribution of earlier lucky patterns.
            tail = ((1 << n) - (1 << m))
            cond = Counter({b-tail: c for b, c in counts.items() if b & tail == tail})
            assert cond.total() > 0
            assert cond == Counter({b: c*factorial(n)//factorial(m)
                                    for b, c in hist[m].items()})
            for k in range(m):
                pc = Q(sum(c for b, c in cond.items() if b >> k & 1), cond.total())
                assert pc == p[k] == 1 if k == 0 else pc < p[k]
                if m == n-1 and k:
                    assert pc*cond.total()/t - p[k]*p[-1] < 0
        print(f"n={n}: {n**n} words, {t} successful; marginals, subword fibers and tails OK")


def differences(bound=40, order=11):
    tested = 0
    for j in range(2, bound+1):
        for u in range(1, j):
            assert poly(u, j) == u**(u-1)*(u-j)**(j-1-u)
        d = [deficit(n, j) for n in range(j, bound+1)]
        for n, v in enumerate(d, j):
            r = n+1-j
            assert v == Q(r**r*poly(n+1, j), 2*j*(n+1)**(n-1)) > 0
        # At step h the quotients encode exp((-1)^h Delta^h log D).
        q = d
        for h in range(1, min(order, bound-j)+1):
            d = [a-b for a, b in zip(d, d[1:])]
            q = [a/b for a, b in zip(q, q[1:])]
            for n, (a, b) in enumerate(zip(d, q), j):
                assert a > 0 and b > 1, (n, j, h)
                tested += 1
    print(f"All 2 <= j <= n <= {bound}: polynomial and positive deficit OK")
    print(f"{tested} triples with 1 <= h <= {order}, n+h <= {bound}: both signs OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use python -O: checks require assertions.")
    enumeration()
    differences()
