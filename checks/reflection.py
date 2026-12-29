"""Independent exact tests for the marked recursion and the reflected bound."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, prod
from random import Random

from exact import park
from pairs import marked

PLAIN = (1, 1, 1)


def reverse(w):
    return tuple((b, a, c) for a, b, c in reversed(w))


@cache
def last(w):
    if not w:
        return Q(1)
    return sum((a+i*b)*last(w[:i])*last(w[i+1:])
               for i, (a, b, _) in enumerate(w))/len(w)


@cache
def tiles(w, mode):
    """Z uses the actual exterior, V the interior, P a freely chosen exterior."""
    if not w:
        return Q(1)
    a, b, c = w[0]
    single = {"Z": a, "V": a+b, "P": c}[mode]
    return single * tiles(w[1:], mode) + sum(
        a * w[j][1] * tiles(w[1:j], "V") * tiles(w[j+1:], mode) / (j+1)
        for j in range(1, len(w)))


def direct(hist, w):
    return Q(sum(cnt * prod(row[0 if mask >> k & 1 else 1] for k, row in enumerate(w))
                 for mask, cnt in hist.items()), factorial(len(w)))


def check_signed_weights():
    from collections import Counter
    rng = Random(165)
    for n in range(7):
        hist = Counter(l for word in product(range(n), repeat=n)
                       if (l := park(word)) is not None)
        for _ in range(20):
            w = tuple(tuple(rng.randrange(-3, 4) for _ in range(3)) for _ in range(n))
            assert direct(hist, w) == last(w) == tiles(w, "Z")
            for m in ("P", "V"):
                assert tiles(w, m) == tiles(reverse(w), m)
    print("140 signed color words through length 6: simulator, last split and tiles agree.")


def psd(a):
    """Exact Schur complements, including a zero-diagonal test."""
    assert all(row == list(col) for row, col in zip(a, zip(*a)))
    for k, row in enumerate(a):
        d = row[k]
        assert d >= 0
        if not d:
            assert not any(row[k+1:])
            continue
        for i in range(k+1, len(a)):
            c = a[i][k] / d
            for j in range(k+1, len(a)):
                a[i][j] -= c * row[j]


def check_kernels():
    alphabet = (PLAIN, (1, 0, 1), (1, -2, -1))
    half = [w for n in range(4) for w in product(alphabet, repeat=n)]
    for middle in ((), (PLAIN,)):
        for mode in ("P", "V"):
            def entry(x, y):
                z = tiles(x + middle + reverse(y), mode)
                if middle and mode == "V":
                    z -= tiles(x, mode) * tiles(y, mode)
                return z
            psd([[entry(x, y) for y in half] for x in half])
    print("Four 40 by 40 reflection matrices passed exact positive semidefiniteness tests.")


def check_bound(N=100):
    def p(n, i):
        return Q(marked(n, (i,)), marked(n, ()))

    def normalized(n):
        return Q(marked(n, ()), factorial(n))

    count = 0
    for n in range(4, N+1):
        for i in range(2, n//2+1):
            j = n + 1 - i
            q = p(n, i)
            cov = Q(marked(n, (i, j)), marked(n, ())) - q * p(n, j)
            factor = normalized(j-1) * normalized(n-j) / normalized(n)
            upper = -factor * (q-p(j-1, i))
            assert cov <= upper < 0, (n, i, j)
            if n <= 15:
                w = ((PLAIN,) * (i-1) + ((1-q, -q, 1-q),)
                     + (PLAIN,) * (j-i-1) + ((-q, 1-q, 1-q),) + (PLAIN,) * (n-j))
                assert tiles(w, "P") == normalized(n) * (upper-cov)
                assert tiles(w, "Z") == -normalized(n) * cov
            count += 1
    print(f"{count} reflected pairs through n={N} satisfy the quantitative bound.")
    print("The centered identities agree with the marked counts through n=15.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    check_signed_weights()
    check_kernels()
    check_bound()
