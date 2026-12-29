"""Optional finite pair experiment using last-arrival decompositions, not a proof."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb

from exact import deficit, park


@cache
def marked(n, spots):
    """Count successful words on n spots lucky at least on the specified set."""
    if not spots:
        return 1 if n == 0 else (n + 1)**(n - 1)
    # The last car parks at k. Interleave the complete left and right words.
    # All k preferences <= k work, but only one makes k lucky.
    return sum(comb(n-1, k-1) * (1 if k in spots else k)
               * marked(k-1, tuple(i for i in spots if i < k))
               * marked(n-k, tuple(i-k for i in spots if i > k))
               for k in range(1, n+1))


def split_obstruction():
    """Conditioning on the final occupied spot does not give a sign term by term."""
    n, i, j = 100, 46, 47
    total = marked(n, ())

    def marginal(length, pos):
        return Q(marked(length, (pos,)), marked(length, ()))

    def conditional(pos, k):
        if pos < k:
            return marginal(k-1, pos)
        if pos > k:
            return marginal(n-k, pos-k)
        return Q(1, k)

    w = {k: Q(comb(n-1, k-1) * k * marked(k-1, ()) * marked(n-k, ()), total)
         for k in range(1, n+1)}
    assert sum(w.values()) == 1
    for pos in (i, j):
        assert sum(w[k] * conditional(pos, k) for k in w) == marginal(n, pos)
    between = sum(w[k] * (conditional(i, k) - marginal(n, i))
                  * (conditional(j, k) - marginal(n, j)) for k in w)
    covariance = Q(marked(n, (i, j)), total) - marginal(n, i)*marginal(n, j)
    assert Q(3, 10**6) < between < Q(4, 10**6)
    assert -Q(15, 1000) < covariance < -Q(14, 1000)
    print("n=100, i=46, j=47: 3/10^6 < covariance of conditional means < 4/10^6.")
    print("The unconditional covariance lies strictly between -15/1000 and -14/1000.")


def test(limit=100):
    checked = 0
    for n in range(1, limit+1):
        total = marked(n, ())
        if n <= 7:
            hist = Counter(l for w in product(range(n), repeat=n)
                           if (l := park(w)) is not None)
            assert total == hist.total()
        for i in range(1, n+1):
            assert Q(marked(n, (i,)), total) == Q(i+1, 2*i) - deficit(n, i)
        for i, j in combinations(range(1, n+1), 2):
            joint = marked(n, (i, j))
            if n <= 7:
                mask = (1 << (i-1)) | (1 << (j-1))
                assert joint == sum(c for l, c in hist.items() if l & mask == mask)
            gap = total * joint - marked(n, (i,)) * marked(n, (j,))
            if i == 1:
                assert gap == 0
            else:
                assert gap < 0, (n, i, j, gap)
                checked += 1
    print("Last-arrival counts agree with direct joint counts through n=7.")
    print(f"All marginals agree with the binomial sum through n={limit}.")
    print(f"{checked} triples 2 <= i < j <= n <= {limit}: negative covariance in every case.")
    print("Finite check only. It does not establish general negative association.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use python -O: checks require assertions.")
    test()
    split_obstruction()
