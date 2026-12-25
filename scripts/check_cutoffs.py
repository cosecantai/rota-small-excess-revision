"""Independent integer checks for the three cutoffs and the slot bound."""
from fractions import Fraction as Q


def cutoff_cases(maximum, extra, delta, b):
    count = 0
    for n in range(1, maximum + 1):
        for q in range(n // extra + 1):
            k = ((delta * n - q) // (1 + delta)
                 if b is None else (b * n) // 1 - q)
            # k is the largest proposed t. Check both extremal sizes and
            # the discrete total forced if every one of 0,...,k fails.
            assert 0 <= k and k + q <= delta * (n - k), (n, q, k)
            assert 16 * (k + q) <= n or extra == 50, (n, q, k)
            lower = delta * n * (q + k + 1) - (1 + delta) * (k * (k + 1) // 2)
            assert lower >= q * n, (n, q, lower)
            count += 1
    return count


def slot_cases(limit):
    count = 0
    u = 2
    while u <= limit:
        for m in range(max(8, u), limit + 1):
            left = m - u + 1
            assert min(u, left) * m <= (2 * u - 1) * left
            count += 1
        u *= 2
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for extra, delta, bound in [(50, Q(199, 1000), Q(4, 25)),
                                (100, Q(19, 100), Q(1, 16)),
                                (1250, Q(3999, 100000), None)]:
        print(f"q <= n/{extra}:", cutoff_cases(2500, extra, delta, bound), "cases")
    print("Dyadic slot bound:", slot_cases(8192), "cases")
