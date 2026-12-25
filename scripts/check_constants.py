"""Exact endpoint tests for the six percent manuscript, sections 1 and 4."""
from fractions import Fraction as Q
a,c,beta,gamma,u = map(Q, ('.06','.03','.2308','.2306','.2602'))
assert 2 * Q('.07') + Q('.1') == Q('.24')
assert 1 - beta > Q('.7691') and gamma < beta
t = u-a
lhs = 1-a/u
rhs = c+(2*u-c*(1+t))*(1+(1-t)*(u-beta)/(t*(u-c)))
assert lhs-rhs > Q('.0078')
assert a/beta**2 < Q('1.13') < 2-c
print("Endpoint slack =", lhs-rhs, "or", float(lhs-rhs))
