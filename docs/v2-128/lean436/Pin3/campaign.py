"""Print the exact PIN-3 campaign fraction and a rounded logarithm."""
from decimal import Decimal, localcontext
from fractions import Fraction as R
from hashlib import sha256
import sys

P, U, N = 2**31-1, 2**256, 2**21
f = P**5
a = R((U+f-1)//f, U)
c = a/(1-P*a)
density = (a*f)**10 * (c*f)**3
cost = (R(188190, N-20) + R(15870, P)*density + (8192+54176+99566)*c
        + 2*a + 3*(P*a)**16 + 3*c + R(1,2**679))
g = sum(cost**i for i in range(8))


def campaign(free, n, q, k, p):
    m = 8*(9*N-3+2*(21345+free+3072)+245+64)
    r = q+1369*k+2**28*p
    loss = 8*(R(3,U)+R(21345+free,2**496))+24576*R(U%f,U)**2
    private = n*(R(m*m+200*(1+r+2**28*n),U)+loss)
    bad = (R((n*m)**2+126*n*r,U) + 491*g*n*r/U
           + R(n*24*((N//2)*r*r + 2*(N//2)*r*r + (N-1)*r + N*r*n*m + N*r*r), U**2))
    return private+bad


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(50000)
    value = campaign(8246, 2**20, 2**96, 2**20, 2**20)
    assert R(620900,10**45) < value < R(620901,10**45)
    print("fraction SHA-256 (ASCII numerator/denominator without newline)",
          sha256(str(value).encode()).hexdigest())
    with localcontext() as ctx:
        ctx.prec = 65
        x = Decimal(value.numerator)/Decimal(value.denominator)
        print("cost", Decimal(cost.numerator)/Decimal(cost.denominator))
        print("campaign", x)
        print("bits", -x.ln()/Decimal(2).ln())
    if "--fraction" in sys.argv:
        print(value)
