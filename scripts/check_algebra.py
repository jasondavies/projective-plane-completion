"""Verify algebraic identities and sign estimates for the completion paper."""

from sympy import Poly, Rational, cancel, symbols


def identity(lhs, rhs=0):
    difference = cancel(lhs - rhs)
    assert difference == 0, difference


q, s, u, v, t, z = symbols("q s u v t z")
P, Q, D, E, X = symbols("P Q D E X")
N = q**2 + q + 1


def check_rectangular_bound():
    b, c, h, m, k = symbols("b c h m K")
    p, ell = N-b, N-c
    a = p-(q+1)*c-t
    H = (q+1)*h+P
    B = t+b+c*(c-1)
    identity(a-q*(q-m), q*(m-c)+q+1-b-c-t)
    degree_sum = ell*(ell-1)-(2*q-1)*(q*p+a)+p*q**2
    identity((b+1)*N+2*q*t-degree_sum, 2*b+c*(q+2-c)+t)
    budget = ell*q-(q+c)*a
    identity(budget, (q+c)*B-c*(c-1)**2)
    identity((H**2-ell*H-ell*h*(h-1))/h,
             (q+c)*(h+P-a)+(q+2-c-ell/h)*P+P**2/h-budget)
    w = q+1-c
    identity((h*(h-1)-(2*w-1)*H+ell*w**2).subs(h, a+u),
             q*(B-u)+(b+t-u)**2-c*(c-1)**2-(2*q+1-2*c)*P)
    identity(q*(k+P)+(k+P)**2-(2*q+1-2*c)*P-(q+k)*k,
             (2*k+P+2*c-q-1)*P)
    identity(q*((q+1)*b+t)-b*a, q*(b*c+t)+b*(b+c+t-1))
    identity(m**2-4*(m-1), (m-2)**2)
    identity(m**2-(2*m-1), (m-1)**2)


def check_completion_constants():
    """Verify the estimates at q = 9K, including K = 1 and K = 2."""
    r = Rational(1, 9)
    full = Rational(11, 18)
    loss = Rational(1, 6)
    assert (1+r+r**2)/(1-r) == Rational(91, 72)
    assert Rational(91, 72)**2 <= Rational(5, 3)
    # For m >= 1 write m = 1+t and compare (q+c)/2 with q+2-c-ell/h.
    m = 1+t
    identity(3*(9*m**2+4-3*m)-10*(m+2), 27*t**2+35*t)
    assert 9+4 > 2*Rational(5, 3)*2  # m = 0
    assert 6*r < 1
    assert (1-r/4-full)**2 > (1+r)*r and full > 3*r
    for k in (1, 2):
        # Divide the exceptional-row estimate by q. All losses decrease as q grows.
        order, count = 9*k, k+1
        gap = count-Rational(count*(count-1), 2*order)-k*(1+Rational(1, order))
        assert gap > 0 and gap**2 > Rational(count*k*(order+k), order**2)
    assert Rational(20, 27*27) < loss**2 and 12**2 < 9*27
    assert Rational(3, 2)*(1-r-loss) == Rational(13, 12)

    # Two successive bounds on the smaller difference between distinct sets.
    assert full-loss == Rational(4, 9)
    assert (1+r)*Rational(9, 4) < Rational(8, 5)**2
    assert (1+r)*Rational(8, 5) == Rational(4, 3)**2
    identity((Rational(5, 6)-Rational(5, 8))*9*m**2+1-Rational(13, 5)*m,
             (75*t**2+46*t+11)/40)
    assert (1+r)*Rational(5, 6) < 1

    # Full and nonfull columns, followed by the two polynomial contradictions.
    identity(3*s**2+Rational(3, 2)*z**2-(s+z)**2, (2*s-z)**2/2)
    identity(4*((s-2)*u+u*v/4+z**2-u*(v-1)),
             (4*s-7)*u+4*z**2-3*u*(v-1))
    assert Rational(17, 6) > Rational(5, 6)
    d = 5*q/6+1-7*s/3
    identity(d**2/q, 25*q/36+Rational(5, 3)-35*s/9+(1-7*s/3)**2/q)
    slack = 108*(25*s**2/4+Rational(5, 3)-35*s/9-s**2/2-85*s**2/27)
    identity(slack, 281*s**2-420*s+180)
    identity(slack.subs(s, 1+t), 281*t**2+142*t+41)
    identity(slack-6*(4*s-7)*(11*s-5), 17*s**2+162*s-30)

    # Isolate the large defects, then restore distinct collinear sets.
    assert 1-r-loss*(1+r) > r*(1+r)
    assert full-loss > r and r+loss < 1-r
    assert 2*(1-r) > 1+2*r
    for deletions, start, exponent in [(8, 576, 6), (11, 1089, 7)]:
        assert start == 9*deletions**2 and 3**(exponent-1) < start <= 3**exponent


def check_obstructions():
    r = s**2+1
    w = (s+1)*(s**2+s+1-2*s)+3*(s-1)
    identity(w, s**3+3*s-2)
    identity(r*(s+1)-w, (s-1)**2+2)
    b, c, e = symbols("b c e")
    remaining = (q+1)*(N-b-c-1)+e
    identity(remaining-q*(N-b), q**2-(q+1)*c-b+e)
    identity(remaining+1, (q+1)*(N-b-c)+e-q)
    identity((remaining+1).subs({c: 0, e: b}), (q+1)*(N-b)-(q-b))
    identity(w-s-s**3, 2*s-2)
    margin = (remaining-q*(N-b)).subs({q: s**3, b: s**2, c: s**2, e: w-s})
    identity(margin, s**5*(s-1)+s**2*(s-2)+2*(s-1))
    # The switch needs at least q+1 full rows.
    identity(margin-s**3, s**5*(s-1)-2*s**2+2*s-2)
    assert min(Poly((margin-s**3).subs(s, 2+z), z).coeffs()) > 0
    spare = remaining-q*(N-b)-q
    identity(spare.subs(e, b+c), q*(q-1-c))
    identity(spare.subs({b: 3, c: 2, e: 6}), q**2-3*q+1)
    # Two successive complements, in orders v and v².
    ell = symbols("ell")
    d = v**4-ell
    first = (v+1)*(v**2+v+1-2*(v+1-ell))+3*(v-ell)
    nested = (v**2+1)*(v**4+v**2+1-2*(v**2+ell))+first
    # Check the direct count in Section 6 against the complements used by Lean.
    outside = (v**4-v)*(v**2+1)-(v**2+v+1)*(v**2-v)
    identity(outside, v**6-v**3)
    identity(v**4-v+v+1-ell, d+1)
    identity(nested, outside+2*(v**2-v)*(v+1-ell)+3*(v-ell))
    identity(nested, v**6+v**3+v-ell*(2*v**2-2*v+3))
    identity(2*(nested-v**6-v**2-1),
             (v-1)*(2*v-1)+(v-1-2*ell)*(2*v**2-2*v+3))
    identity((d+1)*(v**2+1)-nested, v**4-v**3+v**2-v+1+ell*(v**2-2*v+2))
    # The switch condition follows from (q+2)d < q².
    switch_gap = v**12-(v**6+2)*d
    assert min(Poly(switch_gap.subs(v, 2+z), z, ell).coeffs()) > 0


def check_one_sided_bound():
    # Deleting short rows preserves strict excess over the affine bound.
    h, k, y, p, m = symbols("h k y p m")
    threshold = q*h+q**2+1
    identity(threshold*(threshold-N)-N*h*(h-1), (h-1)*(q**3+q-(q+1)*h))
    identity(q**3+q-(q+1)*(q**2-q+1), q-1)
    identity((q+1)*(q**2+1)-q*N, 1)
    h = q**2+1-k
    marks = q*h+q**2+1+u
    excess = k+u
    identity(marks-(q+1)*h, excess)
    identity(q*N-marks, q*k-u-1)

    # Counts on the points not joined to the minimum-ratio point.
    size = N-1-q*(q-y)-p
    identity(size, q*(y+1)-p)
    upper = q*size-(h-q+y)*(y+1)-(excess-p)
    lower = (y+2)*(excess-p)
    identity(upper, y*(excess-p)-(y+1)*u-(q-1-y)*(p-y-1))
    identity(y*lower-p*upper,
             y*(excess-p)+(p+y*(y+1))*u+(p-y-1)*(p*(q-1)-y*k))
    identity((q+1)*m-(q+1-(N-m))+1, q*m+q**2+1)
    identity((q+1)*m-t-(q*m+q**2+1), q-(N-m)-t)

    # Equality places the excess on one line of size q+1+k.
    long = q+1+k
    identity((q-1)*long-(h-1), q*k-1)
    identity(q*k-1-(k-1)*long, q-k**2)
    identity(N-long-q*(q-1), q-k)
    identity(size.subs({y: k-1, p: k}), k*(q-1))
    identity(upper.subs({u: 0, y: k-1, p: k}), 0)
    identity(k*(q-1)-k*(q-k), k*(k-1))
    identity((q+1)*(q-1)-(k-1), h-1)
    identity((q+1)*(h-1)+long, q*h+q**2+1)
    identity((q**2-k-k*(q+1)).subs(q, k**2), k*(k-2)*(k**2+k+2)+2*k)

    # Missing pairs, ordinary points and the cost of lines set aside.
    r, a, f, d, e = symbols("r a f d e")
    gap = q+1-r
    identity(r*(q+1)**2-r*(N-r), r*(q+r))
    identity((q+1-f)*(f-r)+r*(q+1)-f-q*f, f*(r-f))
    identity((q-f-a)*(gap-1+f)-q*(gap-1), f*(r-f)-a*(gap-1+f))
    identity(2*d*(q+1+gap)-d*(d-1)+2*e+2*(d*(q+1)-e),
             d*(4*q+5+2*gap-d))
    identity(2*r*(q+1)-r*(q+r), r*(q+2-r))
    identity(4*u*(u+1)+1, (2*u+1)**2)
    # Test both cases of the secant count using the least permitted degrees.
    for order in range(2, 256):
        for j in range(1, (2*order-3)//3):
            on = max(3, (order+j-1)//j)
            off = max(j+1, on)
            near = j+1
            far = order-near
            assert near*on*(on-1)+far*off*(off-1) >= order**2


check_rectangular_bound()
check_completion_constants()
check_obstructions()
check_one_sided_bound()
print("Counting identities and completion constants verified.")
