"""Exact certificates for repeating a finite list of packing columns.

For nonnegative integer columns a_j the target is k times the all-ones
vector. A certificate either separates that target or proves the gcd of
the feasible positive k. The verifier uses integer arithmetic only.
"""
from fractions import Fraction as F
from math import gcd, lcm


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def _clear(row):
    den = lcm(*(x.denominator for x in row))
    return [int(x*den) for x in row], den


class _Simplex:
    """Revised simplex with Bland's rule and a temporary identity basis."""
    def __init__(self, columns, dim):
        self.dim, self.n = dim, len(columns)
        # Short sparse columns, dense basis inverse.
        self.a = [tuple((i, x) for i, x in enumerate(col) if x) for col in columns]
        self.a.extend(((i, 1),) for i in range(dim))
        self.basis = list(range(self.n, self.n+dim))
        self.inv = [[F(i == j) for j in range(dim)] for i in range(dim)]
        self.rhs = [F(1)]*dim

    def product(self, row, j):
        return sum(row[i]*x for i, x in self.a[j])

    def pivot(self, r, j, direction):
        b = direction[r]
        self.basis[r] = j
        self.inv[r] = [x/b for x in self.inv[r]]
        self.rhs[r] /= b
        for i, c in enumerate(direction):
            if c and i != r:
                self.rhs[i] -= c*self.rhs[r]
                self.inv[i] = [x-c*y for x, y in zip(self.inv[i], self.inv[r])]

    def maximize(self, cost):
        while True:
            price = [F(0)]*self.dim
            for i, j in enumerate(self.basis):
                if cost[j]:
                    price = [x+cost[j]*y for x, y in zip(price, self.inv[i])]
            # The reduced-cost scan only needs comparisons with integers.
            p, scale = _clear(price)
            enter = next((j for j, value in enumerate(cost)
                          if self.product(p, j) < scale*value), None)
            if enter is None:
                return p
            d = [self.product(row, enter) for row in self.inv]
            _, _, leave = min((self.rhs[i]/v, self.basis[i], i)
                              for i, v in enumerate(d) if v > 0)
            self.pivot(leave, enter, d)

    def feasible(self):
        price = self.maximize([0]*self.n+[-1]*self.dim)
        if sum(price) < 0:
            return price
        # Remove zero artificial variables, allowing dependent equations.
        for i in reversed(range(self.dim)):
            if self.basis[i] < self.n:
                continue
            j = next((j for j in range(self.n) if self.product(self.inv[i], j)), None)
            if j is None:
                del self.inv[i], self.rhs[i], self.basis[i]
            else:
                self.pivot(i, j, [self.product(row, j) for row in self.inv])
        return None

    def face(self):
        """Average feasible points until the unused columns have zero value."""
        cumulative = [F(0)]*self.n
        count = 0
        while True:
            for i, j in enumerate(self.basis):
                cumulative[j] += self.rhs[i]
            count += 1
            price = self.maximize([int(x == 0) for x in cumulative])
            if sum(price) == 0:
                masses, copies = _clear([x/count for x in cumulative])
                return price, masses, copies


def _bezout(a, b):
    """Return nonnegative g and coefficients with sa+tb=g."""
    x, y, u, v = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        x, u = u, x-q*u
        y, v = v, y-q*v
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def _combine(a, x, b, y):
    result = {i: a*v for i, v in x.items() if a*v}
    for i, v in y.items():
        if b*v:
            result[i] = result.get(i, 0)+b*v
            if not result[i]:
                del result[i]
    return result


def _period(columns, active, dim):
    # A basis of the integer column span, keeping the original combinations.
    pool = [(columns[j], {j: 1}) for j in active]
    basis = []
    for i in range(dim):
        pivot = next((k for k, (col, _) in enumerate(pool) if col[i]), None)
        if pivot is None:
            continue
        col, expr = pool.pop(pivot)
        for k, (other, rep) in enumerate(pool):
            if not other[i]:
                continue
            a, b = col[i], other[i]
            if b % a == 0:
                pool[k] = ([y-b//a*x for x, y in zip(col, other)],
                           _combine(1, rep, -(b//a), expr))
            else:
                d, s, t = _bezout(a, b)
                pool[k] = ([a//d*y-b//d*x for x, y in zip(col, other)],
                           _combine(a//d, rep, -(b//d), expr))
                col = [s*x+t*y for x, y in zip(col, other)]
                expr = _combine(s, expr, t, rep)
        basis.append((i, col, expr))
    # Express a single target. Its denominators give the repetition gcd.
    residual = [F(1)]*dim
    coeff = []
    for i, col, _ in basis:
        c = residual[i]/col[i]
        coeff.append(c)
        residual = [x-c*y for x, y in zip(residual, col)]
    if any(residual):
        raise ArithmeticError("target outside the supported column span")
    nums, g = _clear(coeff)
    signed = [0]*len(columns)
    for z, (_, _, expr) in zip(nums, basis):
        for i, v in expr.items():
            signed[i] += z*v
    # A linear congruence proving the reverse divisibility.
    d, dual = g, []
    for x in nums:
        d, s, t = _bezout(d, x)
        dual = [s*v for v in dual]+[t]
    if d != 1:
        raise ArithmeticError("nonminimal common denominator")
    test = [F(0)]*dim
    for value, (i, col, _) in reversed(list(zip(dual, basis))):
        test[i] = (value-dot(test, col))/col[i]
    residues, modulus = _clear(test)
    return g, signed, [x % modulus for x in residues], modulus


def _column_data(columns, dim):
    return (type(dim) is int and dim > 0
            and all(len(col) == dim and any(col)
                    and all(type(x) is int and x >= 0 for x in col) for col in columns))


def _valid(columns, dim, cert):
    if not _column_data(columns, dim):
        return False
    def vector(v, d):
        return len(v) == d and all(type(x) is int for x in v)
    price = cert["price"]
    if not vector(price, dim):
        return False
    costs = [dot(price, col) for col in columns]
    if cert["feasible"] is False:
        return sum(price) < 0 and all(v >= 0 for v in costs)
    if cert["feasible"] is not True or sum(price) != 0:
        return False
    g, copies = cert["period"], cert["copies"]
    residues, modulus = cert["residues"], cert["modulus"]
    if not (all(type(x) is int and x > 0 for x in (g, copies, modulus))
            and vector(residues, dim) and modulus//gcd(modulus, sum(residues)) == g):
        return False
    sums, signed = [0]*dim, [0]*dim
    active = set()
    for j, x, z in cert["terms"]:
        if (not all(type(v) is int for v in (j, x, z)) or j in active
                or not 0 <= j < len(columns) or x <= 0):
            return False
        active.add(j)
        if costs[j] != 0 or dot(residues, columns[j]) % modulus:
            return False
        for i, value in enumerate(columns[j]):
            sums[i] += value*x
            signed[i] += value*z
    return (all(cost > 0 for j, cost in enumerate(costs) if j not in active)
            and sums == [copies]*dim and signed == [g]*dim)


def verify(columns, dim, cert):
    """Check a certificate without the simplex or column reduction."""
    try:
        return _valid(columns, dim, cert)
    except (KeyError, TypeError, ValueError, IndexError, ZeroDivisionError):
        return False


def balance(columns, dim):
    """Target (1,...,1) in a finite collection of nonzero packing columns."""
    if not _column_data(columns, dim):
        raise ValueError("need nonzero nonnegative integer columns")
    solver = _Simplex(columns, dim)
    failure = solver.feasible()
    if failure is not None:
        cert = dict(feasible=False, price=failure)
    else:
        price, masses, copies = solver.face()
        active = [j for j, v in enumerate(masses) if v]
        g, signed, residues, modulus = _period(columns, active, dim)
        cert = dict(feasible=True, price=price, copies=copies, period=g,
                    residues=residues, modulus=modulus,
                    terms=[[j, masses[j], signed[j]] for j in active])
    if not verify(columns, dim, cert):
        raise ArithmeticError("repetition certificate failed")
    return cert


def threshold(cert):
    """A sufficient size for unconditional realization of a multiple.

    This concerns freely interchangeable copies, before helper masks.
    """
    if not cert["feasible"]:
        raise ValueError("no positive repetition")
    return cert["copies"]**2*cert["period"]*sum(abs(z) for _, _, z in cert["terms"])


def realize(columns, dim, cert, k):
    """Produce nonnegative multiplicities for a sufficiently large multiple.

    Smaller requests may succeed too. Failure below the threshold is
    inconclusive unless k fails the divisibility test.
    """
    if not verify(columns, dim, cert) or not cert["feasible"]:
        raise ValueError("need a verified feasible certificate")
    if type(k) is not int or k <= 0 or k % cert["period"]:
        raise ValueError("request a positive multiple of the period")
    g, size = cert["period"], cert["copies"]
    u, v = divmod(k//g, size)
    counts = [0]*len(columns)
    for j, x, z in cert["terms"]:
        counts[j] = g*u*x+v*z
    if any(x < 0 for x in counts):
        if k >= threshold(cert):
            raise ArithmeticError("violation of the padding guarantee")
        return None
    if any(sum(c*col[i] for c, col in zip(counts, columns)) != k for i in range(dim)):
        raise ArithmeticError("batch totals disagree")
    return counts
