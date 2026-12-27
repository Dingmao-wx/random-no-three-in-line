"""Exact pair diagnostics for small regular linear hypergraphs, Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations


def phi(x):
    return F((x - 1)**2, 1 + x)


def score(x):
    return F(x - 1, 1 + x)


class Host:
    """Vertices are the integers 0,...,N-1. Each edge is listed once."""

    def __init__(self, N, edges):
        self.N = N
        self.V = frozenset(range(N))
        self.B = [set() for _ in self.V]
        self.edge = {}
        self.edges = []
        for row in edges:
            row = tuple(row)
            e = frozenset(row)
            if len(e) != len(row) or len(e) < 3 or not e <= self.V:
                raise ValueError("bad edge")
            if self.edges and len(e) != len(self.edges[0]):
                raise ValueError("nonuniform")
            for x, y in combinations(e, 2):
                if (x, y) in self.edge:
                    raise ValueError("repeated pair")
                self.edge[x, y] = self.edge[y, x] = e
                self.B[x].add(y)
                self.B[y].add(x)
            self.edges.append(e)
        if not self.edges or len(set(map(len, self.B))) != 1:
            raise ValueError("positive regular degree required")
        self.q = len(self.edges[0]) - 1
        self.d = len(self.B[0])
        self.D = self.d // self.q
        self.A = {(x, y): F(N * len(self.B[x] & self.B[y]), self.d**2)
                  for x, y in combinations(range(N), 2)}
        self.beta = sum(map(phi, self.A.values())) / len(self.A)

    def parameters(self, m):
        if not isinstance(m, int) or not 0 < m < self.N:
            raise ValueError("need 0 < m < N")
        p = F(m, self.N)
        mu = m * (1 - p**self.q)**self.D
        h = self.d * p**(self.q - 1) / self.N
        kappa = self.N * h**2
        zeta = self.beta + 1 / (1 + kappa)
        return dict(p=p, mu=mu, h=h, kappa=kappa, beta=self.beta,
                    zeta=zeta, s=mu**2 * h * zeta)

    def witnesses(self, x, y):
        """Return the shift and multigraph in equation (11)."""
        if self.q != 2 or x == y or x not in self.V or y not in self.V:
            raise ValueError("need two different anchors of a triple system")
        counts = Counter()
        for z in self.B[x] & self.B[y]:
            e, f = self.edge[x, z], self.edge[y, z]
            if e != f:
                counts[(e | f) - {x, y, z}] += 1
        return int(y in self.B[x]), counts

    def killers(self, prefix):
        """Keys are live isolates, including those without any current killer."""
        prefix = tuple(prefix)
        S = frozenset(prefix)
        if len(S) != len(prefix) or not S <= self.V:
            raise ValueError("invalid prefix")
        K = {x: set() for x in S}
        for e in self.edges:
            missing = e - S
            if not missing:
                for x in e:
                    K.pop(x, None)
            elif len(missing) == 1:
                for x in e & K.keys():
                    K[x].update(missing)
        return K

    def observed(self, prefix):
        """Map each unordered survivor pair to (C, C/kappa, g, phi)."""
        prefix = tuple(prefix)
        kappa = self.parameters(len(prefix))["kappa"]
        K = self.killers(prefix)
        for x, y in combinations(sorted(K), 2):
            c = len(K[x] & K[y])
            u = c / kappa
            yield (x, y), (c, u, score(u), phi(u))
