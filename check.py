"""Exact consistency checks. Run with python3 check.py. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def r(d):
    return F(1, 2) - F(1, d)


def concave(count, degree_sum):
    """Largest total r at a fixed sum, by balancing integral degrees."""
    lo, rem = divmod(degree_sum, count)
    require(lo >= 2, "degree range")
    return (count - rem) * r(lo) + rem * r(lo + 1)


def certificate():
    exceptional = []
    sharp = []
    slack = F(1)
    count = 0
    for direct in (False, True):
        for k in range(1 if direct else 2, 14):
            for h in range(14 - k):
                short = k == (1 if direct else 2)
                for z in range(h * (1 + short) + 1):
                    count += 1
                    b = k + h + 2
                    chord = 0 if direct else (3*k)//2 - 2
                    extra = min(k*h, 3*h-z if direct else 6*h-2*z)
                    total = 2*k + 2*chord + extra
                    energy = (3*concave(2, 6+z)+concave(k, total))/2
                    budget = F(2*b, 11)
                    if energy > budget - F(b, 2000):
                        exceptional.append((k, h, z))
                        require(short and z > h, "unexpected exceptional cycle")
                        # Use only the direct edge (if present) and short paths.
                        p = k + z - h
                        terminal = 1-F(4, 6+z)
                        length_two = terminal + 2*r(b-1)
                        parallel = 1/(int(direct)/terminal + p/length_two)
                        currents = [parallel/length_two]*p
                        if direct:
                            currents.append(parallel/terminal)
                        require(sum(currents) == 1 and max(currents) <= F(1, 2),
                                "bad unit flow")
                        energy = terminal + parallel
                    require(energy <= budget, (direct, k, h, z))
                    if energy == budget:
                        sharp.append((k, h, z))
                        # Missing edge between the two common neighbors.
                        require(b == 4 and F(2, 3) <= budget - F(b, 2000), "diamond")
                    else:
                        slack = min(slack, (budget-energy)/b)
    expect = [(k, h, z) for k in (1, 2) for h in range(1, 4)
              for z in range(2*h-1, 2*h+1) if z > h]
    require(count == 963 and sorted(exceptional) == expect and sharp == [(1, 1, 2)], "case list")
    big = (F(2*16, 11)-F(66, 100)-F(16*14, 100))/16
    require(big > F(1, 2000) and slack > F(1, 2000), "uniform slack")
    print(f"{count} parameter triples, {len(expect)} exceptions, "
          f"tight triple {sharp[0]}, other finite slack per vertex >= {slack}")
    # Enumerate abstract cross-edge sets up to 4 by 4 without using diagonals.
    for a in range(1, 5):
        for b in range(1, 5):
            points = [(i, j) for i in range(a) for j in range(b)]
            cap = (3*(a+b))//2-2
            for subset in combinations(points, cap+1):
                require(any((x-u)*(y-v)<0 and abs(x-u)+abs(y-v)>2
                            for (x,y),(u,v) in combinations(subset, 2)),
                        "unexpected cross-edge set")


def zeros(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def inverse(matrix, columns=None):
    """Gauss-Jordan solve for one or more right sides."""
    n = len(matrix)
    if columns is None:
        columns = zeros(n)
        for i in range(n):
            columns[i][i] = F(1)
    a = [list(map(F, row+right)) for row, right in zip(matrix, columns)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        p = a[i][i]
        a[i] = row = [x/p for x in a[i]]
        for j, other in enumerate(a):
            if i != j and other[i]:
                p = other[i]
                a[j] = [x-p*y for x, y in zip(other, row)]
    return [row[n:] for row in a]


def markov(E, d, nonbacktracking, probe=None):
    # Standard forward arcs (previous, current). Directly solve first hits.
    arcs = E + [(v,u) for u,v in E]
    D = len(arcs)
    L = zeros(D)
    for i,(u,v) in enumerate(arcs):
        L[i][i] = 1
        for j,(x,y) in enumerate(arcs):
            if v == x and (not nonbacktracking or y != u):
                L[i][j] -= F(1, d[v]-nonbacktracking)
    Z = inverse([[x+F(1,D) for x in row] for row in L])
    edge = sum(row[i] for i,row in enumerate(Z))-1
    proj = sum(Z[i][j]/d[v] for i,(_,v) in enumerate(arcs)
               for j,(_,w) in enumerate(arcs) if v == w)-1
    hit = []
    for t in range(len(d)):
        keep = [i for i,(_,v) in enumerate(arcs) if v != t]
        sub = [[L[i][j] for j in keep] for i in keep]
        h = inverse(sub, [[1] for _ in keep])
        if probe is not None and t == probe[1]:
            start, _, expected = probe
            val = sum(row[0] for j, row in zip(keep, h) if arcs[j][1] == start)
            require(val/d[start] == expected, "ordered first hit")
        hit.append(sum(row[0] for row in h)/D)
    return edge, proj, hit


def network(E, d, target=None):
    # Solve simultaneously for potentials (one vertex grounded) and currents.
    # The minus sign in the cycle block is absorbed below.
    n, m = len(d), len(E)
    q = n-1
    A = zeros(q+m)
    for j,(u,v) in enumerate(E, q):
        for x,s in [(u,1),(v,-1)]:
            if x != q:
                A[x][j] = A[j][x] = s
            A[j][j] -= F(1,2) if x == target else r(d[x])
    X = inverse(A)
    D = sum(d)
    if target is not None:
        w = [x-D*(i==target) for i,x in enumerate(d)]
        return (sum(w[i]*w[j]*X[i][j] for i in range(q)
                    for j in range(q)) + n-1)/D
    K = sum(d[i]*X[i][i] for i in range(q))
    K -= sum(d[i]*d[j]*X[i][j] for i in range(q) for j in range(q))/D
    tr = K + sum(F(1,x) for x in d) - F(n,D)
    edge = tr + sum(F((x-1)**2,x) for x in d)
    for j,(u,v) in enumerate(E, q):
        c = -X[j][j]
        require(0 <= c <= 3, "cycle bound")
        edge += c*sum(F(d[x]-1,d[x]**2) for x in (u,v))
    return edge, tr


def clique(i, size):
    return list(combinations(range(i, i+size), 2))


def blocks():
    # Enumerate labeled blocks directly, keeping 0 and 1 as ports.
    # The current equations handle zero-resistance edges without division.
    total = 0
    equality = []
    for n in range(3, 6):
        edges = clique(0, n)
        for mask in range(1 << len(edges)):
            E = [e for i,e in enumerate(edges) if (mask >> i) & 1]
            d = [sum(v in e for e in E) for v in range(n)]
            if min(d) < 2:
                continue
            def connected_without(v):
                seen = {int(v == 0)}
                for _ in range(n):
                    for x,y in E:
                        if v not in (x,y) and (x in seen or y in seen):
                            seen.update((x,y))
                return len(seen) == n-1
            if not all(connected_without(v) for v in range(n)):
                continue
            total += 1
            d[0] += 1
            d[1] += 1
            q = n-1
            A = zeros(q+len(E))
            for j,(u,v) in enumerate(E,q):
                A[u][j] = A[j][u] = 1
                if v < q:
                    A[v][j] = A[j][v] = -1
                A[j][j] = -r(d[u])-r(d[v])
            rhs = [[1],[-1]]+[[0] for _ in range(len(A)-2)]
            sol = inverse(A,rhs)
            cost = sol[0][0]-sol[1][0]+r(d[0])+r(d[1])
            require(cost <= F(2*n,11), "two-port resistance")
            if cost == F(2*n,11):
                equality.append(E)
    require(total == 249 and equality == [clique(0,4)], "two-port equality")
    print(f"{total} labeled blocks through order five, only K4 tight")


def escape():
    # The interior includes a forced reflection at a leaf, unequal branch
    # degrees and a chain of degree-two vertices. Ground vertex 0.
    E = [(0,1),(0,2),(1,2),(1,3),(1,4),(2,5),(4,6),(5,7),(6,8)]
    n = 9
    d = [sum(v in e for e in E) for v in range(n)]
    arcs = E + [(v,u) for u,v in E]
    boundary = {0,7,8}
    answers = []
    for nb in [False, True]:
        L = zeros(len(arcs))
        rhs = [[0] for _ in arcs]
        for i,(u,v) in enumerate(arcs):
            L[i][i] = 1
            if v in boundary:
                rhs[i] = [int(v != 0)]
                continue
            next_arcs = [j for j,(x,y) in enumerate(arcs)
                         if v == x and (not nb or y != u or d[v] == 1)]
            for j in next_arcs:
                L[i][j] -= F(1,len(next_arcs))
        sol = inverse(L,rhs)
        p = sum(sol[i][0] for i,(u,v) in enumerate(arcs) if u == 0)/d[0]
        answers.append(p)
        internal = [v for v in range(n) if v not in boundary]
        A = zeros(len(E)+len(internal))
        rhs = [[0] for _ in A]
        for i,(u,v) in enumerate(E):
            for x,s in [(u,1),(v,-1)]:
                A[i][i] += r(d[x]) if nb and x in internal and d[x]>1 else F(1,2)
                if x in internal:
                    j = len(E)+internal.index(x)
                    A[i][j] = A[j][i] = -s
                else:
                    rhs[i][0] += s*int(x != 0)
        curr = inverse(A,rhs)
        require(d[0]*p == -curr[0][0]-curr[1][0], "boundary conductance")
    require(answers == [F(17,58), F(17,24)], "boundary values")
    require(answers[0] <= answers[1] <= 9*answers[0], "escape comparison")
    print(f"escape probabilities, simple {answers[0]}, nonbacktracking {answers[1]}")


def killed_arc_mean(E, d):
    """First hits of single arcs, without a trace or a network formula."""
    arcs = E + [(v, u) for u, v in E]
    total = F(0)
    for target in arcs:
        active = [e for e in arcs if e != target]
        A = zeros(len(active))
        rhs = []
        for i, (u, v) in enumerate(active):
            A[i][i] = d[v] - 1
            rhs.append([d[v] - 1])
            for j, (w, x) in enumerate(active):
                if v == w and x != u:
                    A[i][j] -= 1
        total += sum(row[0] for row in inverse(A, rhs))
    return total / len(arcs)**2


def small_orders():
    """Cover all admissible graphs of orders 4 and 5, up to relabeling."""
    for n in (4, 5):
        edges = clique(0, n)
        seen = set()
        results = []
        for mask in range(1 << len(edges)):
            E = tuple(e for i, e in enumerate(edges) if mask >> i & 1)
            if E in seen:
                continue
            d = [sum(i in e for e in E) for i in range(n)]
            # Min degree two forces connectedness on at most five vertices.
            if min(d) < 2 or max(d) == 2:
                continue
            for p in permutations(range(n)):
                seen.add(tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in E)))
            ke, kv, tr = verify(None, list(E))
            require(ke == killed_arc_mean(list(E), d), "single-arc hits")
            results.append((ke, kv, kv - tr))
        maxima = tuple(map(max, zip(*results)))
        require(len(results) == {4: 2, 5: 10}[n], "graph count")
        expected = {4: (7, F(133, 12), F(7, 4), F(1, 150)),
                    5: (241, F(367, 20), F(13, 5), F(5, 216))}
        require((len(seen), *maxima) == expected[n], "small-order table")
        print(f"n={n}, {len(results)} classes, {len(seen)} labeled graphs, "
              f"maxima E {maxima[0]}, V {maxima[1]}, gap {maxima[2]}")


def bridge_gap():
    """Compare killed and projected means at each internal path target."""
    # A five-clique, three internal vertices, then a triangle.
    E = clique(0, 5) + [(i, i+1) for i in range(4, 8)] + clique(8, 3)
    d = [sum(v in e for e in E) for v in range(11)]
    arcs = E + [(v, u) for u, v in E]
    D = len(arcs)
    A = zeros(D)
    for i, (u, v) in enumerate(arcs):
        for j, (x, y) in enumerate(arcs):
            A[i][j] = int(i == j) + F(1, D) - F(v == x and y != u, d[v]-1)
    Z = inverse(A)
    _, _, hit = markov(E, d, True)
    terms = []
    for t in (5, 6, 7):
        b = [1-F(D*(v == t), d[t]) for _, v in arcs]
        inner = sum(b[i]*Z[i][j]*b[j] for i in range(D) for j in range(D))/D
        term = F(d[t], D)*(hit[t]-inner)
        x, y = sum(d[:t]), sum(d[t+1:])
        require(term == F((x-y)**2, 2*D**2), "bridge gap")
        terms.append(str(term))
    print("Weighted bridge gap terms " + ", ".join(terms))


def verify(name, E):
    E = sorted(tuple(sorted(e)) for e in E)
    n = max(max(e) for e in E)+1
    d = [sum(v in e for e in E) for v in range(n)]
    require(min(d)>=2 and max(d)>2 and len(set(E))==len(E)
            and all(u<v for u,v in E), "invalid test")
    e, tr, hit = markov(E,d,True)
    _, _, sr = markov(E,d,False)
    require((e,tr)==network(E,d), "trace formula")
    for t,v in enumerate(hit):
        require(v == network(E,d,t) and v < sr[t], "first hits")
    kv = sum(x*y for x,y in zip(d,hit))/sum(d)
    bound = sum((1 - F(x, sum(d)))**2 * (1 - F(1, x)) for x in d)
    require(0 <= kv-tr <= bound < n, "projection gap")
    if name:
        print(f"{name:<19} edge {e}    vertex {kv}    projected {tr}")
    return e, kv, tr


def main():
    certificate()
    blocks()
    escape()
    small_orders()
    bridge_gap()
    verify("diamond", clique(0,4)[:-1])
    verify("bow tie", clique(0,3)+clique(2,3))
    verify("subdivided bridge", clique(0,3)+[(2,3),(3,4),(4,5)]+clique(5,3))
    verify("mixed degrees", clique(0,4)+[(0,4),(1,4),(1,5),(5,6),(6,3)])
    verify("one K4 block", clique(0,3)+[(2,3)]+clique(3,4)+[(6,7)]+clique(7,3))
    verify("interrupted chain", clique(0,3)+[(2,3)]+clique(3,4)+[(6,7),(7,8)]
           +clique(8,4)+[(11,12)]+clique(12,3))
    # The stationary comparison cannot be extended to all starting pairs.
    rings = [list(range(6)), [2]+list(range(6,14))]
    edges = [e for a in rings for e in zip(a,a[1:]+a[:1])]
    d = [sum(i in e for e in edges) for i in range(14)]
    _, _, slow = markov(edges,d,True,(0,1,F(49,6)))
    _, _, fast = markov(edges,d,False,(0,1,F(8)))
    require(slow[1] == F(889,90) < F(76,3) == fast[1], "stationary comparison")
    print("Cycles of lengths 6 and 9, start 0, target 1, simple 8, nonbacktracking 49/6")
    # Independent two-port calculation. Four interior potentials, with a
    # unit current entering vertex 0 and exiting 1. Ground vertex 1.
    A = zeros(4)
    for i,j in clique(0,4):
        g = 1/(r(3+(i<2))+r(3+(j<2)))
        A[i][i] += g
        A[j][j] += g
        A[i][j] -= g
        A[j][i] -= g
    A[1] = [0,1,0,0]
    drop = inverse(A, [[1],[0],[0],[0]])[0][0]
    slope = (drop+2*r(4))/4
    leading = slope*F(1,3)*F(2,3)**2/8
    require((drop,slope,leading)==(F(5,22),F(2,11),F(1,297)), "constant")
    # On entering K4 through a stub at 0, solve for exit at the stub at 1.
    states = [(4,0)] + [(u,v) for u in range(4) for v in range(4) if u != v]
    M = zeros(len(states))
    rhs = [[0] for _ in states]
    for i,(prev,v) in enumerate(states):
        allowed = [w for w in range(4) if w not in (prev,v)]
        can_exit = v < 2 and prev != 4
        M[i][i] = len(allowed) + int(can_exit)
        for w in allowed:
            M[i][states.index((v,w))] = -1
        rhs[i][0] = int(can_exit and v == 1)
    p = inverse(M, rhs)[0][0]
    require(p == F(11,19) and (1-p)/p == 4*slope, "K4 transmission")
    print(f"K4 transmission {p}")
    print(f"K4 internal {drop}, total {4*slope}, slope {slope}, leading coefficient {leading}")


if __name__ == "__main__":
    main()
