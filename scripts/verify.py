"""Exact online MMS certificates. Run with Python 3 and no third-party packages."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


# Preorder after the first (20,20) good goes to the first agent. Each pair
# specifies an offer. A dot invokes the completion oracle. Mirror if necessary.
PREFIX_TREE = """
20,28 64,40 . . 1,1 1,2 2,5 4,12 4,12 4,12 4,12 64,12 . . . . . . 2,2 2,7 2,7
2,7 2,7 2,7 2,7 2,7 2,7 64,7 . . . . . . . . . . 16,1 . 16,1 . 16,1 . 16,1 . .
2,2 2,5 3,10 3,10 3,10 3,10 3,10 64,10 . . . . . . . 1,1 1,1 1,1 1,1 1,5 1,1 1,1
1,4 1,5 1,5 1,5 1,5 1,5 1,5 1,5 1,5 1,5 64,5 . . . . . . . . . . . . . . . . . .
16,1 . 16,1 . 16,1 . 16,1 . . 8,2 1,1 1,8 1,8 1,8 1,8 1,8 1,8 1,8 1,8 . . . . .
. . . . 8,1 . 8,1 . 8,1 . 8,1 . 8,1 . 8,1 . 8,1 . 8,64 . . 19,3 . 19,3 . 19,64 .
. 3,2 3,5 3,11 3,11 3,11 2,6 3,11 64,11 . . . 1,4 1,4 1,5 1,5 1,5 64,5 . . . . .
. . . . . 16,2 . 16,2 . 16,2 . 16,64 . . 4,1 16,3 . 16,3 . 16,3 . 16,64 . . 20,4
. 20,4 . 20,64 . .
"""


def subset_bits(row):
    bits = 1
    for value in row:
        bits |= bits << value
    return bits


def two_mms(row):
    half = sum(row) // 2
    return (subset_bits(row) & ((1 << (half + 1)) - 1)).bit_length() - 1


def private_pads(row, share):
    total = sum(row)
    bits = subset_bits(row)
    splits = (s for s in range(total + 1) if bits & (1 << s))
    pairs = ((max(0, share - s), max(0, share - total + s)) for s in splits)
    return min(pairs, key=lambda p: (sum(p), p))


def last_shared(row, share):
    if sum(row) < share:
        return share, share - sum(row)
    return next(x for x in range(share + 1) if two_mms(row + (x,)) == share), 0


def goods_tree():
    tokens = iter(PREFIX_TREE.split())

    def parse():
        token = next(tokens)
        if token != '.':
            return tuple(map(int, token.split(','))), parse(), parse()
        return None

    tree = parse()
    assert next(tokens, None) is None
    share, cap = 64, 40
    stats = Counter()
    depths = []

    def walk(node, rows, own):
        if node is not None:
            item, left, right = node
            new_rows = tuple(row + (x,) for row, x in zip(rows, item))
            return max(walk(left, new_rows, (own[0] + item[0], own[1])),
                       walk(right, new_rows, (own[0], own[1] + item[1])))
        assert all(two_mms(row) <= share for row in rows)
        pads = [private_pads(row, share) for row in rows]
        padded = [u + sum(p) for u, p in zip(own, pads)]
        if min(padded) <= cap:
            kind = 'private'
            best = min(padded)
            extra = sum(bool(x) for p in pads for x in p)
            final_rows = [row + p for row, p in zip(rows, pads)]
        else:
            kind = 'shared'
            closing = [last_shared(row, share) for row in rows]
            final_rows = [row + p for row, p in zip(rows, closing)]
            padded = [u + pad for u, (_, pad) in zip(own, closing)]
            best = max(min(padded[i] + closing[i][0], padded[1-i]) for i in (0, 1))
            extra = 1 + sum(bool(pad) for _, pad in closing)
        # Zeros from padding intended for the other agent do not affect MMS.
        assert all(two_mms(row) == share for row in final_rows)
        assert best <= cap
        stats[kind] += 1
        depths.append(len(rows[0]) + extra)
        return best

    value = walk(tree, ((20,), (20,)), (20, 0))
    print('Two-agent adaptive goods tree (both mirror images)')
    print(f'  private leaves={2*stats["private"]}, shared leaves={2*stats["shared"]}, '
          f'maximum complete length={max(depths)}')
    print(f'  MMS={share}, best guaranteed minimum on tree={value}, ratio={F(value,share)}')
    print(f'  improvement over 12/19={F(12,19)-F(value,share)}')


def harmonic(n):
    return sum((F(1, j) for j in range(1, n+1)), F(0))


def weight_sum(n, a):
    return sum(a / (i - (i-1)*a) for i in range(1, n+1))


def exact_information():
    print('All-agent deterministic bounds; algorithmic lower root isolated on a 1/1000000 grid')
    for n in range(2, 6):
        lo, hi = 0, 10**6
        while hi-lo > 1:
            mid = (lo+hi)//2
            if weight_sum(n, F(mid, 10**6)) <= 1:
                lo = mid
            else:
                hi = mid
        assert weight_sum(n, F(lo, 10**6)) < 1 < weight_sum(n, F(hi, 10**6))
        upper = F(5, 8) if n == 2 else 1 / harmonic(n)
        print(f'  n={n}: {lo}/1000000 < a_n < {hi}/1000000; upper={upper}')


def matrix_value(matrix, row_weights, column_weights):
    """Check both zero-sum LPs at the supplied probability vectors."""
    assert min(row_weights + column_weights) >= 0
    assert sum(row_weights) == sum(column_weights) == 1
    lower = min(sum(x * y for x, y in zip(row_weights, col)) for col in zip(*matrix))
    upper = max(sum(x * y for x, y in zip(row, column_weights)) for row in matrix)
    assert lower == upper
    return lower


def best_suffix(prefix, suffix, target):
    """Best count and best min for identical rows, including optimal routing."""
    @lru_cache(None)
    def solve(loads, j):
        if j == len(suffix):
            return sum(v >= target for v in loads), min(loads)
        choices = []
        for i, load in enumerate(loads):
            if i and load == loads[i-1]:
                continue
            new = list(loads)
            new[i] += suffix[j]
            choices.append(solve(tuple(sorted(new)), j+1))
        return tuple(map(max, zip(*choices)))
    return solve(tuple(sorted(prefix)), 0)


def hidden_splits(n, k, unit):
    small = 2*(k-1)
    target = unit
    assert target > small
    scenarios = [(target-j, target-(small-j)) + (target,)*(n-2) for j in range(k)]
    # The first suffix value reveals the scenario. Sorting the two seeded loads
    # and reserving the other n-2 agents for unit goods attains the lower matrix.
    allocations = [tuple(sorted((j, small-j) + (0,)*(n-2))) for j in range(k)]
    count_matrix, min_matrix = [], []
    for row_id, loads in enumerate(allocations):
        outcomes = [best_suffix(loads, suffix, target) for suffix in scenarios]
        count_matrix.append([c for c, _ in outcomes])
        min_matrix.append([F(v, target) for _, v in outcomes])
        assert count_matrix[-1] == [n-1+int(row_id == j) for j in range(k)]
    uniform = [F(1, k)]*k
    count = matrix_value(count_matrix, uniform, uniform)
    # Check the same dual against EVERY integral prefix load multiset.
    for loads in combinations_with_replacement(range(small+1), n):
        if sum(loads) == small:
            outputs = [best_suffix(loads, suffix, target) for suffix in scenarios]
            assert sum(c for c, _ in outputs) <= k*count
            if k == 2 and unit == 3:
                assert sum(F(v, unit) for _, v in outputs) <= k*F(5, 6)
    if k == 2 and unit == 3:
        return count, matrix_value(min_matrix, uniform, uniform)
    return count, None


def matrix_strategy(matrix, maximize):
    """Enumerate basic probability vectors with binding payoff constraints."""
    actions, scenarios = len(matrix), len(matrix[0])
    for size in range(1, min(actions, scenarios)+1):
        for support in combinations(range(actions), size):
            for tight in combinations(range(scenarios), size):
                equations = [[F(1)]*size + [F(0), F(1)]]
                for j in tight:
                    equations.append([F(matrix[i][j]) for i in support] + [F(-1), F(0)])
                for col in range(size+1):
                    pivot = next((i for i in range(col, size+1) if equations[i][col]), None)
                    if pivot is None:
                        break
                    equations[col], equations[pivot] = equations[pivot], equations[col]
                    equations[col] = [x/equations[col][col] for x in equations[col]]
                    for i in range(size+1):
                        if i != col:
                            factor = equations[i][col]
                            equations[i] = [x-factor*y for x,y in zip(equations[i],equations[col])]
                else:
                    weights = [F(0)]*actions
                    for k,i in enumerate(support):
                        weights[i] = equations[k][-1]
                    value = equations[-1][-1]
                    payoffs = [sum(x*y for x,y in zip(weights, c)) for c in zip(*matrix)]
                    if min(weights) >= 0 and (min(payoffs) >= value if maximize else max(payoffs) <= value):
                        yield value, weights


def token_demand_game(n):
    # n identical tokens of size 1/(2n); the remaining n goods are >1/2
    # for these small n except at the endpoint 1/2, where a pair still suffices.
    target = 2*n
    profiles = [row for row in combinations_with_replacement(range(n+1), n) if sum(row) == n]
    scenarios = []
    for h in range(1, min(n, 3)+1):
        q, rem = divmod(n,h)
        demand = [h]*q + ([rem] if rem else [])
        demand += [0]*(n-len(demand))
        scenarios.append(tuple(target-v for v in demand))
    matrix = []
    for profile in profiles:
        matrix.append([best_suffix(profile, tail, target)[0] for tail in scenarios])
    lower, row = max(matrix_strategy(matrix, True), key=lambda result: result[0])
    upper, col = min(matrix_strategy(list(zip(*matrix)), False), key=lambda result: result[0])
    assert lower == upper == matrix_value(matrix, row, col)
    print(f'  n={n}: three-scale game={lower}; row={",".join(map(str,row))}; '
          f'column={",".join(map(str,col))}')


def random_games():
    print('Oblivious-input LPs (unrestricted ex-ante utility, restricted realized objectives)')
    for n in (2, 3, 4):
        uniform = [F(1,n)]*n
        # n equal unit goods, rows give all goods to a given agent,
        # columns name the agent whose expected utility is being tested.
        pure = [[n*int(i == j) for j in range(n)] for i in range(n)]
        ex_ante = matrix_value(pure, uniform, uniform)
        count, minimum = hidden_splits(n, 2, 3)
        larger, _ = hidden_splits(n, 5, 17)
        print(f'  n={n}: ex-ante={ex_ante}, pathwise full count={(n+1)//2}, '
              f'K=2 count={count}, K=2 expected min={minimum}, K=5 count={larger}')
    print('  unrestricted oblivious expected full count: n=2 -> 1; n=3 -> 2; n=4 -> [2,3]')

    print('Token-demand count LPs (prefix profiles in ascending lexicographic order)')
    for n in (2, 3, 4, 5):
        token_demand_game(n)
    asymptotic = 1-(harmonic(3)-1)/6
    assert asymptotic == F(31,36)
    print(f'  three-scale uniform dual: unrestricted asymptotic count/n <= {asymptotic}')


@lru_cache(None)
def chore_mms(n, sorted_row):
    """Exact minimum makespan via integer capacity bisection and bin feasibility."""
    jobs = sorted_row
    def fits(capacity):
        @lru_cache(None)
        def place(t, free):
            if t == len(jobs):
                return True
            for j, space in enumerate(free):
                if space < jobs[t] or (j and free[j-1] == space):
                    continue
                after = free[:j] + (space-jobs[t],) + free[j+1:]
                if place(t+1, tuple(sorted(after))):
                    return True
            return False
        return place(0, (capacity,)*n)
    lo, hi = max(jobs)-1, sum(jobs)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if fits(mid):
            hi = mid
        else:
            lo = mid
    return hi


def published_chore_tree(n):
    # Ordinary rows cost 1/2 on all 2n chores. Distinguish only the exceptional
    # unknown row. Recipients with equal ordinary loads are interchangeable.
    @lru_cache(None)
    def walk(counts, row, first, burden):
        if max(counts) >= 3 or (first and burden > first) or len(row) == 2*n:
            # All remaining padding, if any, can go to the exceptional row for zero.
            share = chore_mms(n, tuple(sorted(row, reverse=True)))
            return max(F(max(counts), 2), F(burden, share))
        if len(row) == 2*n-1:
            assert first and counts == (2,)*(n-1)
            value = 2*first
        else:
            # Double all costs of the exceptional row to keep H/2 integral.
            value = first//2 if first else 2**(1+len(row))
        new = row + (value,)
        choices = [walk(counts, new, first or value, burden+value)]
        for j, count in enumerate(counts):
            if j == 0 or count != counts[j-1]:
                more = counts[:j] + (count+1,) + counts[j+1:]
                choices.append(walk(tuple(sorted(more)), new, first, burden))
        return min(choices)
    return walk((0,)*(n-1), (), 0, 0)


def serial_witness(n, j, sigma):
    outside = n-j
    cap_star = (n+(j-1-outside)*sigma)/j
    cap = cap_star - F(1,100)
    load = cap-sigma+F(1,200)
    # In any live row, at most j loads and outside+1 large jobs appear.
    slack = n-j*load-(outside+1)*sigma
    assert slack > 0 and 0 < load < cap < load+sigma
    divisions = 1 + int(n*load/slack) + int(load/sigma)
    micro = load/divisions
    assert micro <= sigma and n*micro < slack
    # Prefill the bins for large jobs, pack microchores, and split each
    # remaining gap into sufficiently small private filler items.
    for retired in range(j):
        large = min(retired+1, outside+1)
        space = [1-sigma]*large + [F(1)]*(n-large)
        remaining = divisions*(retired+1)
        for b in range(n):
            use = min(remaining, space[b]//micro)
            space[b] -= use*micro
            remaining -= use
        assert remaining == 0 and min(space) >= 0
        assert sum(space)+large*sigma+(retired+1)*load == n
        for gap in space:
            pieces = max(1, -(-gap//sigma))
            assert gap/pieces <= sigma
    return cap_star


def threshold_probes():
    print('Unrestricted chore brackets and Algorithm 3 threshold witnesses')
    for n in (4,5):
        value = published_chore_tree(n)
        assert value == F(3,2)
        print(f'  published 2n-chore adversary: n={n}, exact best-response factor={value}')
    for n, k in ((4,3), (5,4), (6,4), (6,5), (7,5), (8,5)):
        j = (n+2)//2
        lower = max(F(n,k), F(3,2))
        upper = 2 - F(1,j)
        # Distinct minimum for each designated target during its group of
        # microchores. Uniform block partition certifies MMS at the end.
        threshold = upper - F(1,100)
        grid = 10000
        pieces = int((threshold-1)*grid) + 1
        own = F(1, grid)
        other = own + F(1, grid*grid)
        total_pieces = j*pieces
        largest_small_bin = ((total_pieces+j-2)//(j-1))*other
        assert largest_small_bin <= 1
        assert threshold-1 < pieces*own <= threshold
        assert pieces*own + 1 > threshold
        assert (n-j+1)+(j-1) == n
        assert min(max(F(n,h),2-F(1,h)) for h in range(1,k+1)) == upper
        small_cap = F(1,4)
        small_bound = F(n,k)+F(2*k-1-n,k)*small_cap
        assert serial_witness(n, k, small_cap) == small_bound
        print(f'  n={n} k={k}: [{lower},{upper}], j={j}, fail cap={threshold}, '
              f'microchores={total_pieces}, known singleton cap 1/4 upper={small_bound}')


def interval_template():
    print('Known-interval adversarial template')
    for n in range(2,6):
        f = [(n-1)//t for t in range(1,n)]
        dual = [F(v,sum(f)) for v in f]
        assert sum(dual) == 1 and all(d/h == F(1,sum(f)) for d,h in zip(dual,f))
        print(f'  n={n}: S={sum(f)}, profile and dual={",".join(map(str,dual))}')
    for x in (1,2,3,4):
        Q = x*(x+1)
        # First agent receives x. Refusing the intermediate good for the empty
        # agent would give zero; accepting it leads to these two final rows.
        shares = [two_mms((x,Q,Q)), two_mms((x,1,Q))]
        outcomes = [min(F(x+Q,shares[0]), F(1,shares[1])),
                    min(F(x,shares[0]), F(1+Q,shares[1]))]
        assert shares == [Q, min(Q,x+1)] and max(outcomes) == F(1,x+1)
        print(f'  n=2 Q={Q}: optimal first value={x}, subtree optimum={max(outcomes)}')


def interval_allocation_check():
    # Normalized intervals [1,16]. Use eighths as the exact integer input unit.
    q, n, a = 4, 2, F(17,20)
    K = 1+2*a
    r = 1/(1+K*q)
    b, T = 8*a*q*r, 8*q*q*r
    d = 1+(a*K-1)
    weights = [F(1), (d-a)/(d+1)]
    alphabet = (0,1,4,16)
    rows = [(row, two_mms(row)) for row in product(alphabet, repeat=4)]
    valid = [(row, share) for row, share in rows if 8 <= share <= 8*q*q]
    used, checked = set(), 0
    for (left, left_share), (right, right_share) in product(valid, repeat=n):
        load, queue = [0]*n, []
        for value in zip(left,right):
            pending = [i for i in range(n) if load[i] < b]
            active = [i for i in queue if load[i] < T]
            if any(value[i] >= b for i in pending):
                used.add(1)
                h = max(pending, key=lambda i: (value[i], -i))
            elif any(value[i] >= T for i in active):
                used.add(2)
                h = next(i for i in active if value[i] >= T)
            elif pending or active:
                used.add(3)
                scores = [(q*value[i], 1, -i) for i in pending]
                scores.extend((weights[queue.index(i)]*value[i], 0, -i) for i in active)
                h = -max(scores)[2]
            else:
                used.add(4)
                h = 0
            load[h] += value[h]
            if h in pending and load[h] >= b:
                queue.append(h)
        assert load[0] >= left_share*r and load[1] >= right_share*r
        checked += 1
    assert used == {1,2,3,4}
    print(f'  four-arrival exhaustive check at n=2 Q=16: {checked} valid inputs; all four rules used')


def interval_constants():
    universal = F(15, 17)
    penalty = 1 + 2*universal
    beta = universal*penalty - 1
    # Cauchy-Schwarz gives (m+1)/(2*m*(beta+2/3)+8/3).
    # Its numerator minus the required multiple of the denominator
    # is affine in m, with positive slope and positive intercept.
    needed = 2*(1-universal)
    slope = 1 - 2*needed*(beta+F(2,3))
    intercept = 1 - F(8,3)*needed
    assert min(slope, intercept) > 0
    print('Queue-weight interval proof certificates')
    print(f'  universal a={universal}, K={penalty}, slope={slope}, intercept={intercept}')
    choices = {2: F(17,20), 3: F(43,50), 4: F(13,15), 5: F(7,8)}
    for n in (2, 3, 4, 5, 20, 101):
        m = n-1
        a = choices.get(n, universal)
        K = 1+2*a
        d = 1+m*(a*K-1)
        budget = d-m*a
        weights = [(d-i*a)/(d+i) for i in range(n)]
        assert weights[0] == 1 and weights[-1] > 0
        assert weights == sorted(weights, reverse=True) and sum(weights) <= budget
        for i, w in enumerate(weights):
            assert sum(weights) + (m-i)*a <= (d+i)*w
        div_sum = sum(m//i for i in range(1,m+1))
        print(f'  n={n}: a={a}, K={K}, liminf >= {1/(K*m)}, '
              f'limsup <= 1/sqrt({div_sum})')


if __name__ == '__main__':
    goods_tree()
    exact_information()
    random_games()
    threshold_probes()
    interval_template()
    interval_constants()
    interval_allocation_check()
