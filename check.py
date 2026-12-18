"""Independent finite regression tests for the shuffle constructions."""

from itertools import product
from random import Random


def transition(S, letter):
    f, g = letter
    return {(f[i], j) for i, j in S} | {(i, g[j]) for i, j in S}


def read(S, word):
    for letter in word:
        S = transition(S, letter)
    return S


def orbit_cycle(n):
    return [0] + [1 + i % (n - 1) for i in range(1, n)]


def alphabet(m, n):
    P = (orbit_cycle(m), [2] + [0] * (n - 1))
    Q = ([0] * m, orbit_cycle(n))
    Y = ([2, 0] + list(range(2, m)), [0, 0] + list(range(2, n)))
    return P, Q, Y


def rotate_to(a, b, d):
    assert a and b
    return (b - a) % (d - 1)


def full_cross(P, Q, Y, m, n):
    grid = set(product(range(m), range(n)))
    S = read({(0, 0)}, [P] + [Q] * (n - 2) + [Y, Q] + [P] * (m - 1))
    assert all((0, j) in S for j in range(n))
    assert all((i, j) in S for i in range(m) for j in (0, 2))
    for j in range(1, n):
        q = rotate_to(j, 2, n)
        S = read(S, [Q] * q + [P] + [Q] * ((-q) % (n - 1)))
        assert all((i, j) in S for i in range(m))
    assert S == grid
    return S


def delete_targets(S, removed, letters, m, n):
    P, Q, Y = letters
    for i, j in sorted(removed):
        p, q = rotate_to(i, 1, m), rotate_to(j, 1, n)
        expected = S - {(i, j)}
        S = read(S, [P] * p + [Q] * q + [Y]
                 + [Q] * ((-q) % (n - 1)) + [P] * ((-p) % (m - 1)))
        assert S == expected, (m, n, i, j)
    return S


def separates(S, T, i, j, letters, m, n):
    P, Q, Y = letters
    w = [P] * rotate_to(i, 1, m) + [Q] * rotate_to(j, 1, n) + [Y]
    for U in (S, T):
        assert ((0, 1) in read(U, w)) == ((i, j) in U)


def closure(seed, successors):
    seen = {seed}
    pending = [seed]
    while pending:
        for x in successors(pending.pop()):
            if x not in seen:
                seen.add(x)
                pending.append(x)
    return seen


def check_operands(letters, m, n):
    for k, size, final in ((0, m, 0), (1, n, 1)):
        maps = [x[k] for x in letters]
        for x in range(size):
            assert len(closure(x, lambda v: [a[v] for a in maps])) == size
        for x, y in product(range(size), repeat=2):
            if x == y:
                continue
            pairs = closure((x, y), lambda v: [(a[v[0]], a[v[1]]) for a in maps])
            assert any((i == final) != (j == final) for i, j in pairs)


def check_obstruction(T, f, g, n):
    maximal_source = {(i, j) for i in range(n) for j in range(n)
                      if (f[i], j) in T and (i, g[j]) in T}
    image = transition(maximal_source, (f, g))
    uncovered = {(i, j) for i, j in T
                 if not any(f[k] == i and (k, g[j]) in T for k in range(n))
                 and not any(g[l] == j and (f[i], l) in T for l in range(n))}
    assert uncovered == T - image
    for i, j in T:
        if i not in f:
            assert j in {g[l] for l in range(n) if (f[i], l) in T} or (i, j) in uncovered


def main():
    rng = Random(20261218)
    targets = distinguish = 0
    for m in range(3, 13):
        for n in range(3, 13):
            letters = alphabet(m, n)
            check_operands(letters, m, n)
            full = full_cross(*letters, m, n)
            free = [(i, j) for i in range(1, m - 1) for j in range(1, n) if j != 2]
            for _ in range(8):
                A, B = ({z for z in free if rng.randrange(3) == 0} for _ in range(2))
                S = delete_targets(full, A, letters, m, n)
                T = delete_targets(full, B, letters, m, n)
                targets += 2
                if A != B:
                    separates(S, T, *min(A ^ B), letters, m, n)
                    distinguish += 1
    for n in range(2, 13):
        for _ in range(128):
            f, g = ([rng.randrange(n) for _ in range(n)] for _ in range(2))
            T = {(i, j) for i in range(n) for j in range(n) if rng.randrange(2)}
            check_obstruction(T, f, g, n)
    print(f"Ternary construction: {targets} targets, {distinguish} distinguishing words, "
          "and all 200 operands strongly connected and minimal.")
    print("Incoming-edge identity and omitted-row test: 1408 exact finite checks.")


if __name__ == "__main__":
    main()
