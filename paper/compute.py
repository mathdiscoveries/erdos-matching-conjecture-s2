#!/usr/bin/env python3
"""Hermetic zero-float recomputation for the s = 2 Erdos Matching Conjecture
manuscript: the constants and table values it emits, the two small board duals
(`dualCertR2`, `dualCertR3`), the rank-one RUP proof (`rupProofEMC1`) and the
Lean receipt counts. The 13 scaled LP dual certificates for r = 4 and r = 5 are
only counted by name here; the Lean kernel checks them.

Reads strictly from staged files under `inputs/lean/` with zero read access
to any `.tex`, `.pdf`, `paper.toml`, or `claims.toml` file.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import itertools
import json
from math import comb
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter, format_tex_int

HERE = Path(__file__).resolve().parent
LEAN_IN = HERE / 'inputs' / 'lean'


def box_witness_check() -> tuple[int, int]:
    """Direct execution of the Section 1 Instant Witness Check box."""
    def a_fn(n: int, r: int, ell: int) -> int:
        return sum(
            comb(3 * ell - 1, i) * comb(n - 3 * ell + 1, r - i)
            for i in range(ell, r + 1)
        )

    def h_fn(r: int, j: int) -> int:
        q, m = r - j, 3 * j - 1
        return (
            a_fn(3 * r + 1, r, j)
            - comb(m, j) * comb(2 * q, q)
            + comb(m, j - 1) * (q + 2)
            + comb(m, j - 2)
        )

    assert a_fn(25, 8, 3) < h_fn(8, 2) < a_fn(25, 8, 2)
    return h_fn(8, 2) - a_fn(25, 8, 3), a_fn(16, 5, 1)


def frankl_a(n: int, r: int, ell: int) -> int:
    """|A_l(n, r)|: r-subsets E of [n] with |E & [3l-1]| >= l."""
    return sum(
        comb(3 * ell - 1, i) * comb(n - 3 * ell + 1, r - i)
        for i in range(ell, r + 1)
    )


def hybrid_closed(r: int, j: int) -> int:
    """Closed-form |H_{r,j}| from Section 3 (binom(2, -1) = 0)."""
    q, m = r - j, 3 * j - 1
    tail = comb(m, j - 2) if j >= 2 else 0
    return (
        frankl_a(3 * r + 1, r, j)
        - comb(m, j) * comb(2 * q, q)
        + comb(m, j - 1) * (q + 2)
        + tail
    )


def star_two(n: int, r: int) -> int:
    return comb(n, r) - comb(n - 2, r)


def prefix(sorted_set: tuple[int, ...], m: int) -> int:
    return sum(1 for x in sorted_set if x <= m)


def in_raney(sorted_set: tuple[int, ...], r: int) -> bool:
    count = 0
    for m in range(1, 3 * r + 2):
        if m in sorted_set:
            count += 1
        if 3 * count > m:
            return False
    return True


def choose_lists(n: int, r: int) -> list[list[int]]:
    return [list(c) for c in itertools.combinations(range(n), r)]


def top_suffix_len(r: int, s: list[int]) -> int:
    sset = set(s)
    total = 0
    for z in s:
        if all((y < z) or (y in sset) for y in range(3 * r)):
            total += 1
    return total


def is_raney_board(r: int, s: list[int]) -> bool:
    return all(3 * k + 2 <= s[k] for k in range(r))


def parse_board_dual_cert(text: str, name: str) -> dict:
    pat = (
        rf'def\s+{re.escape(name)}\s*:\s*BoardDualCert\s+(\d+)\s+where\s*'
        r'(.*?)(?:\n\s*\n|\ntheorem\s)'
    )
    m = re.search(pat, text, re.S)
    assert m is not None, f'could not parse {name}'
    r = int(m.group(1))
    body = m.group(2)

    def parse_field(field: str, arity: int) -> list[tuple[int, ...]]:
        fm = re.search(rf'{field}\s*:=\s*\[(.*?)\]', body, re.S)
        assert fm is not None, f'missing field {field} in {name}'
        tuples = []
        for raw in re.findall(r'\(([\d,\s]+)\)', fm.group(1)):
            vals = tuple(int(x.strip()) for x in raw.split(','))
            assert len(vals) == arity
            tuples.append(vals)
        return tuples

    return {
        'name': name,
        'r': r,
        'ubTerms': parse_field('ubTerms', 2),
        'covTerms': parse_field('covTerms', 3),
        'partTerms': parse_field('partTerms', 4),
    }


def verify_board_dual_cert(cert: dict, expected_r: int, expected_target: int) -> dict:
    r = cert['r']
    assert r == expected_r
    sets = choose_lists(3 * r, r)
    n_sets = len(sets)
    assert n_sets == comb(3 * r, r)

    ub = cert['ubTerms']
    cov = cert['covTerms']
    part = cert['partTerms']
    for idx, mult in ub:
        assert 0 <= idx < n_sets and mult >= 1
    for u, v, mult in cov:
        assert 0 <= u < n_sets and 0 <= v < n_sets and mult >= 1
        su, sv = sets[u], sets[v]
        assert all(su[k] <= sv[k] for k in range(r))
    for a, b, c, mult in part:
        assert 0 <= a < n_sets and 0 <= b < n_sets and 0 <= c < n_sets and mult >= 1
        sa, sb, sc = set(sets[a]), set(sets[b]), set(sets[c])
        assert sa.isdisjoint(sb) and sa.isdisjoint(sc) and sb.isdisjoint(sc)

    obj = sum(m for _, m in ub) + sum(2 * m for _, _, _, m in part)
    assert obj == expected_target

    raney_count = 0
    active_count = 0
    tight_cols = 0
    for idx, s in enumerate(sets):
        if is_raney_board(r, s):
            raney_count += 1
            continue
        active_count += 1
        wt = 1 + top_suffix_len(r, s)
        lhs = (
            sum(m for i, m in ub if i == idx)
            + sum(m for _, v, m in cov if v == idx)
            + sum(
                m * ((a == idx) + (b == idx) + (c == idx))
                for a, b, c, m in part
            )
        )
        rhs = sum(m for u, _, m in cov if u == idx)
        assert wt + rhs <= lhs
        if wt + rhs == lhs:
            tight_cols += 1

    first_avoider = list(range(2, r + 2))
    start_idx = sets.index(first_avoider)
    if r == 2:
        sub_cov = [(4, 8), (7, 8)]
        sub_part = [(4, 7, 9)]
        sub_gale: list[tuple[int, int]] = []
    else:
        sub_cov = [(43, 44), (44, 46), (51, 52), (52, 53)]
        sub_part = [(27, 43, 49), (8, 47, 69), (18, 48, 51), (25, 39, 53)]
        sub_gale = [(43, 47), (43, 69), (27, 48), (18, 43), (39, 43), (25, 46)]

    cov_pairs = {(u, v) for u, v, m in cov if m > 0}
    part_triples = {(a, b, c) for a, b, c, m in part if m > 0}
    for pair in sub_cov:
        assert pair in cov_pairs
    for tri in sub_part:
        assert tri in part_triples
    for u, v in sub_gale:
        assert all(sets[u][k] <= sets[v][k] for k in range(r))

    vars_idx = sorted(
        {start_idx}
        | {i for pair in sub_cov + sub_gale for i in pair}
        | {i for tri in sub_part for i in tri}
    )
    sols = 0
    for bits in itertools.product((0, 1), repeat=len(vars_idx)):
        x = dict(zip(vars_idx, bits))
        if (
            x[start_idx] == 1
            and all(x[v] == x[u] for u, v in sub_cov)
            and all(x[v] <= x[u] for u, v in sub_gale)
            and all(x[a] + x[b] + x[c] == 2 for a, b, c in sub_part)
        ):
            sols += 1
    assert sols == 0
    return {
        'n_sets': n_sets,
        'raney': raney_count,
        'active': active_count,
        'tight_cols': tight_cols,
        'ub': len(ub),
        'cov': len(cov),
        'part': len(part),
        'terms': len(ub) + len(cov) + len(part),
        'obj': obj,
        'sols': sols,
    }


def shift_sorted(i: int, j: int, b: tuple[int, ...]) -> list[int]:
    return sorted([x for x in b if x != j] + [i])


def build_shifted_emc_cnf(r: int):
    n = 3 * r + 1
    sets = [tuple(c) for c in choose_lists(n, r)]
    target = comb(n, r) - comb(3 * r - 1, r) + 1 if r >= 1 else 1
    clauses = []
    for b in sets:
        bset = set(b)
        for j in b:
            for i in range(j):
                if i not in bset:
                    clauses.append([
                        (False, ('mem', b)),
                        (True, ('mem', tuple(shift_sorted(i, j, b)))),
                    ])
    for a in sets:
        aset = set(a)
        for b in sets:
            if aset.isdisjoint(b):
                ab = aset | set(b)
                for c in sets:
                    if ab.isdisjoint(c):
                        clauses.append([
                            (False, ('mem', a)),
                            (False, ('mem', b)),
                            (False, ('mem', c)),
                        ])
    if target > 0:
        for k in range(1, target + 1):
            clauses.append([(False, ('cnt', 0, k))])
        for i, si in enumerate(sets):
            for k in range(1, target + 1):
                clauses.append([
                    (False, ('cnt', i + 1, k)),
                    (True, ('cnt', i, k)),
                    (True, ('mem', si)),
                ])
                if k >= 2:
                    clauses.append([
                        (False, ('cnt', i + 1, k)),
                        (True, ('cnt', i, k)),
                        (True, ('cnt', i, k - 1)),
                    ])
        clauses.append([(True, ('cnt', len(sets), target))])
    return clauses, len(sets), target


def neg_lit(lit):
    return (not lit[0], lit[1])


def is_rup(db, clause) -> bool:
    assign = set(neg_lit(l) for l in clause)
    if any(neg_lit(l) in assign for l in assign):
        return True
    for _ in range(len(db) + 1):
        changed = False
        for c in db:
            if any(l in assign for l in c):
                continue
            unassigned = [l for l in c if neg_lit(l) not in assign]
            if not unassigned:
                return True
            if len(unassigned) == 1:
                u = unassigned[0]
                if neg_lit(u) in assign:
                    return True
                if u not in assign:
                    assign.add(u)
                    changed = True
        if not changed:
            return False
    return False


def check_rup_proof(cnf, proof) -> bool:
    db = list(cnf)
    for c in proof:
        if not is_rup(db, c):
            return False
        if len(c) == 0:
            return True
        db.insert(0, c)
    return False


def tokenize_lean_expr(s: str) -> list[str]:
    tokens = []
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch == '-' and i + 1 < n and s[i + 1] == '-':
            j = s.find('\n', i)
            i = n if j == -1 else j + 1
        elif ch in '[](),⟨⟩':
            tokens.append(ch)
            i += 1
        elif ch.isdigit():
            j = i
            while j < n and s[j].isdigit():
                j += 1
            tokens.append(s[i:j])
            i = j
        elif ch == '.' or ch.isalpha() or ch == '_':
            j = i + 1
            while j < n and (s[j].isalnum() or s[j] in '_.'):
                j += 1
            tokens.append(s[i:j])
            i = j
        else:
            raise ValueError(f'unexpected char {ch!r}')
    return tokens


class LeanRUPParser:
    def __init__(self, tokens: list[str], n: int):
        self.tokens = tokens
        self.pos = 0
        self.n = n

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def eat(self, expected=None):
        tok = self.peek()
        assert tok is not None
        if expected is not None:
            assert tok == expected
        self.pos += 1
        return tok

    def parse_fin(self) -> int:
        self.eat('⟨')
        val_tok = self.eat()
        assert val_tok.isdigit()
        val = int(val_tok)
        assert 0 <= val < self.n
        self.eat(',')
        depth = 1
        while depth > 0:
            t = self.eat()
            if t == '⟨':
                depth += 1
            elif t == '⟩':
                depth -= 1
        return val

    def parse_list(self, elem_fn):
        self.eat('[')
        items = []
        if self.peek() != ']':
            items.append(elem_fn())
            while self.peek() == ',':
                self.eat(',')
                if self.peek() == ']':
                    break
                items.append(elem_fn())
        self.eat(']')
        return items

    def parse_var(self):
        grouped = self.peek() == '('
        if grouped:
            self.eat('(')
        ctor = self.eat()
        if ctor in ('.mem', 'EMCVar.mem'):
            elems = self.parse_list(self.parse_fin)
            var = ('mem', tuple(elems))
        elif ctor in ('.cnt', 'EMCVar.cnt'):
            var = ('cnt', int(self.eat()), int(self.eat()))
        else:
            raise ValueError(ctor)
        if grouped:
            self.eat(')')
        return var

    def parse_lit(self):
        grouped = self.peek() == '('
        if grouped:
            self.eat('(')
        ctor = self.eat()
        pol = ctor in ('.pos', 'Lit.pos')
        assert pol or ctor in ('.neg', 'Lit.neg')
        var = self.parse_var()
        if grouped:
            self.eat(')')
        return (pol, var)

    def parse_proof(self):
        proof = self.parse_list(lambda: self.parse_list(self.parse_lit))
        assert self.peek() is None
        return proof


def parse_rup_proof_emc(sat_text: str, name: str = 'rupProofEMC1'):
    m = re.search(
        rf'def\s+{re.escape(name)}\s*:\s*List\s*\(Clause\s*\(EMCVar\s*(\d+)\)\)\s*:=\s*(.*?)'
        r'(?=\n\s*\n|\n/--|\ntheorem\s|\ndef\s|\nabbrev\s|\Z)',
        sat_text,
        re.S,
    )
    assert m is not None
    return LeanRUPParser(tokenize_lean_expr(m.group(2)), int(m.group(1))).parse_proof()


def parse_first_avoider(sat_text: str) -> list[int]:
    m2 = re.search(
        r'def\s+firstAvoiderList16_5\s*:\s*List\s*\(Fin\s*16\)\s*:=\s*(.*?)'
        r'(?=\n\s*\n|\n/--|\ntheorem\s|\ndef\s|\nabbrev\s|\Z)',
        sat_text,
        re.S,
    )
    assert m2 is not None
    parser = LeanRUPParser(tokenize_lean_expr(m2.group(1)), 16)
    avoider = parser.parse_list(parser.parse_fin)
    assert parser.peek() is None
    return avoider


def frankl_slices(r: int, ell: int):
    def c(n: int, k: int) -> int:
        return comb(n, k) if k >= 0 else 0
    q = r - ell
    fwd = c(3 * ell - 1, ell) * c(3 * q - 1, q)
    rev = (
        3 * c(3 * ell - 1, ell - 1) * c(3 * q - 1, q - 1),
        c(3 * ell - 1, ell - 1) * c(3 * q - 1, q - 2),
        c(3 * ell - 1, ell - 2) * c(3 * q - 1, q - 1),
    )
    return fwd, rev


def main() -> None:
    em = Emitter()

    # 1. Execute Section 1 instant witness box directly
    em.check('instant_witness_box', box_witness_check() == (3653, 2366))

    # 2. Diagonal values and Table 1
    d_vals = [star_two(3 * r + 1, r) for r in range(1, 6)]
    em.check('diag_rhs_r1_5', d_vals == [2, 11, 64, 385, 2366])
    em.emit('d1_val', d_vals[0])
    em.emit('d2_val', d_vals[1])
    em.emit('d3_val', d_vals[2])
    em.emit('d4_val', d_vals[3])
    em.emit('d5_val', d_vals[4], tex=f'{d_vals[4]:,}'.replace(',', '{,}'))

    m15 = comb(14, 5)
    c16_5 = comb(16, 5)
    c13_4 = comb(13, 4)
    psi4_t = star_two(13, 4) + 1
    psi5_t = star_two(16, 5) + 1
    em.check('m15_5_2_exact', m15 == 2002)
    em.check('c16_5_exact', c16_5 == 4368)
    em.check('c13_4_exact', c13_4 == 715)
    em.check('psi4_psi5_t', psi4_t == 386 and psi5_t == 2367)
    em.emit('m15_5_2', m15, tex=f'{m15:,}'.replace(',', '{,}'))
    em.emit('c16_5', c16_5)
    em.emit('c13_4', c13_4)
    em.emit('psi4_t', psi4_t)
    em.emit('psi5_t', psi5_t)
    em.emit('r4_j2_cap', star_two(13, 4) - 1)
    em.emit('r5_j2_cap', star_two(16, 5) - 1)

    tbl_vals = {n: max(m15, star_two(n, 5)) for n in range(14, 23)}
    want_tbl = {
        14: 2002, 15: 2002, 16: 2366, 17: 3185, 18: 4200,
        19: 5440, 20: 6936, 21: 8721, 22: 10830,
    }
    em.check('table1_exact', tbl_vals == want_tbl)
    em.check('crossover_n16', star_two(15, 5) < m15 < star_two(16, 5))

    rows_tex = []
    left_ns = [14, 15, 16, 17, 18]
    right_ns = [19, 20, 21, 22, None]
    for ln, rn in zip(left_ns, right_ns):
        lv = format_tex_int(tbl_vals[ln])
        if rn is not None:
            rv = format_tex_int(tbl_vals[rn])
            rows_tex.append(f'{ln} & {lv} & uncond. & {rn} & {rv} & uncond. \\\\')
        else:
            rows_tex.append(f'{ln} & {lv} & uncond. & & & \\\\')
    em.emit_table('tbl_r5_values', '\n'.join(rows_tex))

    # 3. Direct enumerations at (16,5), (25,8), (19,6)
    a1 = hm = 0
    e0 = {3, 4, 5, 6, 7}
    for e in itertools.combinations(range(1, 17), 5):
        s = set(e)
        a1 += 1 in s or 2 in s
        hm += 1 in s or (2 in s and bool(s & e0)) or s == e0
    em.check('enum_16_5', a1 == 2366 and hm == 2241 and hm == star_two(16, 5) - comb(9, 4) + 1)
    em.emit('hm_16_5', hm)

    h82 = a3 = a2 = 0
    for e in itertools.combinations(range(1, 26), 8):
        c5, c8, c13 = prefix(e, 5), prefix(e, 8), prefix(e, 13)
        a2 += c5 >= 2
        a3 += c8 >= 3
        h82 += (c5 >= 2 and c13 >= 3) or c13 >= 8
    em.check('enum_25_8', (a2, a3) == (frankl_a(25, 8, 2), frankl_a(25, 8, 3)) and h82 == hybrid_closed(8, 2))
    h82_surp = h82 - a3
    em.check('h82_refutes', a3 < h82 < a2 and h82_surp == 3653)
    em.emit('h82_surplus', h82_surp)

    h61 = b2 = b1 = 0
    for e in itertools.combinations(range(1, 20), 6):
        c2, c5, c9 = prefix(e, 2), prefix(e, 5), prefix(e, 9)
        b1 += c2 >= 1
        b2 += c5 >= 2
        h61 += (c2 >= 1 and c9 >= 2) or c9 >= 6
    em.check('enum_19_6', h61 == hybrid_closed(6, 1) and b2 < h61 < b1 and h61 - b2 == 140)
    em.emit('h61_surplus', h61 - b2)

    # 4. Raney counts and LP weights (exact Fraction arithmetic)
    for r in range(0, 6):
        z = sum(in_raney(e, r) for e in itertools.combinations(range(1, 3 * r + 2), r))
        em.check(f'raney_card_r{r}', (r + 1) * z == comb(3 * r + 1, r))
    for r in (4, 5):
        total = Fraction(0)
        for e in itertools.combinations(range(1, 3 * r + 2), r):
            if 1 in e:
                total += 1
            elif not in_raney(e, r):
                total += Fraction(1, 2)
        closed = Fraction(r * (2 * r + 1), (r + 1) * (3 * r + 1)) * comb(3 * r + 1, r)
        em.check(f'raney_star_r{r}', total == closed and total > star_two(3 * r + 1, r))

    r = 7
    ramp = Fraction(0)
    raw_ramp = Fraction(0)
    z7_count = 0
    z7_s5 = 0
    for e in itertools.combinations(range(1, 3 * r + 2), r):
        s = prefix(e, 2 * r + 2)
        raw_val = Fraction(s - 2, r - 2) if s > 2 else Fraction(0)
        raw_ramp += raw_val
        if in_raney(e, r):
            z7_count += 1
            assert s <= 5
            if s == 5:
                z7_s5 += 1
                assert 17 not in e
        else:
            ramp += raw_val
    z5_card = comb(16, 5) // 6
    z7_s5_bound = z5_card * comb(5, 2)
    unfilt_7 = (
        Fraction(2 * r * r - 4 * r - 2, (r - 2) * (3 * r + 1)) * comb(3 * r + 1, r)
        + Fraction(2 * r + 2, r - 2)
    )
    sub_bound = Fraction(2, 5) * z7_count + Fraction(1, 5) * z7_s5_bound
    ramp_lb_7 = unfilt_7 - sub_bound
    a1_22_7 = star_two(22, 7)
    em.check(
        'ramp_r7_exact',
        z5_card == 728
        and z7_s5_bound == 7280
        and z7_count == 21318
        and z7_s5 == 5096
        and raw_ramp == unfilt_7 == Fraction(527152, 5)
        and sub_bound == Fraction(49916, 5)
        and ramp_lb_7 == Fraction(477236, 5)
        and ramp == Fraction(484984, 5)
        and ramp >= ramp_lb_7 > a1_22_7 == 93024,
    )
    em.emit('z5_card', z5_card)
    em.emit('z7_card', z7_count)
    em.emit('z7_s5_bound', z7_s5_bound)
    em.emit('raw_ramp_7_num', int(unfilt_7 * 5))
    em.emit('sub_bound_7_num', int(sub_bound * 5))
    em.emit('ramp_lb_7_num', int(ramp_lb_7 * 5))
    em.emit('a1_22_7', a1_22_7)

    # 5. All-r identities up to r = 40
    check_r_max = 40
    for r in range(1, check_r_max + 1):
        n = 3 * r + 1
        a1_r = star_two(n, r)
        assert a1_r == frankl_a(n, r, 1)
        assert 3 * (3 * r + 1) * a1_r == (5 * r + 1) * comb(n, r)
        z = Fraction(comb(n, r), r + 1)
        w = Fraction(comb(n, r), 2) + Fraction(comb(3 * r, r - 1), 2) - z * Fraction(1, 2)
        assert w - a1_r == Fraction(r * r - 3 * r - 1, 3 * (r + 1) * (3 * r + 1)) * comb(n, r)
        assert (w > a1_r) == (r >= 4)
        for ell in range(1, r):
            q = r - ell
            lhs = (2 * ell + 1) * (2 * q + 1) * (frankl_a(n, r, ell) - frankl_a(n, r, ell + 1))
            rhs = 3 * (r + 1) * comb(3 * ell - 1, ell - 1) * comb(3 * q - 1, q - 1)
            assert lhs == rhs and rhs > 0
        if r >= 2:
            big_n = comb(3 * r - 2, r - 1)
            assert (2 * r + 1) * 2 * r * a1_r == (5 * r + 1) * (3 * r - 1) * big_n
            gap = (5 * r + 1) * (3 * r - 1) - (2 * r + 1) * (7 * r - 2)
            assert gap == r * r - 5 * r + 1 and (gap > 0) == (r >= 5)
            hm_r = a1_r - comb(2 * r - 1, r - 1) + 1
            sep = hm_r - hybrid_closed(r, 1)
            assert r * sep == comb(2 * r - 2, r - 1) - r * r and (sep > 0) == (r >= 4)
        if r >= 8:
            assert frankl_a(n, r, 3) < hybrid_closed(r, 2) < frankl_a(n, r, 2)
        if r >= 6:
            assert frankl_a(n, r, 2) < hybrid_closed(r, 1) < a1_r
    em.check('identities_r1_40', True)
    em.emit('check_r_max', check_r_max, note='input_param:upper r bound for all-r identity verification')

    # Conjecture H base checks
    h82_delta = frankl_a(25, 8, 2) - frankl_a(25, 8, 3)
    h82_low = comb(5, 2) * comb(12, 6)
    h61_delta = frankl_a(19, 6, 1) - frankl_a(19, 6, 2)
    h61_low = comb(2, 1) * comb(10, 5)
    em.check('conjh_bases', (h82_delta, h82_low) == (12852, 9240) and (h61_delta, h61_low) == (637, 504))
    em.emit('h82_delta', h82_delta)
    em.emit('h82_low', h82_low)
    em.emit('h61_delta', h61_delta)
    em.emit('h61_low', h61_low)

    # Frankl reverse slices at (4, 2)
    _, rev42 = frankl_slices(4, 2)
    em.check('frankl_slices_4_2', rev42 == (75, 5, 5) and sum(rev42) == 85)
    em.emit('rev_slice_42_a', rev42[0])
    em.emit('rev_slice_42_sum', sum(rev42))

    # Diagonal slice windows (r=4, r=5) and Frankl 2013 threshold
    slice_num_4 = (7 * 4 - 2) * comb(3 * 4 - 2, 4 - 1)
    slice_cap_4 = slice_num_4 // (2 * 4)
    slice_num_5 = (7 * 5 - 2) * comb(3 * 5 - 2, 5 - 1)
    slice_cap_5 = slice_num_5 // (2 * 5)
    def frankl_threshold(r_arg: int, s_arg: int) -> int:
        return (2 * s_arg + 1) * r_arg - s_arg

    frankl_r5_n = frankl_threshold(5, 2)
    frankl_below = len(range(16, frankl_r5_n))
    bab_floor = int(Fraction(3845000000000003, 10000000000000))
    em.check(
        'slice_windows',
        slice_num_4 == 3120 and slice_cap_4 == 390
        and slice_num_5 == 23595 and slice_cap_5 == 2359
        and frankl_r5_n == 23 and frankl_below == 7
        and bab_floor == 384,
    )
    em.emit('slice_num_4', slice_num_4)
    em.emit('slice_cap_4', slice_cap_4)
    em.emit('slice_num_5', slice_num_5)
    em.emit('slice_cap_5', slice_cap_5)
    em.emit('frankl_r5_n', frankl_r5_n)
    em.emit('frankl_below_count', frankl_below)
    em.emit('bab_floor', bab_floor)

    # 6. Independent Lean certificate & RUP replay from inputs/lean/
    sr_text = (LEAN_IN / 'ShiftingAndReduction.lean').read_text()
    sat_text = (LEAN_IN / 'SATCert5.lean').read_text()
    c2 = verify_board_dual_cert(parse_board_dual_cert(sr_text, 'dualCertR2'), 2, 11)
    c3 = verify_board_dual_cert(parse_board_dual_cert(sr_text, 'dualCertR3'), 3, 64)
    em.check('dual_cert_r2', c2['n_sets'] == 15 and c2['raney'] == 3 and c2['active'] == 12 and c2['tight_cols'] == 12 and c2['terms'] == 11)
    em.check('dual_cert_r3', c3['n_sets'] == 84 and c3['raney'] == 12 and c3['active'] == 72 and c3['tight_cols'] == 72 and c3['terms'] == 49)
    em.emit('dual2_sets', c2['n_sets'])
    em.emit('dual2_raney', c2['raney'])
    em.emit('dual2_active', c2['active'])
    em.emit('dual2_terms', c2['terms'])
    em.emit('dual2_ub', c2['ub'])
    em.emit('dual2_cov', c2['cov'])
    em.emit('dual2_part', c2['part'])
    em.emit('dual3_sets', c3['n_sets'])
    em.emit('dual3_raney', c3['raney'])
    em.emit('dual3_active', c3['active'])
    em.emit('dual3_terms', c3['terms'])
    em.emit('dual3_ub', c3['ub'])
    em.emit('dual3_cov', c3['cov'])
    em.emit('dual3_part', c3['part'])

    proof1 = parse_rup_proof_emc(sat_text, 'rupProofEMC1')
    avoider = parse_first_avoider(sat_text)
    cnf1, nsets1, target1 = build_shifted_emc_cnf(1)
    em.check(
        'rup_emc1_replay',
        len(proof1) == 2 and len(cnf1) == 54 and nsets1 == 4 and target1 == 3
        and check_rup_proof(cnf1, proof1)
        and not check_rup_proof(cnf1, [[(True, ('mem', (0,)))], []])
        and not check_rup_proof(cnf1, [[]])
        and [x + 1 for x in avoider] == [3, 4, 5, 6, 7],
    )
    em.emit('rup1_clauses', len(proof1))
    em.emit('psi1_clauses', len(cnf1))
    em.emit('psi1_vars', nsets1)

    # 7. Lean receipt, axioms, and comparator counts from inputs/lean/
    rcpt = json.loads((LEAN_IN / 'receipt-draft4.json').read_text())
    comp = json.loads((LEAN_IN / 'comparator.json').read_text())
    ax_text = (LEAN_IN / 'axioms-draft4.out').read_text()
    ax_dep = re.findall(r"^'([^']+)' depends on axioms:", ax_text, re.M)
    ax_nodep = re.findall(r"^'([^']+)' does not depend on any axioms", ax_text, re.M)
    lean_decls = len(ax_dep) + len(ax_nodep)
    non_closure = {
        'ErdosMatching5/Sanity.lean',
        'ErdosMatching5/Verify.lean',
        'ErdosMatching5/VerifyMaxLean.lean',
    }
    lean_closure_files = len([
        k for k in rcpt['per_file_sha256']
        if k.endswith('.lean') and k not in non_closure
    ])
    lean_compared = len(comp['theorem_names'])
    verify_text = (LEAN_IN / 'VerifyDraft4.lean').read_text()
    lean_lp_certs = len(
        re.findall(r'^#print axioms\s+ErdosMatching5\.Diag\w+\.checkDualCertR[45]\w+', verify_text, re.M)
    )
    j2_r5_branches = len(
        re.findall(r'^#print axioms\s+ErdosMatching5\.Diag5CertJ2P\d+\.checkDualCertR5J2_\w+', verify_text, re.M)
    )
    lean_main_count = len([
        t for t in comp['theorem_names']
        if not t.endswith(('diagHolds_4_unconditional', 'diagHolds_5_unconditional'))
    ])
    em.check(
        'lean_receipt_counts',
        lean_decls == 334 == rcpt['declarations_verified']
        and lean_closure_files == 19
        and lean_compared == 16
        and lean_lp_certs == 13
        and j2_r5_branches == 11
        and lean_main_count == 14
        and not rcpt.get('allow_native_decide', True),
    )
    em.emit('lean_decls', lean_decls)
    em.emit('lean_closure_files', lean_closure_files)
    em.emit('lean_compared', lean_compared)
    em.emit('lean_lp_certs', lean_lp_certs)
    em.emit('j2_r5_branches', j2_r5_branches)
    em.emit('lean_main_count', lean_main_count)

    em.save()


if __name__ == '__main__':
    main()
