"""Reproduce the two figures by trial division and exact rational arithmetic."""

from collections import Counter
from fractions import Fraction
from html import escape
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent

INK = '#132e42'
MUTED = '#496273'
TEAL = '#006e66'
GOLD = '#b84617'
PALE = '#b4c7cf'
GRID = '#dce4e5'
PAPER = '#fbfcfa'


class Figure:
    def __init__(self, title, caption, height):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img" aria-labelledby="title description">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="description">{escape(caption)}</desc>',
            f'<rect width="1120" height="{height}" rx="16" fill="{PAPER}"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(42, 48, title, 26, INK, weight=700)
        self.text(42, 80, caption, 17, MUTED)

    def text(self, x, y, label, size=15, color=MUTED, anchor='start', weight=400):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{escape(str(label))}</text>')

    def line(self, x, y, x1, y1, color, width=1):
        self.items.append(f'<path d="M{x:.2f},{y:.2f} L{x1:.2f},{y1:.2f}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    def mark(self, x, y, color, kind, r):
        if kind == 'circle':
            self.items.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')
        else:
            self.items.append(f'<path d="M{x:.2f},{y-r:.2f} l{r},{r} l-{r},{r} l-{r},-{r} Z" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')

    def finish(self, filename):
        (ROOT / 'figures' / filename).write_text(
            '\n'.join(self.items + ['</g>', '</svg>', '']), encoding='utf-8')


def cell(f, x, y, w, h, color):
    f.items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="{color}"/>')


def factors(n):
    assert n > 0
    d = 2
    while d*d <= n:
        while n % d == 0:
            yield d
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        yield n


def decompose(n):
    exponents = Counter(factors(n))
    fixed = {p: e for p, e in exponents.items() if p == 2 or e > 1}
    b = prod(p**e for p, e in fixed.items())
    u = prod(p**e + 1 for p, e in fixed.items())
    support = set(exponents) - set(fixed)
    assert b % 2 == 0 and n == b * prod(support)
    assert u * prod(q+1 for q in support) == 2*n
    roots = [r for r in factors(u) if b % r != 0]
    children = {q: [p for p in factors(q+1) if b % p != 0] for q in support}
    supplied = roots + [p for family in children.values() for p in family]
    assert Counter(supplied) == Counter(sorted(support))
    assert all(2*p <= q+1 for q in support for p in children[q])
    return b, u, roots, children


def forest():
    numbers = [6, 60, 90, 87360, 146361946186458562560000]
    for n in numbers:
        b, u, roots, children = decompose(n)
    assert (b, u) == (163840000, 164102770)
    assert roots == [13, 37, 109, 313]
    assert len(children) == 10 and all(len(row) <= 1 for row in children.values())
    f = Figure('Four starting primes determine ten prime factors',
               'The fifth known unitary perfect number has four chains. An arrow from q to p means p divides q + 1.', 536)
    f.text(42, 127, 'Starting prime', 16, INK, weight=700)
    f.text(424, 127, 'First shift', 16, INK, 'middle', 700)
    f.text(742, 127, 'Second shift', 16, INK, 'middle', 700)
    f.text(1078, 127, 'Final shift adds no prime', 16, INK, 'end', 700)
    for i, root in enumerate(roots):
        y = 182 + i*82
        x, q = 106, root
        f.line(42, y-43, 1078, y-43, GRID)
        while True:
            cell(f, x-45, y-22, 90, 44, TEAL if q == root else INK)
            f.text(x, y+7, q, 21, PAPER, 'middle', 700)
            if not children[q]:
                tail = ' × '.join(str(t) for t in factors(q+1))
                f.text(1078, y+6, f'{q} + 1 = {tail}', 16, MUTED, 'end')
                break
            p, = children[q]
            assert (q+1) % p == 0
            f.line(x+58, y+5, x+258, y+5, GOLD, 2)
            for d in (-6, 6):
                f.line(x+250, y+5+d, x+258, y+5, GOLD, 2)
            f.text(x+158, y-7, f'{q} + 1 = {(q+1)//p} × {p}', 15, GOLD, 'middle', 700)
            x, q = x+318, p
    f.line(42, 470, 1078, 470, GRID)
    f.text(42, 509, 'The primes 2 and 5 belong to the fixed part. Only prime divisors outside that part appear as nodes.', 16, MUTED)
    f.finish('forest.svg')


def bound():
    m = 21
    def cap(b):
        return Fraction(17 * (b+m), 12*b)
    f = Figure('How small must the next base be?',
               'Suppose 21 eligible bases remain. If each is at least B, the product of all ratios is at most 17(B + 21) / (12B).', 504)
    x = lambda b: 113 + 15.5*(b-25)
    y = lambda v: 411 - 251*float(v-Fraction(8, 5))
    for k in range(8, 14):
        v = Fraction(k, 5)
        f.line(x(25), y(v), x(85), y(v), INK if k == 10 else GRID, 1.8 if k == 10 else 1)
        f.text(91, y(v)+5, f'{float(v):.1f}', 15, INK if k == 10 else MUTED, 'end')
    f.text(x(25), 119, 'Product of ratios', 15, INK, weight=700)
    for b in (25, 30, 35, 40, 45, 51, 55, 60, 65, 70, 75, 80, 85):
        f.text(x(b), 439, b, 15, GOLD if b == 51 else MUTED, 'middle', 700 if b == 51 else 400)
    for b in range(25, 86):
        telescoped = prod(Fraction(t+1, t) for t in range(b, b+m))
        assert Fraction(17, 16)*Fraction(8, 7)*Fraction(7, 6)*telescoped == cap(b)
        assert (cap(b) >= 2) == (7*b <= 17*m)
        f.mark(x(b), y(cap(b)), TEAL if b <= 51 else GOLD, 'circle', 4.7)
    f.line(x(51), y(2), x(51), 412, GOLD, 2)
    f.mark(x(51), y(2), GOLD, 'diamond', 9)
    f.text(x(85), y(2)-12, 'Required product = 2', 16, INK, 'end', 700)
    f.text(x(51)+14, y(2)-66, 'At B = 51 the upper bound equals 2.', 17, INK, weight=700)
    f.text(x(51)+14, y(2)-40, 'Larger values make the equation impossible.', 16, GOLD)
    f.text(580, 478, 'Assumed lower bound B for the remaining bases', 16, INK, 'middle', 700)
    f.finish('window.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    forest()
    bound()
