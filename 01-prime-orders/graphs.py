"""Reproduce the two SVG figures from modular powers and integer divisions."""

from html import escape
from math import log10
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
    """Trial division, with multiplicity."""
    assert n > 0
    d = 2
    while d*d <= n:
        while n % d == 0:
            yield d
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        yield n


def order(base, prime):
    power = 1
    for j in range(1, prime):
        power = (power * base) % prime
        if power == 1:
            return j
    raise ValueError('Expected a unit modulo a prime')


def witness(j):
    target = 2 * 3**j
    for r in range(target+1, 100000, target):
        if pow(3, target // 2, r) != r-1 or list(factors(r)) != [r]:
            continue
        if order(3, r) == target:
            return r
    raise ValueError('No witness in the search interval')


def levels():
    f = Figure('Six different orders, six different prime divisors',
               'Each row selects one prime r dividing 3⁷²⁹ + 1. The order of 3 modulo r divides r − 1.', 494)
    primes = [witness(j) for j in range(1, 7)]
    assert len(set(primes)) == 6 and all((3**729+1) % r == 0 for r in primes)
    assert (3**729+1) % 2 == 0 and 2 not in primes
    f.text(144, 128, 'Order of 3', 16, INK, 'end', 700)
    f.text(186, 128, 'Prime size on a logarithmic scale', 16, INK, 'start', 700)
    f.text(880, 128, 'Prime r', 16, INK, 'end', 700)
    f.text(1070, 128, '(r − 1) / order', 16, INK, 'end', 700)
    def x(r):
        return 186 + 132 * log10(r)
    for i in range(5):
        xp = x(10**i)
        f.line(xp, 149, xp, 418, GRID)
        f.text(xp, 442, f'{10**i:,}', 15, MUTED, 'middle')
    for j, r in enumerate(primes, 1):
        a = 2 * 3**j
        y = 122 + 45*j
        f.text(144, y+5, f'{a:,}', 18, INK, 'end', 700)
        f.line(186, y, 780, y, GRID)
        f.line(186, y, x(r), y, TEAL, 3)
        f.mark(x(r), y, TEAL, 'circle', 8)
        f.text(880, y+5, f'{r:,}', 18, TEAL, 'end', 700)
        f.text(1070, y+5, (r-1)//a, 18, INK, 'end')
    f.text(42, 477, 'A seventh prime is 2. The order of 3 modulo 2 is 1. Other prime divisors can share an order.', 16, MUTED)
    f.finish('orders.svg')


def counts():
    data = []
    for n in range(1, 49):
        exact = len(set(factors(2**n + 1)))
        bound = sum(p != 2 for p in factors(n)) + int(n == 1 or any(p != 3 for p in factors(n)))
        assert exact >= bound
        data.append((n, exact, bound))
    tight = sum(actual == lower for _, actual, lower in data)
    assert tight == 26 and max(actual for _, actual, _ in data) == 6
    f = Figure('How close is the bound for base 2?',
               f'The lower bound equals the exact number of distinct prime factors of 2ⁿ + 1 for {tight} of these 48 exponents.', 500)
    f.line(84, 121, 106, 121, TEAL, 9)
    f.text(119, 127, 'Guaranteed by the theorem', 16, INK)
    f.line(435, 121, 457, 121, PALE, 9)
    f.text(470, 127, 'Additional prime factors', 16, INK)
    def y(v):
        return 410 - 39*v
    for v in range(7):
        f.line(73, y(v), 1075, y(v), GRID)
        f.text(58, y(v)+5, v, 15, MUTED, 'end')
    for n, actual, lower in data:
        xp = 86 + (n-1)*20.75
        for v in range(1, actual+1):
            cell(f, xp-7, y(v)+2, 14, 35, TEAL if v <= lower else PALE)
        if n == 1 or n % 3 == 0:
            f.text(xp, 437, n, 15, MUTED, 'middle')
    f.text(568, 476, 'Exponent n', 16, INK, 'middle', 700)
    f.finish('counts.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    levels()
    counts()
