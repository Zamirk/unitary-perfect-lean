"""Reproduce the two plots with exact integer comparisons and no dependencies."""

from html import escape
from math import prod
from pathlib import Path

from arithmetic import H, T, candidate, check, primes_through, weight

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


def exponent(num, den=1):
    """Largest nonnegative e such that 10**e < num/den."""
    assert num > den
    lo, hi = 0, num.bit_length()
    while lo+1 < hi:
        mid = (lo+hi)//2
        if den*10**mid < num:
            lo = mid
        else:
            hi = mid
    return lo


def compare(results):
    f = Figure('The same prime count gives a larger lower bound',
               'Vertical axis shows the exponent e in n > 10ᵉ. Each point uses the indicated number of odd primes occurring once.', 565)
    small = prod(p for p, _ in results)
    retained = sum(c for _, c in results)
    data = []
    for m in range(700, 2001, 100):
        progression = 2**m * prod(7+6*i for i in range(m))
        weighted = small * T**(m-retained)
        data.append((m, exponent(progression), exponent(weighted, 2*H)))
    assert data[-1] == (2000, 7894, 11261)
    x = lambda m: 125 + 741*(m-700)/1300
    y = lambda e: 462 - 330*e/12000
    for v in range(0, 12001, 2000):
        f.line(125, y(v), 866, y(v), GRID)
        f.text(107, y(v)+6, f'{v:,}', 16, anchor='end')
    for series, name, color, kind in [(1, 'Progression', GOLD, 'diamond'), (2, 'Weighted', TEAL, 'circle')]:
        pts = [(x(row[0]), y(row[series])) for row in data]
        for a, b in zip(pts, pts[1:]):
            f.line(*a, *b, color, 3)
        for pt in pts:
            f.mark(*pt, color, kind, 5)
        v = pts[-1][1]
        f.text(895, v-5, name, 17, color, weight=700)
        f.text(895, v+23, f'{data[-1][series]:,}', 23, color, weight=700)
    for m in [700, 1000, 1200, 1400, 1600, 1800, 2000]:
        f.text(x(m), 491, f'{m:,}', 16, anchor='middle')
    f.text(495, 523, 'Number of primes used', 16, INK, 'middle', 700)
    f.text(42, 551, 'The endpoint uses the proved count of 2,000. Earlier points show what each calculation gives with fewer primes.', 15)
    f.finish('bounds.svg')


def blocks_view(results):
    f = Figure('Only 683 candidates fall below the cutoff',
               'Each block tests 4,096 consecutive values of i, starting at i = 0. For q = 6i + 1 we keep candidates with weight below 786,432.', 520)
    counts = [n for _, n in results]
    assert len(counts) == 16 and sum(counts) == 683
    primes = primes_through(6*65536)
    keep = [6*i+1 for i in range(1, 65536) if candidate(6*i+1) and weight(6*i+1) < T]
    assert len(keep) == sum(counts)
    composites = [q for q in keep if q not in primes]
    assert len(composites) == 3
    print('Composite candidates', composites)
    for i, count in enumerate(counts):
        x = 56+64*i
        height = count*0.9
        cell(f, x, 415-height, 44, height, TEAL)
        f.text(x+22, 404-height, count, 16, INK, 'middle', 700)
        f.text(x+22, 444, i, 16, MUTED, 'middle')
    f.line(42, 416, 1078, 416, PALE)
    f.text(1078, 134, 'Number of candidates retained in each block', 17, INK, 'end', 700)
    f.text(1078, 166, '680 primes and 3 composites pass the sieve.', 17, MUTED, 'end')
    f.text(1078, 197, 'Including extra candidates weakens the bound safely.', 17, MUTED, 'end')
    f.text(560, 484, 'Block number', 17, INK, 'middle', 700)
    f.finish('blocks.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    results, count, ratio = check()
    assert count == 683 and ratio == 2601990597963
    compare(results)
    blocks_view(results)
