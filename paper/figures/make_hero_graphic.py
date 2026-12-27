#!/usr/bin/env python3
"""Page-1 hero banner: four horizontal panels at 1:1 print scale.

6.51 in x 1.56 in at 300 DPI (aspect ratio 4.17:1), placed at 0.96 linewidth,
with every label at 8.0 pt or larger. Verifies exact integer/rational
identities and non-overlapping panel geometry before saving.
"""

# Standard Library
import argparse
import pathlib
from fractions import Fraction
from math import comb

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
NAVY, GOLD, MUTED, INK = '#1B4F72', '#D49B1A', '#4A5568', '#1A1A1A'
PANEL = '#F2F4F6'
FS = 8.0


def frankl_a(n, r, ell):
    return sum(comb(3 * ell - 1, i) * comb(n - 3 * ell + 1, r - i)
               for i in range(ell, r + 1))


def hybrid(r, j):
    q, m = r - j, 3 * j - 1
    return (frankl_a(3 * r + 1, r, j) - comb(m, j) * comb(2 * q, q)
            + comb(m, j - 1) * (q + 2) + comb(m, j - 2))


def verify_invariants(fig_w, fig_h, boxes, values, gaps):
    """Verify exact arithmetic and geometric layout invariants."""
    ar = Fraction(int(round(fig_w * 100)), int(round(fig_h * 100)))
    assert Fraction(32, 10) <= ar <= Fraction(42, 10), f'AR {ar} out of [3.2, 4.2]'
    assert FS >= 8.0, 'minimum font size below 8pt'
    # Exact panel disjointness and positive inter-panel gaps
    for i in range(len(boxes) - 1):
        right_i = boxes[i][0] + boxes[i][2]
        left_next = boxes[i + 1][0]
        assert left_next - right_i >= 0.03, f'gap {i}->{i+1} too narrow'
    # Exact integer/rational mathematical checks for plotted series
    assert values[14] == 2002 and values[15] == 2002 and values[16] == 2366
    assert values[22] == 10830
    assert gaps[8] == 3653 and gaps[9] == 43246 and gaps[10] == 347244
    for r in range(8, 13):
        star_density = Fraction(comb(3 * r + 1, r) - comb(3 * r - 1, r),
                                comb(3 * r + 1, r))
        assert star_density == Fraction(5 * r + 1, 3 * (3 * r + 1))
    return ar


def panel_title(ax, text, x=0.0):
    ax.text(x, 1.0, text, transform=ax.transAxes, ha='left', va='bottom',
            fontsize=FS + 1, fontweight='bold', color=NAVY)


def draw_question(ax):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    panel_title(ax, 'The question')
    rows = [('Largest family of r-sets', INK),
            ('of [n], n ≥ 3r − 1, with', INK),
            ('no three pairwise', INK),
            ('disjoint members?', INK),
            ('Guess: the larger of', INK),
            ('all r-sets of [3r − 1]', INK),
            ('and the 2-star on {p, q}', INK)]
    for k, (text, color) in enumerate(rows):
        weight = 'bold' if k == 4 else 'normal'
        y_off = 0.02 if k >= 4 else 0.0
        ax.text(0.0, 0.89 - 0.135 * k - y_off, text, fontsize=FS, color=color,
                fontweight=weight, va='center')


def draw_r5(ax):
    ns = list(range(14, 23))
    vals = [max(2002, comb(n, 5) - comb(n - 2, 5)) for n in ns]
    ax.plot(ns, vals, 'o-', ms=4.5, lw=1.0,
            color=NAVY, label='unconditional (Lean 4)')
    ax.set_xticks([14, 16, 18, 20, 22])
    ax.set_yticks([0, 4000, 8000, 12000])
    ax.set_yticklabels(['0', '4k', '8k', '12k'])
    ax.set_ylim(0, 15000)
    ax.set_xlim(13.3, 22.7)
    ax.tick_params(labelsize=FS, length=2, pad=1.5)
    ax.set_xlabel('n', fontsize=FS, labelpad=0)
    ax.set_ylabel('m(n, 5, 2)', fontsize=FS, labelpad=1)
    ax.legend(fontsize=FS, frameon=False, loc='upper left',
              bbox_to_anchor=(-0.04, 1.02), handletextpad=0.1,
              borderaxespad=0.1, labelspacing=0.2)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    panel_title(ax, 'r = 5, all n ≥ 14', x=-0.30)
    return dict(zip(ns, vals))


def draw_frontier(ax):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    panel_title(ax, 'Diagonal n = 3r + 1')
    rows = [(NAVY, 'white', 'J ≤ 1', 'closed, Thm 7'),
            (PANEL, MUTED, '2 ≤ J ≤ r − 3', 'unproved here\nfor r ≥ 6'),
            (NAVY, 'white', 'J ≥ r − 2', 'closed, r ≥ 5')]
    for k, (face, ink, tag, text) in enumerate(rows):
        y = 0.78 - 0.30 * k
        ax.add_patch(FancyBboxPatch((0.0, y - 0.11), 0.48, 0.22,
                                    boxstyle='round,pad=0,rounding_size=0.03',
                                    fc=face, ec='none'))
        ax.text(0.24, y, tag, ha='center', va='center', fontsize=FS,
                color=ink, fontweight='normal' if face == PANEL else 'bold')
        ax.text(0.52, y, text, ha='left', va='center', fontsize=FS,
                color=INK)


def draw_refutation(ax):
    rs = list(range(8, 13))
    gaps = [hybrid(r, 2) - frankl_a(3 * r + 1, r, 3) for r in rs]
    ax.semilogy(rs, gaps, 'o-', ms=4.5, color=GOLD, lw=1.1)
    ax.set_xticks(rs)
    ax.set_yticks([10 ** 3, 10 ** 5, 10 ** 7])
    ax.set_yticklabels(['1e3', '1e5', '1e7'])
    ax.set_ylim(10 ** 3, 10 ** 8)
    ax.set_xlim(7.6, 12.4)
    ax.tick_params(labelsize=FS, length=2, pad=1.5)
    ax.set_xlabel('r', fontsize=FS, labelpad=0)
    ax.set_ylabel(r'$|H_{r,2}| - |A_3|$', fontsize=FS, labelpad=1)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    panel_title(ax, 'Conjecture H fails', x=-0.42)
    return dict(zip(rs, gaps))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-o', '--outdir', default=str(HERE),
                        help='output directory')
    args = parser.parse_args()
    outdir = pathlib.Path(args.outdir)
    plt.rcParams['font.family'] = 'DejaVu Sans'
    fig_w, fig_h = 6.51, 1.56
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=300)
    boxes = [(0.005, 0.10, 0.20, 0.74), (0.29, 0.24, 0.17, 0.60),
             (0.51, 0.10, 0.25, 0.74), (0.842, 0.24, 0.148, 0.60)]
    axes = [fig.add_axes(b) for b in boxes]
    draw_question(axes[0])
    values = draw_r5(axes[1])
    draw_frontier(axes[2])
    gaps = draw_refutation(axes[3])
    ar = verify_invariants(fig_w, fig_h, boxes, values, gaps)
    out = outdir / 'hero_graphic.png'
    fig.savefig(out, dpi=300, facecolor='white')
    lines = [
        f'hero_graphic.png {fig_w}in x {fig_h}in at 300 DPI, AR={ar} ({float(ar):.2f}:1), min font 8pt',
        'invariants: exact panel separation + integer/rational checks PASS',
        'max{2002, C(n,5)-C(n-2,5)}: ' + str(values),
        '|H_{r,2}| - |A_3(3r+1,r)|: ' + str(gaps),
    ]
    (outdir / 'hero_graphic.out').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
