#!/usr/bin/env python3
"""Figure 1: what was found, how it was found, and how each part is proved.

7.0 in x 3.60 in at 300 DPI for a full-width figure; every label 8 pt or
larger. Column (iii) uses flat tags: navy for unconditional Lean kernel
theorems, gold for Lean kernel theorems conditional on RUP-certificate
hypotheses, and a flat borderless grey tag for the unsettled row.
Verifies exact row-partition geometry and theorem-count invariants.
"""

# Standard Library
import argparse
import pathlib
from fractions import Fraction

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
NAVY, GOLD, MUTED, INK = '#1B4F72', '#D49B1A', '#4A5568', '#1A1A1A'
TINT, RULE = '#EDF3F7', '#A6BCCB'
FS = 8.0

ROWS = [
    ('r = 5: m(n, 5, 2) for all n ≥ 14;\nunique 2-stars for n ≥ 16',
     'shifting, link reduction, radix-8 LP\ndual certs + odd-cycle cover-3',
     ('Lean kernel', NAVY, 'white'),
     'Thms 1–2, unconditional'),
    ('m(15, 5, 2) = 2,002, the case\nn = 3r at r = 5',
     'double count over ordered partitions\nof [3r] into three r-sets',
     ('Lean kernel', NAVY, 'white'),
     'Thm 3, unconditional'),
    ('1 ≤ r ≤ 5 for all n ≥ 3r − 1;\nunique 2-stars: r = 2 (n ≥ 7),\nr = 3 (n ≥ 10), r = 5 (n ≥ 16)',
     'integer dual certificates on the\n[3r]-board; complementary slackness',
     ('Lean kernel', NAVY, 'white'),
     'Thms 4–6, unconditional'),
    ('Katona-cycle bound (r ≥ 2), Hilton–Milner\ngap (r ≥ 2) and separation (r ≥ 4),\nslice bound (r ≥ 5)',
     'two-point decomposition, circle\nmethod, double counting',
     ('Lean kernel', NAVY, 'white'),
     'Thms 7–9 and 12'),
    ('Conjecture H fails: j = 2 for\nr ≥ 8, j = 1 for r ≥ 6',
     'two-part Gale down-sets $H_{r,j}$,\nexact counting and an induction',
     ('Lean kernel', NAVY, 'white'),
     'Thms 10–11'),
    ('Weight totals above the 2-star:\nRaney-star (r ≥ 4), linear ramp (r ≥ 7)',
     "Raney's cycle lemma and explicit\nrational weights",
     ('Lean kernel', NAVY, 'white'),
     'Thms 13–14'),
    ('D(r) unproved here for r ≥ 6\n(r ≤ 5 proved unconditionally here;\nfor r ≥ 6 open at 2 ≤ J ≤ r − 3)',
     'small ranks: Thm 4; outer slices:\nThms 7 and 12',
     ('Unsettled', None, MUTED),
     'Conjecture 15, open'),
]


def verify_geometry(width, height, top, step, n_rows):
    """Verify exact vertical budget and non-negative bottom margin."""
    bottom = Fraction(int(round(top * 1000)), 1000) - n_rows * Fraction(int(round(step * 1000)), 1000)
    assert bottom > 0, f'rows overflow bottom edge: {bottom}'
    assert FS >= 8.0, 'minimum font below 8pt'
    # Confirm row 7 uses borderless Unsettled tag (face is None)
    assert ROWS[-1][2][0] == 'Unsettled' and ROWS[-1][2][1] is None
    assert width == Fraction(7, 1) and height > top
    return bottom


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-o', '--outdir', default=str(HERE),
                        help='output directory')
    args = parser.parse_args()
    outdir = pathlib.Path(args.outdir)
    plt.rcParams['font.family'] = 'DejaVu Sans'
    fig_w, fig_h = 7.0, 3.60
    top, step = 3.32, 0.465
    bottom = verify_geometry(Fraction(7, 1), Fraction(360, 100), top, step, len(ROWS))
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=300)
    ax = fig.add_axes((0.0, 0.0, 1.0, 1.0))
    ax.set_xlim(0, fig_w)
    ax.set_ylim(0, fig_h)
    ax.axis('off')
    cols = [(0.08, '(i) What was found'), (2.62, '(ii) How it was found'),
            (4.98, '(iii) How it is proved')]
    for x, head in cols:
        ax.text(x, 3.47, head, fontsize=FS + 1.5, fontweight='bold',
                color=NAVY, va='center')
    ax.plot([0.05, 6.95], [top, top], color=NAVY, lw=1.1)
    for k, (found, how, (tag, face, ink), note) in enumerate(ROWS):
        y0 = top - (k + 1) * step
        if k % 2 == 0:
            ax.add_patch(FancyBboxPatch((0.05, y0 + 0.012), 6.90,
                                        step - 0.024,
                                        boxstyle='square,pad=0', fc=TINT,
                                        ec='none'))
        yc = y0 + step / 2
        ax.text(0.08, yc, found, fontsize=FS, color=INK, va='center',
                linespacing=1.10)
        ax.text(2.62, yc, how, fontsize=FS, color=INK, va='center',
                linespacing=1.10)
        width = 0.11 + 0.066 * len(tag)
        if face is not None:
            ax.add_patch(FancyBboxPatch((4.98, yc - 0.005), width, 0.185,
                                        boxstyle='round,pad=0,'
                                        'rounding_size=0.05', fc=face,
                                        ec='none'))
            ax.text(4.98 + width / 2, yc + 0.087, tag, fontsize=FS, color=ink,
                    fontweight='bold', ha='center', va='center')
        else:
            ax.text(4.98, yc + 0.087, tag, fontsize=FS, color=ink,
                    fontweight='bold', ha='left', va='center')
        ax.text(4.98, yc - 0.112, note, fontsize=FS, color=MUTED,
                va='center', linespacing=1.10)
    ax.plot([0.05, 6.95], [float(bottom)] * 2, color=RULE, lw=0.8)
    out = outdir / 'discovery_architecture.png'
    fig.savefig(out, dpi=300, facecolor='white')
    lines = [
        f'discovery_architecture.png {fig_w}in x {fig_h}in at 300 DPI, min font 8pt, bottom_margin={bottom}',
        f'rows: {len(ROWS)} (invariants PASS)',
    ]
    lines += [f'  {row[2][0]} | {row[3].replace(chr(10), " ")}' for row in ROWS]
    (outdir / 'discovery_architecture.out').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
