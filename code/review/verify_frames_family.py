#!/usr/bin/env python3
"""The two colourings of Remark 2.5 of the upper-bounds preprint (standard library only).

certificates/hj3r_upper/frames_family_colourings.json holds a 2-colouring of the two-block family with
sizes (5, 2) (126 words) and a 3-colouring of the family of blocks 2 and 3 with sizes (35, 3)
(6660 words).  The family is rebuilt from its definition: a block of size n has the split words
1^p 2^(n-p) and the middle words 1^p 3^(q-p) 2^(n-q); its lines are, for every nonempty set of active
blocks, every choice of frames (p, q) on the active blocks and of family words on the others, the
three words with sigma(q), sigma(p), tau(p, q) on the active blocks.  Checked: no monochromatic line
in either colouring, and no level-2 element in the second (no frames (y1,y2), (z1,z2) with the four
words sigma(y_i) sigma(z_j) of one colour and sigma(y1) tau(z1,z2), sigma(y2) tau(z1,z2) of one
colour).  The counting side is checked too: the frame recursion with sizes (6, 2) gives n_1 = 6, and
for r = 3, n_3 = 3 it gives s_2 = 0 at n_2 = 35 and s_2 > 0 at n_2 = 36.
Usage: python code/review/verify_frames_family.py"""
import itertools, json, math
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent.parent

def bp(total, parts):
    q, rem = divmod(total, parts)
    return rem * math.comb(q + 1, 2) + (parts - rem) * math.comb(q, 2)

def frames(r, inner):
    """inner = [n_2, ..., n_r]; returns n_1 or None."""
    nb = inner[-1]; E = math.comb(nb + 1, 2) * r * (r - 1); s = bp(nb + 1, r); k = 1
    for n in reversed(inner[:-1]):
        R = n + 1; s, E = bp(s * R, E), math.comb(R, 2) * E * (r - k - 1); k += 1
    return E // s if s else None

def block_words(n):
    """Split words ('s', p), p = 0..n, then middle words ('t', p, q), 0 <= p < q <= n."""
    return [('s', p) for p in range(n + 1)] + [('t', p, q) for p in range(n + 1) for q in range(p + 1, n + 1)]

def check_family_colouring(rec):
    """Rebuild the two-block family from the definitions and check the stored colouring."""
    n1, n2 = rec['sizes']
    W1, W2 = block_words(n1), block_words(n2)
    pos1 = {w: i for i, w in enumerate(W1)}
    pos2 = {w: i for i, w in enumerate(W2)}
    col = rec['colouring']
    assert len(col) == len(W1) * len(W2) == rec['words'] and set(col) <= set('0123456789'[:rec['r']])
    word = lambda i1, i2: col[i1 * len(W2) + i2]
    def point(pos, fr, a):           # mu(p, q; a): sigma(q), sigma(p), tau(p, q) for a = 1, 2, 3
        p, q = fr
        return pos[('s', q)] if a == 1 else pos[('s', p)] if a == 2 else pos[('t', p, q)]
    fr1 = list(itertools.combinations(range(n1 + 1), 2))
    fr2 = list(itertools.combinations(range(n2 + 1), 2))
    lines = 0
    for f in fr1:                    # block 1 active, block 2 fixed
        for j in range(len(W2)):
            lines += 1
            assert len({word(point(pos1, f, a), j) for a in (1, 2, 3)}) > 1, ('mono', f, j)
    for g in fr2:                    # block 2 active, block 1 fixed
        for i in range(len(W1)):
            lines += 1
            assert len({word(i, point(pos2, g, a)) for a in (1, 2, 3)}) > 1, ('mono', i, g)
    for f in fr1:                    # both active
        for g in fr2:
            lines += 1
            assert len({word(point(pos1, f, a), point(pos2, g, a)) for a in (1, 2, 3)}) > 1, ('mono', f, g)
    assert lines == rec['lines']
    level2 = 0
    for (y1, y2) in fr1:             # level-2 elements: square constant and the tau column constant
        for (z1, z2) in fr2:
            sq = {word(pos1[('s', y)], pos2[('s', z)]) for y in (y1, y2) for z in (z1, z2)}
            tc = {word(pos1[('s', y)], pos2[('t', z1, z2)]) for y in (y1, y2)}
            level2 += len(sq) == 1 and len(tc) == 1
    return lines, level2

def main():
    U = json.loads((ROOT / 'certificates' / 'hj3r_upper' / 'frames_family_colourings.json').read_text())
    recs = {rec['name']: rec for rec in U['records']}
    lines, _ = check_family_colouring(recs['r2_sizes_5_2'])
    print('OK (5,2) family, 126 words: none of its %d lines monochromatic' % lines)
    assert frames(2, [2]) == 6
    print('OK (6,2) family forces a line: the frame recursion gives n_1 = 6')
    lines, level2 = check_family_colouring(recs['r3_blocks_2_3_sizes_35_3'])
    assert level2 == 0
    print('OK family of blocks 2, 3 with sizes (35,3), 6660 words: none of its %d lines monochromatic, '
          'no level-2 element' % lines)
    E1, s1 = math.comb(4, 2) * 3 * 2, bp(4, 3)
    assert (E1, s1) == (36, 1) and bp(36 * s1, E1) == 0 and bp(37 * s1, E1) > 0
    print('OK r = 3, n_3 = 3: s_2 = 0 at n_2 = 35 and s_2 > 0 at n_2 = 36')
    print('ALL FRAME-FAMILY CHECKS PASSED')

if __name__ == '__main__':
    main()
