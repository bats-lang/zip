#!/usr/bin/env python3
"""Makes tests/dynamic/stepped/data: streams of several blocks for the resumable inflate (zip#101, keyword: inflate-step).

zlib is the reference, used as it is (as tests/dynamic/inflate/generate.py): every expected output is zlib's own. A
stream is parts, each made by a compressor of its own and ended by Z_FULL_FLUSH (an empty stored block, which ends the
part on a byte boundary with no block marked last), the last part by Z_FINISH. So each part starts on a byte, and the
kind of its first block is checked here: stored (level 0), fixed (Z_FIXED) or dynamic (zlib's choice for text of
thousands of bytes, checked).

usage: generate.py OUT_DIR   (python3, the standard library only)
Writes OUT_DIR/data/NN.deflate and NN.expect: "<s|f|d|m> <sha256 of zlib's output, 64 hex digits> <its size>", the
kind of the parts' blocks (s stored, f fixed, d dynamic, m one part of each).
"""
import hashlib
import os
import random
import sys
import zlib

KINDS = {'s': (0, zlib.Z_DEFAULT_STRATEGY, 0), 'f': (6, zlib.Z_FIXED, 1), 'd': (6, zlib.Z_DEFAULT_STRATEGY, 2)}


def inflate(stream):
    d = zlib.decompressobj(-15)
    out = d.decompress(stream)
    assert d.eof and not d.unused_data, 'zlib does not take the stream whole'
    return out


def parts_stream(parts):
    """parts: (kind letter, bytes); each part compressed alone, its first block of that kind"""
    out = b''
    for i, (kind, data) in enumerate(parts):
        level, strategy, btype = KINDS[kind]
        c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
        part = c.compress(data) + c.flush(zlib.Z_FINISH if i == len(parts) - 1 else zlib.Z_FULL_FLUSH)
        assert (part[0] >> 1) & 3 == btype, (kind, i)
        out += part
    return out


def text(rng, size):
    """English-like bytes: a skewed alphabet, so zlib's own choice is a dynamic code"""
    words = [b'the', b'reader', b'opens', b'a', b'chapter', b'and', b'turns', b'pages', b'of', b'book', b'quietly']
    out = b''
    while len(out) < size:
        out += rng.choice(words) + (b'. ' if rng.random() < 0.1 else b' ')
    return out[:size]


def main():
    out_dir = sys.argv[1]
    rng = random.Random(101)
    stored = [bytes(rng.randrange(256) for _ in range(n)) for n in (300, 1000, 2000)]
    fixed = [text(rng, n) for n in (200, 50, 400, 120)]
    dynamic = [text(rng, n) for n in (3000, 5000, 4000, 2500)]
    streams = [
        ('s', [('s', data) for data in stored]),
        ('f', [('f', data) for data in fixed]),
        ('d', [('d', data) for data in dynamic]),
        ('m', [('s', stored[0]), ('f', fixed[0]), ('d', dynamic[0])]),
    ]
    os.makedirs(os.path.join(out_dir, 'data'), exist_ok=True)
    for i, (kind, parts) in enumerate(streams):
        stream = parts_stream(parts)
        plain = b''.join(data for _, data in parts)
        assert inflate(stream) == plain, kind
        with open(os.path.join(out_dir, 'data', '%02d.deflate' % i), 'wb') as f:
            f.write(stream)
        with open(os.path.join(out_dir, 'data', '%02d.expect' % i), 'w') as f:
            f.write('%s %s %d\n' % (kind, hashlib.sha256(plain).hexdigest(), len(plain)))


if __name__ == '__main__':
    main()
