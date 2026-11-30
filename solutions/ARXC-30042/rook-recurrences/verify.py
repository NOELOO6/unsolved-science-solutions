"""Exact polynomial identity certificates for Kauers and Zeilberger's rook operators."""
import argparse
import ast
import hashlib
import json
import re
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = 'https://www3.risc.jku.at/people/mkauers/walks/'


def plus(a, b):
    out = list(a) + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        out[i] += v
    return out


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                out[i+j] += v*w
    return out


def power(a, k):
    out = [1]
    while k:
        if k % 2:
            out = times(out, a)
        k //= 2
        if k:
            a = times(a, a)
    return out


def polynomial(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return [node.value]
    if isinstance(node, ast.Name) and node.id == 'n':
        return [0, 1]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        a = polynomial(node.operand)
        return a if isinstance(node.op, ast.UAdd) else [-x for x in a]
    if isinstance(node, ast.BinOp):
        a = polynomial(node.left)
        if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant):
            k = node.right.value
            if type(k) is int and 0 <= k <= 500:
                return [0]*k+[1] if a == [0,1] else power(a, k)
        b = polynomial(node.right)
        if isinstance(node.op, ast.Add):
            return plus(a, b)
        if isinstance(node.op, ast.Sub):
            return plus(a, [-x for x in b])
        if isinstance(node.op, ast.Mult):
            return times(a, b)
    raise ValueError('Unsupported polynomial syntax')


def read_operator(d, data_dir, primary):
    name = f'rooks{d}-rec.m'
    if data_dir:
        raw = (data_dir/name).read_bytes()
    elif primary:
        with urlopen(ARCHIVE+name, timeout=45) as response:
            raw = response.read()
    else:
        with ZipFile(HERE/'operators.zip') as archive:
            raw = archive.read(name)
    digests = json.loads((HERE/'source-hashes.json').read_text())
    if hashlib.sha256(raw).hexdigest() != digests[name]:
        raise ValueError(f'Unexpected source hash for {name}')
    source = re.sub(r'\(\*.*?\*\)', '', raw.decode('ascii'), flags=re.S)
    source = ''.join(source.replace('\\\n', '').split())
    end = 0
    coeffs = []
    for match in re.finditer(r'\*f\[(?:(\d+)\+)?n\]', source):
        assert int(match.group(1) or '0') == len(coeffs)
        expr = source[end:match.start()].replace('^', '**')
        coeffs.append(polynomial(ast.parse(expr, mode='eval').body))
        end = match.end()
    assert len(coeffs) == d+1 and source[end:] == ''
    return coeffs


def value(a, n):
    out = 0
    for v in reversed(a):
        out = out*n + v
    return out


def diagonal(d, n):
    if n == 0:
        return 1
    fac = factorial(n)
    p = [0] + [comb(n-1, j-1)*(fac//factorial(j)) for j in range(1, n+1)]
    integral = sum(factorial(j)*v for j, v in enumerate(power(p, d)))
    quotient, remainder = divmod(integral, fac**d)
    assert remainder == 0
    return quotient


def transfer(d, n):
    """Return the integer numerator matrix and common scalar denominator."""
    scale = factorial(d+1)
    basis = [[int(j == k) for k in range(d)] for j in range(d)]
    basis.append([d * v for v in basis[-1]])
    moments = [basis]
    for s in range(d-1):
        previous = moments[-1]
        following = []
        for j in range(d+1):
            row = []
            for k in range(d):
                v = (s+1+d-j)*previous[j][k]
                if j < d:
                    v += (d-j)*(n+1)*previous[j+1][k]
                numerator = scale*v
                if j:
                    numerator += j*following[j-1][k]
                entry, remainder = divmod(numerator, d-j+1)
                assert remainder == 0
                row.append(entry)
            following.append(row)
        moments.append(following)

    matrix = []
    for j in range(d):
        row = [0]*d
        for b in range(j+1):
            weight = comb(j, b)*n**b * scale**(d-1-j+b) * (n+2)**(d-1-j)
            for ell in range(b, d+1):
                c = weight*comb(d-b, ell-b)
                for k, v in enumerate(moments[j-b][ell]):
                    row[k] += c*v
        matrix.append(row)
    return matrix, (scale*(n+2))**(d-1)


def verify(d, data_dir, primary):
    coeffs = read_operator(d, data_dir, primary)
    degree = max(len(c)-1 for c in coeffs)
    bound = degree + d*(d-1)
    # Cache adjacent n because their products require overlapping matrices.
    matrix_at = lru_cache(maxsize=2*d+2)(lambda n: transfer(d, n))
    assert sum(c[0]*diagonal(d, i) for i, c in enumerate(coeffs)) == 0
    for n in range(1, bound+2):
        row = [value(coeffs[-1], n)] + [0]*(d-1)
        denominator = 1
        for i in reversed(range(d)):
            matrix, den = matrix_at(n+i)
            row = [sum(y*v for y, v in zip(row, col)) for col in zip(*matrix)]
            denominator *= den
            row[0] += value(coeffs[i], n) * denominator
        if any(row):
            raise AssertionError(f'Nonzero polynomial row at d={d}, n={n}')
    print(f'd={d}, order {d}, coefficient degree {degree}, '
          f'{d} row identities at {bound+1} exact nodes, n=0 passed', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dimensions', type=int, nargs='*', default=[4], choices=range(4,13))
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument('--primary', action='store_true', help='fetch the published inputs from the authors')
    sources.add_argument('--data-dir', type=Path, help='use local copies of the hash-pinned author files')
    args = parser.parse_args()
    for dim in args.dimensions:
        verify(dim, args.data_dir, args.primary)
