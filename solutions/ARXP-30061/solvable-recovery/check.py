"""Small exact tests of the solvable quotient decoder; Python standard library."""
from itertools import permutations, product
from random import Random


def nullspace(rows, width, p):
    """Streaming sparse row elimination over the prime field."""
    pivots = {}
    for terms in rows:
        row = {}
        for j,c in terms:
            row[j] = (row.get(j,0)+c)%p
        row = {j:c for j,c in row.items() if c}
        while row:
            pivot = min(row)
            c = row[pivot]
            if pivot not in pivots:
                inv = pow(c,-1,p)
                pivots[pivot] = {j:u*inv%p for j,u in row.items()}
                break
            for j,u in pivots[pivot].items():
                row[j] = (row.get(j,0)-c*u)%p
                if row[j]==0:
                    del row[j]
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        vector = [0]*width
        vector[free] = 1
        for pivot in sorted(pivots,reverse=True):
            vector[pivot] = -sum(c*vector[j] for j,c in pivots[pivot].items())%p
        basis.append(vector)
    return basis


def extension_basis(n, table, maps, triples, p, matrices):
    size = len(table)
    dim = len(matrices[0])
    def coord(role,i,k):
        return (role*n+i)*dim+k
    def cocycle(q,r,k):
        return (3*n+q*size+r)*dim+k
    qr,qc,qo = maps
    a,b,c = triples[0]
    identity = qr[a]
    assert identity==qc[b]==qo[c]
    def equations():
        for k in range(dim):
            for role,i in enumerate((a,b,c)):
                yield [(coord(role,i,k),1)]
            for q in range(size):
                yield [(cocycle(identity,q,k),1)]
                yield [(cocycle(q,identity,k),1)]
            for q,r,s in product(range(size),repeat=3):
                yield [(cocycle(q,r,k),1),(cocycle(table[q][r],s,k),1),
                       (cocycle(q,table[r][s],k),-1)] + [
                    (cocycle(r,s,j),-matrices[q][k][j]) for j in range(dim)]
            for x,y,z in triples:
                q,r = qr[x],qc[y]
                yield [(coord(0,x,k),1),(cocycle(q,r,k),1),(coord(2,z,k),-1)] + [
                    (coord(1,y,j),matrices[q][k][j]) for j in range(dim)]
    basis = nullspace(equations(),(3*n+size*size)*dim,p)
    return [(p,matrices,tuple(tuple(tuple(v[coord(role,i,k)] for k in range(dim))
                                     for i in range(n)) for role in range(3)),
             [[tuple(v[cocycle(q,r,k)] for k in range(dim)) for r in range(size)]
              for q in range(size)]) for v in basis]


def refine(n,table,maps,observations,modules):
    components = []
    for p,matrices in modules:
        components.extend(extension_basis(n,table,maps,observations,p,matrices))
    signatures = [[(value,)+tuple(m[2][role][i] for m in components)
                   for i,value in enumerate(mapping)] for role,mapping in enumerate(maps)]
    values = sorted(set(signatures[2]))
    if any(set(role)!=set(values) for role in signatures):
        raise ValueError("the observed constraints give incompatible role images")
    indices = {sig:i for i,sig in enumerate(values)}
    def multiply(left,right):
        q,r = left[0],right[0]
        out = [table[q][r]]
        for k,(p,matrix,_,cocycle) in enumerate(components,1):
            u,v = left[k],right[k]
            out.append(tuple((a + sum(c*b for c,b in zip(row,v)) + t)%p
                             for a,row,t in zip(u,matrix[q],cocycle[q][r])))
        return indices[tuple(out)]
    return ([[multiply(x,y) for y in values] for x in values],
            [[indices[v] for v in role] for role in signatures])


def prime_divisors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,p))]


def example_modules(n,table):
    """Trivial modules and the nontrivial simple actions needed by these examples."""
    size = len(table)
    for p in prime_divisors(n):
        yield p, [[[1]] for q in range(size)]
    identity = next(i for i,row in enumerate(table) if row==list(range(size)))
    if size==2 and n%3==0:
        yield 3, [[[1 if q==identity else 2]] for q in range(size)]
    if size==3 and n%2==0:
        t = next(q for q in range(size) if q!=identity)
        action = [None]*3
        action[identity] = [[1,0],[0,1]]
        action[t] = [[0,1],[1,1]]
        action[table[t][t]] = [[1,1],[1,0]]
        yield 2,action

    if size==6 and n%2==0:
        involutions = [g for g in range(size) if g!=identity and table[g][g]==identity]
        if len(involutions)==3:
            inverse = [row.index(identity) for row in table]
            vectors = dict(zip(involutions,[(1,0),(0,1),(1,1)]))
            action = []
            for g in range(size):
                images = [vectors[table[table[g][h]][inverse[g]]] for h in involutions[:2]]
                action.append([list(row) for row in zip(*images)])
            yield 2,action


def reconstruct(n,observations,provider=None):
    """Decode using GAP modules by default, or an explicit module provider."""
    if n < 1 or not observations:
        raise ValueError("Expected a positive group order and at least one product")
    if provider is None:
        from gap_modules import gap_modules
        provider = gap_modules
    table = [[0]]
    maps = [[0]*n for _ in range(3)]
    sizes = [1]
    while len(table)<n:
        newtable,newmaps = refine(n,table,maps,observations,provider(n,table))
        if len(newtable)==len(table):
            break
        if not (len(table)<len(newtable)<=n and len(newtable)%len(table)==0):
            raise ValueError("invalid quotient size")
        table,maps = newtable,newmaps
        sizes.append(len(table))
    return table,maps,sizes


def index_table(group,multiply):
    idx = {x:i for i,x in enumerate(group)}
    return [[idx[multiply(a,b)] for b in group] for a in group]


def compare(name,table,seed,provider):
    n = len(table)
    rng = Random(seed)
    roles = [list(range(n)) for _ in range(3)]
    for role in roles:
        rng.shuffle(role)
    full = [(roles[0][i],roles[1][j],roles[2][table[i][j]])
            for i,j in product(range(n),repeat=2)]
    # Deterministic strict subsets; the anchor is an arbitrary observed product.
    sample = rng.sample(full,(3*len(full)+3)//4)
    quotient,maps,sizes = reconstruct(n,sample,provider)
    assert len(quotient)==n,(name,sizes)
    assert all(quotient[maps[0][x]][maps[1][y]]==maps[2][z] for x,y,z in full)
    print(f"{name}: {len(sample)}/{len(full)} observed, quotient sizes {sizes}, every product recovered")


def compose(a,b):
    return tuple(a[i] for i in b)


def even(s):
    return sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))%2==0


def main(provider=example_modules):
    cyc = index_table(range(8),lambda a,b:(a+b)%8)
    compare("cyclic order eight",cyc,11,provider)
    dihedral = index_table(list(product(range(4),range(2))),
                           lambda a,b:((a[0]+(-1)**a[1]*b[0])%4,(a[1]+b[1])%2))
    compare("dihedral order eight",dihedral,3,provider)
    compare("symmetric group S3",index_table(list(permutations(range(3))),compose),5,provider)
    compare("alternating group A4",index_table([s for s in permutations(range(4)) if even(s)],compose),17,provider)

    compare("symmetric group S4",index_table(list(permutations(range(4))),compose),19,provider)

    a5 = index_table([s for s in permutations(range(5)) if even(s)],compose)
    n = len(a5)
    inv = [row.index(0) for row in a5]
    assert {a5[a5[a5[i][j]][inv[i]]][inv[j]] for i,j in product(range(n),repeat=2)} == set(range(n))
    all_pairs = [(i,j,a5[i][j]) for i,j in product(range(n),repeat=2)]
    sample = Random(23).sample(all_pairs,12*n)
    quotient,maps,sizes = reconstruct(n,sample,provider)
    assert sizes==[1] and len(quotient)==1 and all(set(mapping)=={0} for mapping in maps)
    print(f"alternating group A5: {len(sample)}/{n*n} observed, maximal solvable quotient trivial")


if __name__=="__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap",action="store_true",help="derive every simple module with GAP")
    main(None if parser.parse_args().gap else example_modules)
