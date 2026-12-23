"""Exact maximum induced triple density, using only Python 3.10+.

Input file: one pair of distinct integer coordinates per line, e.g. 2 4.
Run python -B grid_density.py --square 8 or python -B grid_density.py data.txt
The optional --certificate file records an integral flow for the upper bound.
For modest instances. The flow network may have quadratically many arcs
in the number of sites. No random sampling or asymptotic fit is used.
"""
import argparse
from collections import defaultdict, deque
from fractions import Fraction
from math import comb, gcd
from itertools import product
import json
from pathlib import Path


def grid_lines(points):
    if len(set(points)) != len(points):
        raise ValueError("duplicate point")
    # Generate each maximal line once, from its first site.
    for i, (x,y) in enumerate(points):
        groups = defaultdict(list)
        earlier = set()
        for j, (u,v) in enumerate(points):
            if i == j:
                continue
            a,b = u-x,v-y
            g = gcd(a,b)
            if (a,b)<(0,0):
                g = -g
            key = (a//g,b//g)
            if j < i:
                earlier.add(key)
            else:
                groups[key].append(j)
        for key,ids in groups.items():
            if key not in earlier and len(ids)>=2:
                yield (i,*ids)


def triple_count(blocks, support):
    return sum(comb(sum(i in support for i in F),3) for F in blocks)


def network(n, blocks, z):
    # Site i has index 2+i. Source and sink have indices 0 and 1.
    units = z.denominator
    c = [0]*n
    aux = n+2
    for F in blocks:
        for x in F:
            c[x] += comb(len(F)-1,2)
        for j in range(2,len(F)):
            for x in F:
                yield 2+x,aux,units*(j-1)
            yield aux,1,units*j*(j-1)
            aux += 1
    for i,h in enumerate(c):
        yield 0,2+i,units*h
        yield 2+i,1,z.numerator


def cut(n, arcs):
    adj=defaultdict(list)
    residual=[]
    for u,v,cap in arcs:
        adj[u].append((v,len(residual)))
        adj[v].append((u,len(residual)+1))
        residual.extend((cap,0))
    # Iterative blocking flow, with no recursion-limit changes.
    while True:
        level={0:0}
        todo=deque([0])
        while todo:
            x=todo.popleft()
            for y,i in adj[x]:
                if residual[i] and y not in level:
                    level[y]=level[x]+1
                    todo.append(y)
        if 1 not in level:
            return {i for i in range(n) if 2+i in level},residual[1::2]
        next_arc=defaultdict(int)
        stack=[0]
        path=[]
        while stack:
            x=stack[-1]
            if x==1:
                flow=min(residual[i] for i in path)
                for i in path:
                    residual[i]-=flow
                    residual[i^1]+=flow
                stack=[0]
                path=[]
                continue
            while next_arc[x]<len(adj[x]):
                y,i=adj[x][next_arc[x]]
                if residual[i] and level.get(y)==level[x]+1:
                    stack.append(y)
                    path.append(i)
                    break
                next_arc[x]+=1
            else:
                stack.pop()
                if path:
                    path.pop()
                    next_arc[stack[-1]]+=1


def verify(n,blocks,z,witness,flows):
    if not witness or not set(witness)<=set(range(n)) or len(witness)!=len(set(witness)):
        raise ValueError("invalid witness")
    if Fraction(triple_count(blocks,set(witness)),len(witness))!=z:
        raise ValueError("witness density")
    balance=defaultdict(int)
    for (u,v,cap),f in zip(network(n,blocks,z),flows,strict=True):
        if type(f) is not int or not 0<=f<=cap or (u==0 and f!=cap):
            raise ValueError("flow capacity or unsaturated source")
        balance[u]-=f
        balance[v]+=f
    if any(b for x,b in balance.items() if x not in (0,1)):
        raise ValueError("conservation")
    return True


def density(n,blocks):
    if n<1:
        raise ValueError("empty vertex set")
    blocks=list(blocks)
    witness=set(range(n))
    while True:
        z=Fraction(triple_count(blocks,witness),len(witness))
        selected,flows=cut(n,network(n,blocks,z))
        if not selected or triple_count(blocks,selected)<=z*len(selected):
            verify(n,blocks,z,witness,flows)
            return z,sorted(witness),flows
        witness=selected


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument("file",nargs="?",type=Path)
    source.add_argument("--square",type=int)
    parser.add_argument("--certificate",type=Path)
    args=parser.parse_args()
    if args.file:
        points=[tuple(map(int,row.split())) for row in
                args.file.read_text(encoding="utf-8-sig").splitlines() if row.strip()]
    else:
        points=list(product(range(args.square),repeat=2))
    blocks=list(grid_lines(points))
    z,w,flows=density(len(points),blocks)
    print("Sites",len(points),"lines with triples",len(blocks))
    print("Full-set density",Fraction(triple_count(blocks,set(range(len(points)))),len(points)))
    print("Maximum density",z,"witness size",len(w),"flow arcs",len(flows))
    print("Witness",[points[i] for i in w])
    if args.certificate:
        with args.certificate.open("x",encoding="utf8") as f:
            json.dump(dict(points=points,blocks=blocks,density=str(z),witness=w,flow=flows),f)


if __name__=="__main__":
    main()
