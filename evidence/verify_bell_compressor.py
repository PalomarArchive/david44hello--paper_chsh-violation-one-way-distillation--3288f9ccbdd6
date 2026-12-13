#!/usr/bin/env python3
"""Finite stress tests with unitary representations satisfying extra relations."""
# version 0.10 · Random signed permutations and complex density matrices. Supplement to the exact identities.
import argparse
import cmath
from hashlib import sha256
from math import pi, cos, sin, sqrt
from pathlib import Path
from random import Random


SEED=20261213
TOL=2.e-12


def close(left,right):
    if not abs(left-right)<=TOL:
        raise ArithmeticError((left,right))


def involution(rng,size):
    available=list(range(size))
    rng.shuffle(available)
    result=[None]*size
    while available:
        left=available.pop()
        right=available.pop() if available and rng.random()<0.7 else left
        sign=rng.choice([-1,1])
        result[left]=(right,sign)
        result[right]=(left,sign)
    return result


def act(transform,vector):
    return [sign*vector[idx] for idx,sign in transform]


def apply_word(pair,offset,vector):
    for depth in reversed(range(abs(offset))):
        vector=act(pair[int(offset>0)^(depth%2)],vector)
    return vector


def test_path(rng,size,length):
    pair=[involution(rng,size) for _ in range(2)]
    width=2*length+1
    theta=pi/(width+1)
    heights=[sqrt(2/(width+1))*sin(theta*idx) for idx in range(1,width+1)]
    inputs=[[int(row==col) for col in range(size)] for row in range(size)]
    accumulated=[[[0.0]*size for _ in inputs] for _ in pair]
    previous=None
    for idx,offset in enumerate(range(-length,length+1)):
        current=[apply_word(pair,offset,basis) for basis in inputs]
        if previous is not None:
            color=(1^((offset-1)%2)) if offset>0 else abs(offset)%2
            for row,bra in enumerate(previous):
                pos=next(index for index,value in enumerate(bra) if value)
                for col,ket in enumerate(current):
                    val=heights[idx-1]*heights[idx]*bra[pos]*ket[pos]
                    accumulated[color][row][col]+=val
                    accumulated[color][col][row]+=val
        previous=current
    for op,block in zip(pair,accumulated):
        for basis,column in zip(inputs,block):
            for left,right in zip(column,act(op,basis)):
                close(left,cos(theta)*right)


def transpose_star(matrix):
    return [[entry.conjugate() for entry in col] for col in zip(*matrix)]


def multiply(left,right):
    return [[sum(val*other for val,other in zip(row,col)) for col in zip(*right)]
            for row in left]


def scale(matrix,factor):
    return [[factor*value for value in row] for row in matrix]


def trace(matrix):
    return sum(row[pos] for pos,row in enumerate(matrix))


def density(rng,biased):
    data=[[rng.gauss(0,1)+1j*rng.gauss(0,1) for _ in range(4)] for _ in range(4)]
    if biased:
        data[0][0]+=25
        data[3][0]+=25*cmath.exp(1j*rng.uniform(-0.3,0.3))
    product=multiply(data,transpose_star(data))
    return scale(product,1/trace(product))


def test_bell(rng,biased):
    state=density(rng,biased)
    theta=rng.uniform(0.3,1.25)
    alpha,beta=cos(theta),sin(theta)
    radius=1 if biased else rng.random()
    obs=[[0,radius*(alpha+beta)],[radius*(alpha-beta),0]]
    flags=[obs,scale(obs,-1),transpose_star(obs),scale(transpose_star(obs),-1)]
    operators=[[[1,0],[0,1]],[[1,0],[0,-1]],[[0,1],[1,0]],[[0,-1j],[1j,0]]]
    centered=moment_a=moment_b=gain=total=0
    for op,observable in zip(operators,flags):
        # Bell projection leaves a 2 by 4 map for each input ket.
        output=[[[op[row][idx].conjugate()*(out==col)/sqrt(2)
                  for row in range(2) for col in range(2)] for out in range(2)] for idx in range(2)]
        base=multiply(multiply(output[0],state),transpose_star(output[0]))
        cross=multiply(multiply(output[1],state),transpose_star(output[0]))
        adj=transpose_star(observable)
        total+=trace(base)
        centered+=trace(multiply(base,observable))
        gain+=trace(multiply(cross,observable))
        moment_a+=trace(multiply(base,multiply(observable,adj)))
        moment_b+=trace(multiply(base,multiply(adj,observable)))
    close(total,1)
    close(centered,0)
    close(gain,2*trace(multiply(obs,[row[:2] for row in state[2:]])).real)
    close(moment_a+moment_b,2*radius**2)
    if gain.real<=1:
        return 0
    check_margin(gain.real,moment_a.real,moment_b.real)
    return 1


def check_margin(gain,moment_a,moment_b):
    margin=2-2/gain**2
    diff=moment_a-moment_b
    tau=gain**2/diff
    noise=(moment_a+moment_b-gain**2)/diff
    close(2*gain**2-2,margin*gain**2)
    if not (diff+TOL>=margin*gain**2>=margin>0 and
            noise+TOL>=abs(1-tau) and noise<=(1-margin)*tau+TOL):
        raise ArithmeticError("margin inequality")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    print("SHA256",sha256(Path(__file__).read_bytes()).hexdigest())
    rng=Random(SEED)
    for size in range(1,10):
        for length in (1,2,3,10,100):
            test_path(rng,size,length)
    positives=sum(test_bell(rng,idx%2==0) for idx in range(256))
    if not 0<positives<256:
        raise ArithmeticError("missing control group")
    print("PASS seed",SEED,"tolerance",TOL,"paths 45, Bell tests 256, strict gains",positives)


if __name__=="__main__":
    main()
