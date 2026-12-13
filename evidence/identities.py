#!/usr/bin/env python3
"""Exact finite controls for the two-reflection compressor and Bell instrument."""
# version 0.10 · integer polynomials and matrix-unit checks, with sign and factor controls.
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path


def require(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def reduce_word(letters):
    reduced=[]
    for symbol in letters:
        if reduced and reduced[-1]==symbol:
            reduced.pop()
        else:
            reduced.append(symbol)
    return tuple(reduced)


def word(offset):
    first=int(offset>0)
    return tuple(first^(index%2) for index in range(abs(offset)))


def add_power(poly, exponent, count):
    # zeta = exp(i*pi/(D+1)). Reduce zeta^(D+1) to -1, also for negative exponents.
    multiple, index = divmod(exponent,len(poly))
    poly[index] += count if multiple%2==0 else -count


def weight_product(poly, row, column, factor):
    # Add factor * 2(D+1) h_row h_column by the product-to-sum formula.
    for sign in (-1,1):
        add_power(poly,sign*(row-column),factor)
        add_power(poly,sign*(row+column),-factor)


def verify_path(length, flip=False):
    vertices=[word(pos) for pos in range(-length,length+1)]
    period=len(vertices)+1
    norm=[0]*period
    colors=[[0]*period for _ in range(2)]
    previous=None
    for index, vertex in enumerate(vertices,1):
        weight_product(norm,index,index,1)
        if index==1:
            continue
        neighbor=vertices[index-2]
        edge=reduce_word(neighbor[::-1]+vertex)
        require(len(edge)==1 and reduce_word(vertex[::-1]+neighbor)==edge)
        color=edge[0]
        require(previous!=color)
        previous=color
        weight_product(colors[color ^ int(flip and index==2)],index-1,index,2)
    require(norm==[2*period]+[0]*(period-1))
    target=[0]*period
    for sign in (-1,1):
        add_power(target,sign,period)
    require(colors[0]==colors[1]==target)


# Entries are exponents of i. None denotes a zero entry. The last is Pauli Y.
PAULIS=(((0,None),(None,0)), ((0,None),(None,2)),
        ((None,0),(0,None)), ((None,3),(1,None)))


def contraction(pauli,left,right,row,column):
    # Twice the coefficient for |left><right| and Alice matrix unit |row><column|.
    bra=pauli[row][left]
    ket=pauli[column][right]
    if bra is None or ket is None:
        return 0
    require((ket-bra)%2==0)
    return 1 if (ket-bra)%4==0 else -1


def verify_flags(left,right,row,column,mutate=False):
    actual=[contraction(pauli,left,right,row,column) for pauli in PAULIS]
    if mutate and (left,right)==(1,0):
        actual[3]*=-1
    same=int((left,right)==(row,column))
    exchanged=int((1-left,1-right)==(row,column))
    sign=1 if left==right else -1
    require(actual==[same,sign*same,exchanged,sign*exchanged])
    require(sum(actual)==2*int(left==right and row==column))
    # Bob matrix units are arbitrary. Coefficients of Z and Z† must match separately.
    terms=(actual[0]-actual[1],actual[2]-actual[3])
    if left==right:
        require(terms==(0,0))
    if (left,right)==(1,0):
        require(terms==(2*int((row,column)==(1,0)),2*int((row,column)==(0,1))))


def check_constants():
    # Bell pair with Z = [[0,alpha+beta],[alpha-beta,0]].
    alpha,beta=F(4,5),F(3,5)
    gain=alpha+beta
    delta=gain**2-(alpha-beta)**2
    margin=2-2/gain**2
    require(alpha**2+beta**2==1 and delta==gain**2*margin and margin<=delta<2*margin)
    # Tail at K=384 and the distance and slack arithmetic at T=2.16.
    require(F(5,6)**369*F(35,17)**17<F(1,10**23))
    require(F(2**19*385**4,10**22)/F(7,25)+F(1,10**11)<F(5,10**6))
    require((F(22,7)/202)**2<F(1,4000))
    require(F(2157,1000)**2>F(200,43))
    require(F(216,100)*F(3999,4000)-F(2158,1000)>F(1,1000))


def mutation_test():
    for method,args in ((verify_path,(6,True)),(verify_flags,(1,0,0,1,True))):
        try:
            method(*args)
        except ArithmeticError:
            continue
        raise AssertionError("corruption went undetected")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",required=True,action="store_true")
    parser.parse_args()
    print("SHA256",sha256(Path(__file__).read_bytes()).hexdigest())
    for length in range(1,129):
        verify_path(length)
    for indices in product(range(2),repeat=4):
        verify_flags(*indices)
    check_constants()
    mutation_test()
    print("PASS paths L=1..128, I Z X Y flags on 16 matrix-unit pairs")
    print("PASS wrong edge and Y sign rejected, d<2h control, tail and threshold bounds")


if __name__=="__main__":
    main()
