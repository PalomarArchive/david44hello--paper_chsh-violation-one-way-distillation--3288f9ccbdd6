#!/usr/bin/env python3
"""Compare interval proofs as exact rational numbers, keyed by channel."""
# version 0.20 · print comparator self hash and log hashes before cross-validation.
import argparse
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import re


def verify(condition):
    if not condition:
        raise ValueError("invalid input or inconsistent intervals")


def read(path):
    lines = Path(path).read_text().splitlines()
    digest = sha256(Path(path).with_suffix(".py").read_bytes()).hexdigest()
    verify(lines[0].split()[:2] == ["SHA256",digest])
    return lines


def rational(name,limit,cap):
    lines=read(name)
    verify(f"natural log, tick denominator {2**88} output cutoff {cap}" in lines)
    rows={}
    for line in lines:
        if re.match(r"^-?\d+ ",line):
            idx,eta,low,high=line.split()
            idx=int(idx)
            verify(Fraction(eta)==1+Fraction(idx,100) and idx not in rows)
            rows[idx]=(Fraction(int(low),2**88),Fraction(int(high),2**88))
    verify(set(rows)==set(range(-limit,limit+1)))
    return rows


def decimal_rows(lines,label):
    rows={}
    for line in lines:
        if line.startswith(label+" "):
            _,idx,low,high=line.split()
            verify(int(idx) not in rows)
            rows[int(idx)]=(Fraction(low),Fraction(high))
    return rows


def compare(first,second,floor):
    verify(first.keys()==second.keys())
    for idx,(lower,upper) in first.items():
        left,right=second[idx]
        verify(floor<lower<=left<=right<=upper)
    pos=min(first,key=lambda idx:first[idx][0])
    verify(all(pair[0]>first[pos][1] for idx,pair in first.items() if idx!=pos))
    print("PASS",len(first),"nested enclosures above",floor,"minimum index",pos)


def controls():
    for fixture in ({}, {1:(2,3)}, {0:(0,1)}, {0:(3,2)}):
        try:
            compare({0:(1,4)},fixture,0)
        except ValueError:
            continue
        raise AssertionError("a malformed fixture was accepted")
    print("PASS missing, wrong key, displaced and reversed intervals")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    for path in (Path(__file__), Path("profile_decimal.out"), Path("profile_rational.out"),
                 Path("profile_high_rational.out")):
        print("SHA256",sha256(path.read_bytes()).hexdigest(),path.name)
    controls()
    decimal=read("profile_decimal.out")
    compare(rational("profile_rational.out",67,48),decimal_rows(decimal,"low"),Fraction(1,500))
    compare(rational("profile_high_rational.out",72,96),decimal_rows(decimal,"high"),Fraction(1,1000))


if __name__=="__main__":
    main()
