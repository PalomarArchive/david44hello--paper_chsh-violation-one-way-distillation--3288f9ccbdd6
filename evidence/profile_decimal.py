#!/usr/bin/env python3
"""Directed interval proof for two common number-state inputs. Stdlib only."""
# version 0.10 · direct Kraus sums, Decimal outward rounding, test controls and per-node replay.
import argparse
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
import hashlib
from math import comb
from pathlib import Path


PRECISION = 72
DOWN = Context(prec=PRECISION, rounding=ROUND_FLOOR)
UP = Context(prec=PRECISION, rounding=ROUND_CEILING)
NEAR = Context(prec=PRECISION, rounding=ROUND_HALF_EVEN)


class Box:
    """All endpoints are finite. Only division by strictly positive boxes is used."""
    def __init__(self, lower, upper=None):
        self.lo = Decimal(lower)
        self.hi = self.lo if upper is None else Decimal(upper)
        if not (self.lo.is_finite() and self.hi.is_finite() and self.lo <= self.hi):
            raise ArithmeticError("invalid interval")

    def __add__(self, other):
        return Box(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    def __sub__(self, other):
        return Box(DOWN.subtract(self.lo, other.hi), UP.subtract(self.hi, other.lo))

    def __mul__(self, other):
        if self.lo >= 0 and other.lo >= 0:
            return Box(DOWN.multiply(self.lo, other.lo), UP.multiply(self.hi, other.hi))
        pairs = [(aa, bb) for aa in (self.lo, self.hi) for bb in (other.lo, other.hi)]
        return Box(min(DOWN.multiply(*pair) for pair in pairs),
                   max(UP.multiply(*pair) for pair in pairs))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ArithmeticError("nonpositive divisor")
        return self * Box(DOWN.divide(Decimal(1), other.hi), UP.divide(Decimal(1), other.lo))

    def __pow__(self, exponent):
        value = Box(1)
        if not isinstance(exponent, int) or exponent < 0:
            raise ValueError("nonnegative exponent required")
        factor = self
        while exponent:
            if exponent & 1:
                value = value * factor
            factor = factor * factor
            exponent //= 2
        return value

    def probability(self):
        return Box(max(self.lo, 0), min(self.hi, 1))

    def root(self):
        # Decimal sqrt and ln are correctly rounded in the nearest context.
        if self.hi < 0:
            raise ArithmeticError("negative radicand")
        lower = 0 if self.lo <= 0 else NEAR.next_minus(NEAR.sqrt(self.lo))
        upper = 0 if self.hi == 0 else NEAR.next_plus(NEAR.sqrt(self.hi))
        return Box(lower, upper)

    def log(self):
        if self.lo <= 0:
            raise ArithmeticError("nonpositive argument")
        return Box(NEAR.next_minus(NEAR.ln(self.lo)), NEAR.next_plus(NEAR.ln(self.hi)))


def ent(mass):
    prob = mass.probability()
    if prob.lo == 0:
        # For x in [0,1], -x log x <= sqrt(x).
        return Box(0, prob.root().hi)
    return (Box(0) - prob) * prob.log()


def column(start, weight, survival, inverse_gain, cap):
    """rows[destination][loss] includes the prior weight of input start."""
    rows = [[Box(0) for _ in range(start+1)] for _ in range(cap+1)]
    for loss in range(start+1):
        left = start-loss
        base = weight * Box(comb(start, loss)) * survival**left * (Box(1)-survival)**loss
        mass = base * inverse_gain**(left+1)
        for dest in range(left, cap+1):
            rows[dest][loss] = mass
            mass = mass * (Box(1)-inverse_gain) * Box(dest+1) / Box(dest-left+1)
    return rows


def entropy_of_block(first, second, aa, bb):
    # Common loss supplies the same amplifier excitation in this shifted block.
    cross = sum(((one*two).root() for one, two in zip(first, second)), Box(0))
    gap = ((aa-bb)**2 + Box(4)*cross**2).root()
    return ent((aa+bb+gap)/Box(2)) + ent((aa+bb-gap)/Box(2))


def joint_entropy(rows, diag, tails, shift):
    extent = len(rows[0])
    value = ent(tails[0]) + ent(tails[1])
    for idx in range(extent):
        if idx+shift < extent:
            value = value + entropy_of_block(rows[0][idx], rows[1][idx+shift],
                                             diag[0][idx], diag[1][idx+shift])
        else:
            value = value + ent(diag[0][idx])
        if idx < shift:
            value = value + ent(diag[1][idx])
    return value


def evaluate(levels, weight, eta, noise, cap):
    survival = Box(2)/(Box(1)+eta+noise)
    inverse_gain = survival*eta
    rows = [column(level, prior, survival.probability(), inverse_gain.probability(), cap)
            for level, prior in zip(levels, (Box(1)-weight, weight))]
    diag = [[sum(row, Box(0)) for row in branch] for branch in rows]
    tails = [(prior-sum(branch, Box(0))).probability()
             for prior, branch in zip((Box(1)-weight, weight), diag)]
    total = sum((ent(low+high) for low, high in zip(*diag)), ent(tails[0]+tails[1]))
    return total - joint_entropy(rows, diag, tails, levels[1]-levels[0])


def check():
    half = Box(1)/Box(2)
    identity = evaluate((0,1), half, Box(1), Box(0), 2)
    if identity.lo < Decimal("0.6931") or identity.hi > Decimal("0.6932"):
        raise ArithmeticError("identity control")
    dephased = evaluate((0,1), half, Box(1), Box(0), 0)
    erased = evaluate((1,2), half, Box(1), Box(0), 0)
    if not dephased.lo <= 0 <= dephased.hi or erased.hi > Decimal("-0.6931"):
        raise ArithmeticError("overflow controls")
    for levels, weight in [((0,1), Box(2)/Box(3)), ((5,16), half)]:
        if evaluate(levels, weight, Box(1), Box(1), 96).hi >= 0:
            raise ArithmeticError("noise control")
    print("PASS identity, classical flag, erased reference and two r=1 controls")


def node(task):
    kind, index = task
    eta = Box(100+index)/Box(100)
    if kind == "low":
        bound = evaluate((0,1), Box(2)/Box(3), eta, Box(403)/Box(600), 48)
    elif kind == "high":
        bound = evaluate((5,16), Box(1)/Box(2), eta, Box(29)/Box(40), 96)
    else:
        raise ValueError("unknown input")
    if bound.lo <= Decimal("0.002" if kind == "low" else "0.001"):
        raise ArithmeticError((task, bound.lo, bound.hi))
    if UP.subtract(bound.hi,bound.lo) > Decimal("1e-28"):
        raise ArithmeticError(("wide", task, bound.lo, bound.hi))
    return f"{kind} {index} {bound.lo} {bound.hi}"


def logged_node(arguments):
    folder, task = arguments
    record = folder/f"{task[0]}_{task[1]}"
    if not record.exists():
        temp = record.with_suffix(".tmp")
        temp.write_text(node(task)+"\n")
        temp.replace(record)
    line = record.read_text().strip()
    if line.split()[:2] != [task[0],str(task[1])]:
        raise ArithmeticError("checkpoint mismatch")
    return line


def run_all(folder, threads, digest):
    folder = folder/digest
    folder.mkdir(parents=True,exist_ok=True)
    tasks = [(key, idx) for key, limit in [("low",67),("high",72)]
             for idx in range(-limit,limit+1)]
    with ProcessPoolExecutor(max_workers=threads) as pool:
        lines = list(pool.map(logged_node, [(folder, task) for task in tasks]))
    content = [f"SHA256 {digest}", *lines]
    for key in ("low", "high"):
        rows = [line.split() for line in lines if line.startswith(key+" ")]
        worst = min(rows,key=lambda row:Decimal(row[2]))
        if not all(Decimal(row[2])>Decimal(worst[3]) for row in rows if row!=worst):
            raise ArithmeticError("unresolved minimum")
        content.append(f"PASS {len(rows)} minimum "+" ".join(worst))
        print(content[-1])
    temp = folder/"bounds.tmp"
    temp.write_text("\n".join(content)+"\n")
    temp.replace(folder/"bounds.txt")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true")
    parser.add_argument("--threads",type=int)
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print("SHA256",digest)
    check()
    if args.test:
        print(node(("low",3)))
        print(node(("high",0)))
    elif args.out is not None and args.threads:
        run_all(args.out,args.threads,digest)
    else:
        parser.error("select --test or --out DIR --threads NUM")


if __name__ == "__main__":
    main()
