"""Directed rational certificate for an equally weighted pair of oscillator levels."""
# version 0.10 - Cancel common radicals analytically before dyadic diagonalization.
import argparse
import hashlib
from fractions import Fraction as F
from math import comb
from pathlib import Path
import profile_rational as grid


def masses(level, output, survive, inv_gain):
    """Return the contributions grouped by the number of lost photons."""
    return [comb(level,loss) * survive**(level-loss) * (1-survive)**loss
            * comb(output,level-loss) * inv_gain**(level-loss+1)
            * (1-inv_gain)**(output-level+loss) if level-loss <= output else F(0)
            for loss in range(level+1)]


def cross_squared(lower, gap, output, first, second, survive, inv_gain):
    """Sum coherent amplitudes for matched losses using a common radical."""
    common = comb(lower+gap,gap)*comb(output+gap,gap)*(survive*inv_gain)**gap
    amplitude = F(0)
    for loss, value in enumerate(first):
        divisor = comb(lower+gap-loss,gap)
        assert second[loss] * divisor**2 == value * common
        amplitude += value / divisor
    return common * amplitude**2


def information(eta, noise, lower, higher, weight, cutoff):
    assert 0 <= lower < higher <= cutoff and F(0) < weight < F(1)
    assert eta > 0 and noise >= abs(eta-1)
    survive = F(2)/(1+eta+noise)
    inv_gain = survive * eta
    gap = higher - lower
    first = [masses(lower, out, survive, inv_gain) for out in range(cutoff+1)]
    second = [masses(higher, out, survive, inv_gain) for out in range(cutoff+1)]
    left = [weight*sum(row) for row in first]
    right = [(1-weight)*sum(row) for row in second]
    overflow = [weight-sum(left), 1-weight-sum(right)]
    assert min(overflow) >= 0
    receiver = [grid.lower_grid(x+y) for x,y in zip(left,right)]
    receiver.append(grid.lower_grid(sum(overflow)))
    # Unpaired diagonals, and two separate subnormalized reference populations.
    joint = [grid.lower_grid(x) for x in right[:gap] + left[-gap:] + overflow]
    for out in range(cutoff+1-gap):
        square = cross_squared(lower, gap, out, first[out], second[out+gap],
                               survive, inv_gain)
        trace = left[out]+right[out+gap]
        determinant = left[out]*right[out+gap]-weight*(1-weight)*square
        joint.extend(grid.eigen_grids(trace,determinant))
    assert len(joint) == 2*len(receiver) == 2*(cutoff+2)
    for spectrum in (joint,receiver):
        assert 0 <= grid.SCALE-sum(spectrum) <= 2*len(spectrum)
    low, high = grid.sum_entropy(receiver)
    sub_low, sub_high = grid.sum_entropy(joint)
    return low-sub_high, high-sub_low


def tests():
    grid.tests()
    for eta,noise in [(F(1),F(0)), (F(3,4),F(2,3)), (F(5,3),F(2,3))]:
        assert information(eta,noise,0,1,F(1,3),10) == grid.information(eta,noise,10)
    args = (5,16,F(1,2),96)
    low, high = information(F(1),F(0),*args)
    assert low <= grid.LOG_TWO[0] and high >= grid.LOG_TWO[1]
    low, high = information(F(2),F(1),*args)
    assert low <= 0 <= high
    assert information(F(3),F(2),*args)[1] < 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for source in [Path(__file__),Path(grid.__file__)]:
        print("SHA256",hashlib.sha256(source.read_bytes()).hexdigest(),source.name)
    tests()
    noise = F(29,40)
    radius = F(18,25)
    assert noise-radius == F(1,200)
    values = []
    print("natural log, tick denominator", grid.SCALE, "output cutoff", 96)
    for index in range(-72,73):
        eta = 1 + F(index,100)
        assert abs(eta-1) <= radius
        low, high = information(eta,noise,5,16,F(1,2),96)
        print(index, eta, low, high)
        assert low*1000 > grid.SCALE, (index,low,high)
        assert (high-low)*10**17 < grid.SCALE
        values.append((low,high,index))
    assert len(values) == 145
    print("minimum lower tick, associated upper tick and index", min(values))
    print("minimum upper tick", min(high for _,high,_ in values))
    print("PASS 145/145 above 1/1000 nats")


if __name__ == "__main__":
    main()
