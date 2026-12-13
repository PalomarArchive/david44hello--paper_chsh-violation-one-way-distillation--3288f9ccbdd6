"""Independent finite oscillator check. Only exact integer and rational operations."""
# version 0.10 - Two-dimensional determinants and binary enclosures for entropy in nats.
import argparse
import hashlib
from fractions import Fraction
from math import isqrt
from pathlib import Path

BITS = 88
SCALE = 1 << BITS
TERMS = 32
CUTOFF = 48
WEIGHT_ZERO = Fraction(1, 3)
WEIGHT_ONE = 1 - WEIGHT_ZERO


def log_ticks(numerator, denominator):
    """Bound SCALE * log(numerator/denominator) on [1,2] by the atanh series."""
    assert denominator > 0 and denominator <= numerator <= 2 * denominator
    top = numerator - denominator
    bottom = numerator + denominator
    power = SCALE * top // bottom
    total = 0
    for step in range(TERMS):
        total += (2 * power) // (2 * step + 1)
        power = power * (top * top) // (bottom * bottom)
    # Each power loses <9/8 ticks, each summand <4, the omitted tail <1.
    return total, total + 4 * TERMS + 1


LOG_TWO = log_ticks(2, 1)


def entropy_ticks(index):
    """Enclose -x log x at x=index/SCALE, allowing up to 2/SCALE input error."""
    assert 0 <= index <= SCALE
    slack = 2 * (BITS + 2)
    if index == 0:
        return 0, slack
    exponent = index.bit_length() - 1
    lo, hi = log_ticks(index, 1 << exponent)
    low = (BITS - exponent) * LOG_TWO[0] - hi
    high = (BITS - exponent) * LOG_TWO[1] - lo
    return (max(0, index * low // SCALE - slack),
            (index * high + SCALE - 1) // SCALE + slack)


def lower_grid(value):
    assert 0 <= value <= 1
    return (value.numerator * SCALE) // value.denominator


def eigen_grids(trace, determinant):
    """Lower dyadic endpoints within two ticks of both nonnegative eigenvalues."""
    assert 0 <= trace <= 1 and determinant >= 0
    discriminant = trace * trace - 4 * determinant
    assert discriminant >= 0
    root = isqrt((discriminant.numerator * SCALE**2) // discriminant.denominator)
    floor_trace = lower_grid(trace)
    return (floor_trace + root) // 2, max(0, (floor_trace - root - 1) // 2)


def sum_entropy(grid):
    left = right = 0
    for index in grid:
        low, high = entropy_ticks(index)
        left += low
        right += high
    return left, right


def spectra(eta, noise, cutoff):
    """Input weights 1/3, 2/3. eta=1/tau, noise=y/tau. Flag all levels >cutoff."""
    assert eta > 0 and noise >= abs(eta - 1) and cutoff >= 1
    survival = 2 / (1 + eta + noise)
    inverse_gain = survival * eta
    tail = 1 - inverse_gain
    assert 0 < survival <= 1 and 0 < inverse_gain <= 1
    thermal = [inverse_gain * tail**level for level in range(cutoff + 1)]
    vacuum = [WEIGHT_ZERO * mass for mass in thermal]
    lost = [WEIGHT_ONE * (1 - survival) * mass for mass in thermal]
    transmitted = [Fraction(0)] + [
        WEIGHT_ONE * survival * level * inverse_gain * thermal[level - 1]
        for level in range(1, cutoff + 1)]
    excited = [loss + signal for loss, signal in zip(lost, transmitted)]
    overflow_zero = WEIGHT_ZERO * tail**(cutoff + 1)
    overflow_one = WEIGHT_ONE * (tail**(cutoff + 1)
                      + survival * (cutoff + 1) * inverse_gain * tail**cutoff)
    assert sum(vacuum) + overflow_zero == WEIGHT_ZERO
    assert sum(excited) + overflow_one == WEIGHT_ONE
    receiver = [lower_grid(first + second) for first, second in zip(vacuum, excited)]
    receiver.append(lower_grid(overflow_zero + overflow_one))
    joint = [lower_grid(value) for value in
             (excited[0], vacuum[-1], overflow_zero, overflow_one)]
    for level in range(cutoff):
        trace = vacuum[level] + excited[level + 1]
        # The squared off-diagonal term cancels the transmitted contribution.
        determinant = vacuum[level] * lost[level + 1]
        joint.extend(eigen_grids(trace, determinant))
    for grid in (receiver, joint):
        assert 0 <= SCALE - sum(grid) <= 2 * len(grid)
    return receiver, joint


def information(eta, noise, cutoff):
    receiver, joint = spectra(eta, noise, cutoff)
    recv_low, recv_high = sum_entropy(receiver)
    joint_low, joint_high = sum_entropy(joint)
    return recv_low - joint_high, recv_high - joint_low


def tests():
    assert 9 * SCALE < 4 * 3**(2 * TERMS + 1)
    assert LOG_TWO[0] * 1000000 > 693147 * SCALE
    assert LOG_TWO[1] * 1000000 < 693148 * SCALE
    assert log_ticks(1, 1)[0] == 0
    assert eigen_grids(Fraction(1), Fraction(1, 4))[0] == SCALE // 2
    # Identity. Receiver entropy is h(1/3), joint state pure.
    low, high = information(Fraction(1), Fraction(0), 2)
    assert 636514 * SCALE < 1000000 * low <= 1000000 * high < 636515 * SCALE
    # Pure loss at 1/2 is self-complementary, at 1/3 antidegradable.
    low, high = information(Fraction(2), Fraction(1), 2)
    assert low <= 0 <= high and (high - low) * 10**18 < SCALE
    assert information(Fraction(3), Fraction(2), 2)[1] < 0
    # An amplifier with substantial overflow exercises both reference flags.
    receiver, joint = spectra(Fraction(1, 2), Fraction(1, 2), 1)
    assert receiver[-1] == lower_grid(Fraction(7, 12))
    assert joint[2:4] == [lower_grid(Fraction(1, 12)), lower_grid(Fraction(1, 2))]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test", action="store_true", required=True)
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    tests()
    print("SHA256", hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print("natural log, tick denominator", SCALE, "output cutoff", CUTOFF)
    noise = Fraction(403, 600)
    grid = [1 + Fraction(index, 100) for index in range(-67, 68)]
    assert grid[0] <= Fraction(1, 3) and grid[-1] >= Fraction(5, 3)
    assert noise - Fraction(2, 3) == Fraction(1, 200)
    assert all(right - left <= Fraction(1, 100)
               for left, right in zip(grid, grid[1:]))
    results = []
    for index, eta in enumerate(grid, -67):
        low, high = information(eta, noise, CUTOFF)
        assert low * 500 > SCALE, (index, low, high)
        assert (high - low) * 10**17 < SCALE
        print(index, eta, low, high)
        results.append((low, high, index))
    assert len(results) == 135
    print("minimum lower tick, associated upper tick and index", min(results))
    print("minimum upper tick", min(upper for _, upper, _ in results))
    print("PASS 135/135 above 1/500 nats")


if __name__ == "__main__":
    main()
