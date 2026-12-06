#!/usr/bin/env python3
"""BCC pass rate per ML-DSA level, in the uniform-w model.

The boundary-clearance check (BCC, `talus_core::bcc::bcc_holds`) passes when every one of
the k*256 low parts r0 of Decompose(w) satisfies |r0| < gamma2 - tau*eta.

This script prints, for ML-DSA-44/65/87 (constants from crates/talus-core/src/level.rs):

  closed form   p = (1 - 2*beta/alpha)^(k*256), alpha = 2*gamma2, beta = tau*eta
                (the formula used by the `test_bcc_rate_statistical` test in talus-core);
  exact         the same probability computed exactly for w uniform mod q under the
                FIPS 204 Decompose (0.2% to 0.6% below the closed form).

With --mc TRIALS it also runs a Monte Carlo over uniform w mod q with the FIPS 204
Decompose, mirroring `estimate_bcc_rate` in talus-core, and exits with status 1 if the
estimate is more than --sigmas standard errors away from the closed form or from the
exact value. (From about 10^6 trials per level the gap between the closed form and
the exact value becomes resolvable, and the closed-form check is then expected to fail.)

All numbers are for the uniform-w model: they are not measured acceptance rates of the
protocol. Standard library only.

    python scripts/bcc_rate.py
    python scripts/bcc_rate.py --mc 20000 --seed 1
"""

import argparse
import math
import random
import sys

Q = 8380417
N = 256

# name: (k, eta, tau, gamma2), as in crates/talus-core/src/level.rs
LEVELS = {
    "ML-DSA-44": (4, 2, 39, (Q - 1) // 88),
    "ML-DSA-65": (6, 4, 49, (Q - 1) // 32),
    "ML-DSA-87": (8, 2, 60, (Q - 1) // 32),
}


def decompose_r0(r, gamma2):
    """FIPS 204 Algorithm 36 (Decompose), returning only r0."""
    r = r % Q
    r0 = r % (2 * gamma2)
    if r0 > gamma2:
        r0 -= 2 * gamma2
    if r - r0 == Q - 1:
        r0 -= 1
    return r0


def closed_form(k, eta, tau, gamma2):
    beta = tau * eta
    alpha = 2 * gamma2
    return (1.0 - 2.0 * beta / alpha) ** (k * N)


def exact_coeff_pass_count(eta, tau, gamma2):
    """Number of w in [0, q) whose r0 passes |r0| < gamma2 - tau*eta.

    Every full block [j*2*gamma2, (j+1)*2*gamma2) except the last one maps onto each
    r0 in (-gamma2, gamma2] exactly once; the last block and w = q-1 are enumerated
    directly because Decompose shifts them when r - r0 = q - 1."""
    bound = gamma2 - tau * eta
    block = 2 * gamma2
    m = (Q - 1) // block
    assert m * block == Q - 1
    per_block = 2 * bound - 1  # r0 in (-gamma2, gamma2] with |r0| < bound
    count = (m - 1) * per_block
    for w in range((m - 1) * block, Q):
        if abs(decompose_r0(w, gamma2)) < bound:
            count += 1
    return count


def monte_carlo(k, eta, tau, gamma2, trials, rng):
    bound = gamma2 - tau * eta
    passed = 0
    for _ in range(trials):
        for _ in range(k * N):
            if abs(decompose_r0(rng.randrange(Q), gamma2)) >= bound:
                break
        else:
            passed += 1
    return passed / trials


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--mc", type=int, default=0, metavar="TRIALS",
                    help="also run a Monte Carlo check with this many trials per level")
    ap.add_argument("--seed", type=int, default=1, help="Monte Carlo seed (default 1)")
    ap.add_argument("--sigmas", type=float, default=4.0,
                    help="Monte Carlo tolerance in standard errors (default 4)")
    args = ap.parse_args()

    rng = random.Random(args.seed)
    failed = False
    print("BCC pass rate, uniform-w model (not a measured protocol acceptance rate)")
    header = f"{'level':<10} {'k*256':>6} {'gamma2':>7} {'tau*eta':>7} {'closed form':>12} {'exact':>8}"
    if args.mc:
        header += f" {'monte carlo':>12} {'z(cf)':>6} {'z(ex)':>6}"
    print(header)
    for name, (k, eta, tau, gamma2) in LEVELS.items():
        cf = closed_form(k, eta, tau, gamma2)
        ex = (exact_coeff_pass_count(eta, tau, gamma2) / Q) ** (k * N)
        line = f"{name:<10} {k * N:>6} {gamma2:>7} {tau * eta:>7} {cf:>12.4f} {ex:>8.4f}"
        if args.mc:
            est = monte_carlo(k, eta, tau, gamma2, args.mc, rng)
            se = math.sqrt(ex * (1 - ex) / args.mc)
            z_cf = (est - cf) / se
            z_ex = (est - ex) / se
            line += f" {est:>12.4f} {z_cf:>6.2f} {z_ex:>6.2f}"
            if max(abs(z_cf), abs(z_ex)) > args.sigmas:
                failed = True
                line += "  DISAGREES"
        print(line)
    if args.mc:
        print(f"Monte Carlo: {args.mc} trials per level, seed {args.seed}, "
              f"tolerance {args.sigmas} standard errors: {'FAIL' if failed else 'ok'}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
