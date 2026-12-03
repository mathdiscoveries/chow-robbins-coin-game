# Chow-Robbins Coin Game: Polynomial SOS Supermartingales, Unconditional V(5, 3) = 5/8, Catalan-Wallis TOSS Family, Crossing-Pigeonhole Barrier, and Small-n Elton Formula Mismatches

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/chow-robbins-coin-game
- **Repository:** https://github.com/mathdiscoveries/chow-robbins-coin-game
- **License:** Apache-2.0

## Scope

This package proves 97 compared theorems (`97 / 98 = 99.0%` exact claim coverage) in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry`, zero `native_decide`, standard axioms only), covering the Chow–Robbins finite- and infinite-horizon optimal stopping model, Bellman optimality equation, non-negative supermartingale OST, supermartingale-backed real backward-DP horizon monotonicity, the polynomial SOS supermartingale hierarchy (`Φ_b`, `Ψ_3`, `Ψ_4`, `Ψ_6^(7/8)`), closed-form stopping regions `(2h - n)^2 >= 2n + 1` and `64(2h - n)^2 >= 49n` (for `n >= 1, h <= n, 2h - n > 0`), exact `IsLeast` certifying dyadic horizons `27, 62, 134, 318` with conditional one-step dyadic horizon propagation, unconditional `V(5, 3) = 5/8`, the Catalan–Wallis `n >= 19` infinite `TOSS` family, the `J_r(n)` two-term recurrence and 2D parity rationality/irrationality dichotomy, the `sqrt(2/pi)` horizontal first-passage ceiling, `U_tail`, Shepp operator identities, Taylor–Lagrange drift, complete unconditional degree-56/55 Hermite–Shepp terminal envelope certification and global bracket `gluedLowerVal e1PolySub m h <= valAt h m <= gluedUpperVal e1PolySup m h` for all `m >= 95,001` and `h <= m` (`e1_taylor_shift_envelope_n95001`), banded row-update soundness, both-parity `Theta(X^(1-gamma))` crossing-pigeonhole tightness (for `alpha, C > 0`, `0 < gamma < 1/2`, and differentiable remainder `R` with `sqrt(t) R'(t) -> 0`, without Diophantine hypotheses) and `Theta(X^(17/24))` Elton tightness, unconditional `h*(8) = 5`, unconditional pure-kernel `riemannZeta (-1/2)` and Shepp root enclosures certifying `c_1` and all five small-`n` Elton 3-term formula ceiling values `{6, 17, 117, 156, 201}` at `n in {8, 28, 220, 296, 384}` (`elton_five_ceilings_unconditional_of_shepp_and_zeta`, retiring former barrier `E3`, alongside the 2,500-term radical sum, 14-digit Dalzell `pi`, and Euler–Maclaurin bridges), plus 96-bit-stride SWAR soundness including the `2^66 - 2` per-lane clearing mask and edge-lane isolation. Only one remaining external item outside the Lean kernel (`E2`) is documented in `ChowRobbins/BARRIERS.md`.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
