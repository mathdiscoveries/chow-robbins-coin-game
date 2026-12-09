# Chow-Robbins Coin Game: Polynomial SOS Supermartingales, Unconditional V(5, 3) = 5/8, Catalan-Wallis TOSS Family, Crossing-Pigeonhole Barrier, and Small-n Elton Formula Mismatches

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/chow-robbins-coin-game
- **Repository:** https://github.com/mathdiscoveries/chow-robbins-coin-game
- **License:** Apache-2.0

## Scope

This package proves 97 compared theorems (`97 / 98 = 99.0%` exact claim coverage) in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`; `Solution.lean` and the library modules have zero `sorry` and zero `native_decide` and use standard axioms only, while `Challenge.lean` holds the 97 statements as intentional `sorry` placeholders for the Palomar Comparator), covering the Chow–Robbins finite- and infinite-horizon optimal stopping model, Bellman optimality equation, non-negative supermartingale OST, supermartingale-backed real backward-DP horizon monotonicity, the polynomial SOS supermartingale hierarchy (`Φ_b`, `Ψ_3`, `Ψ_4`, `Ψ_6^(7/8)`), closed-form stopping regions `(2h - n)^2 >= 2n + 1` and `64(2h - n)^2 >= 49n` (for `n >= 1, h <= n, 2h - n > 0`), exact `IsLeast` certifying dyadic horizons `27, 62, 134, 318` with conditional one-step dyadic horizon propagation, unconditional `V(5, 3) = 5/8`, the Catalan–Wallis `n >= 19` infinite `TOSS` family, the `J_r(n)` two-term recurrence and 2D parity rationality/irrationality dichotomy, the `sqrt(2/pi)` limit `1 < (s + r) J_r(n)` (`s >= sqrt(2n/pi)`) of the first-passage `TOSS` criterion, `U_tail`, Shepp operator identities, Taylor–Lagrange drift, complete unconditional degree-56/55 Hermite–Shepp terminal envelope certification and global bracket `gluedLowerVal e1PolySub m h <= valAt h m <= gluedUpperVal e1PolySup m h` for all `m >= 95,001` and `h <= m` (`e1_taylor_shift_envelope_n95001`), banded row-update soundness, both-parity `Theta(X^(1-gamma))` crossing-pigeonhole tightness (for `alpha, C > 0`, `0 < gamma < 1/2`, and remainder `R` differentiable on `[t0, infinity)` for some `t0 > 0` with `sqrt(t) R'(t) -> 0`, without Diophantine hypotheses) and `Theta(X^(17/24))` Elton tightness, unconditional `h*(8) = 5`, unconditional pure-kernel `riemannZeta (-1/2)` and Shepp root enclosures certifying `c_1` and all five small-`n` Elton 3-term formula ceiling values `{6, 17, 117, 156, 201}` at `n in {8, 28, 220, 296, 384}` (`elton_five_ceilings_unconditional_of_shepp_and_zeta`, retiring former barrier `E3`, alongside the 2,500-term radical sum, 14-digit Dalzell `pi`, and Euler–Maclaurin bridges), plus 96-bit-stride SWAR soundness including the `2^66 - 2` per-lane clearing mask and edge-lane isolation. Only one remaining external item outside the Lean kernel (`E2`) is documented in `ChowRobbins/BARRIERS.md`. Counted by the companion paper's results, 39 of 40 main results and 15 of 16 abstract claims are proved in Lean; `E2` is the one main and abstract result certified only outside Lean.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Y. S. Chow and Herbert Robbins**, *"On optimal stopping rules for S_n/n"* (`doi:10.1215/ijm/1256068146`) — Formulates the fair coin-tossing S_n/n optimal stopping problem and proves monotonicity of the stopping boundary; Bellman optimality and head monotonicity are proved in pure-kernel Lean 4 as valAt_bellman and chowRobbinsVal_mono_heads.
- **Aryeh Dvoretzky**, *"Existence and properties of certain optimal stopping rules"* (Proc. Fifth Berkeley Symp. Math. Statist. Probab. 1 (1967), 441-452) — Establishes continuous-initial-heads shift monotonicity; formalized in Lean via library lemma valHorizReal_add_le and compared theorem stop_of_real_supermartingale_tangent.
- **Olle Häggström and Johan Wästlund**, *"Rigorous computer analysis of the Chow-Robbins game"* (`doi:10.4169/amer.math.monthly.120.10.893`) — First proved stopping is optimal at (5, 3) with V(5, 3) = 5/8 via horizon-truncation backward induction; independently proved unconditionally inside the Lean 4 kernel as contVal_five_three_lt_five_eighths and chowRobbinsVal_five_three_eq_five_eighths.
- **John H. Elton**, *"Exact solution to the Chow-Robbins game for almost all n, by using a Catalan triangle"* (`doi:10.1017/apr.2025.6`) — Proves the 3-term asymptotic expansion with O(n^(-7/24)) remainder and O(X^(17/24)) upper bound on undecided integers; crossing_pigeonhole_tightness_both_parities (for alpha, C > 0, 0 < gamma < 1/2, R differentiable on [t0, infinity) for some t0 > 0 with sqrt(t) R'(t) -> 0) and crossing_pigeonhole_elton_17_24 prove matching Theta(X^(1-gamma)) / Theta(X^(17/24)) bounds on both parity classes of the approximant-defined uncertain set U(X) without Diophantine hypotheses, while elton_five_ceilings_unconditional_of_shepp_and_zeta unconditionally evaluates the 3-term ceiling formula at n in {8, 28, 220, 296, 384} (the mismatch ceil = 6 != 5 = h*(8) is proved in Lean via optimal_threshold_n8_eq_5; the true thresholds at the other four indices come from the external atlas E2) directly from Mathlib's riemannZeta (-1/2) and the unique non-negative root of sheppFn.
- **T. L. Lai, Y.-C. Yao, and F. AitSahlia**, *"Corrected random walk approximations to free boundary problems in optimal stopping"* (`doi:10.1239/aap/1189518637`) — Establishes the -1/2 second-order corrected random-walk free-boundary approximation whose 12 small-n mismatches against exact stopping thresholds for 1 <= n <= 512 are recorded by the external SWAR atlas (E2 in ChowRobbins/BARRIERS.md).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
