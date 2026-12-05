# mathoverflow-283819

Lean 4 formalization and accompanying paper resolving MathOverflow question 283819 (*At what rates can creatures in a conservative cellular automata expand?*, posed by Joseph Van Name on October 19, 2017: https://mathoverflow.net/questions/283819).

## Summary

For a finite discrete pointed alphabet `A` with admissible weight `w : A -> Nat` (`w 0 = 0` and `0 < w a` for `a != 0`), a one-dimensional cellular automaton `phi : (Int -> A) -> (Int -> A)` is conservative if it preserves `totalWeight w x = tsum n, (w (x n) : ENat)`. For finite-weight `x`, write `growth phi x n = width ((phi^[n]) x)`, `powerGrowth r n = floor(1 + n^r)`, and `AsympEquiv f g` when `f n <= r * g (r * n)` and `g n <= s * f (s * n)` for all `n` and some `r, s > 0`.

Formalized results in `Mathoverflow283819.lean` (35 public definitions and 26 exported theorems):

- **Disproof of rationality and exact EXPSPACE exponent characterization**: `mathoverflow_283819`, `not_reversibleRealizableExponent_eq_rational`, `realizableExponent_iff_expSpace`, `reversibleRealizableExponent_iff_expSpace`, `unitWeightReversibleRealizableExponent_iff_expSpace`, `radiusOneReversibleRealizableExponent_iff_expSpace`, and `realizableExponent_iff_reversible` show that conservative, reversible conservative, unit-weight reversible conservative, and radius-one reversible conservative rules realize the exact same exponent set in `[0, 1]`, namely the deterministic-exponential-space (DSPACE(O(2^m))) reals in `[0, 1]`, strictly between `Q cap [0, 1]` and all computable reals in `[0, 1]`.
- **Algebraic, transcendental, and non-realizable computable exponents**: `rational_subset_reversibleRealizable`, `algebraic_subset_reversibleRealizable`, `inv_sqrt_two_reversibleRealizable`, `exists_transcendental_reversibleRealizable`, and `exists_computable_not_realizableExponent` prove reversible realizability of every real algebraic number in `[0, 1]` (including `1 / sqrt 2`) and the transcendental Liouville exponent `sum_{k >= 1} 4^{-k!}`, together with space-hierarchy separation from general computable reals.
- **Sharp weight threshold and non-power-law coarse rates**: `isCellularAutomaton_iff_hasRadius`, `isReversible_iff_inverse_ca`, `growth_linear_upper_bound`, `growth_eq_zero_of_weight_le_one`, `conservative_growth_dichotomy`, `monotone_realizable_dichotomy`, `not_isRealizableGrowth_polylog`, `weight_exponent_bounds`, `weight_two_dichotomy`, `weight_two_realizableExponent_iff`, `sharp_weight_threshold`, `sharp_weight_threshold_radiusOne`, `linear_div_log_reversibleRealizable`, and `not_powerGrowth_asympEquiv_linear_div_log` establish the exact minimum positive exponent `1 / (M - 1)` for total weight `M >= 3`, the `{0, 1}` dichotomy at weight `2`, polylogarithmic impossibility, and reversible weight-`5` realization of `floor(1 + (n + 2) / log(n + 2))`.

All 26 exported theorems compile with zero `sorry` declarations and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow283819.lean` -- self-contained Lean 4 formalization and proofs.
- `Challenge.lean`, `Solution.lean`, and `comparator.json` -- standalone challenge and solution modules for kernel comparison.
- `paper/mathoverflow_283819.tex` and `paper/mathoverflow_283819.pdf` -- accompanying mathematical paper.
- `formalization.yaml` -- structured project and alignment metadata.

## Build and Verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Submission

Palomar registry submission form: https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
