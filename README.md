# weil-gaussian-lean

Lean 4 / Mathlib formalization of Weil's explicit formula for the Riemann zeta function and of
criteria for the Riemann hypothesis stated on Gaussian test functions.

## Paper

`paper/heat_positivity.pdf` — J. C. Kerr, *A Gaussian form of Weil's positivity criterion for the
Riemann hypothesis*. DOI: [10.5281/zenodo.24578252](https://doi.org/10.5281/zenodo.24578252) (all versions; version 2 is 10.5281/zenodo.24633881).
The Lean sources at tag `v1.1` are archived at DOI: [10.5281/zenodo.24578750](https://doi.org/10.5281/zenodo.24578750).

| Statement in the paper | Lean theorem |
|---|---|
| Explicit formula for Gaussians (1) | `FleetPrimePoleBoundRH.zero_trace_eq_rhs` |
| Theorem 1, zero side | `FleetHeatPositivityRH.RH_iff_heat_positivity` |
| Theorem 1, arithmetic side | `FleetHeatPositivityRH.RH_iff_rhs_positivity` |
| Corollary 2 | `FleetTwoPointConvexity.RH_iff_twoPoint` |
| Theorem 3 | `FleetPrimeOnlyRH.RH_iff_primeOnly_bound` |

`RiemannHypothesis` is Mathlib's definition. The theorems above depend only on the axioms
`propext`, `Classical.choice` and `Quot.sound`; `AxiomAudit.lean` prints the axioms of each
audited theorem.

## Sign uncertainty constant

`paper/sign_uncertainty.pdf` — J. C. Kerr, *An explicit upper bound for the sign uncertainty constant in
dimension one, verified in Lean*. DOI: [10.5281/zenodo.24816541](https://doi.org/10.5281/zenodo.24816541). The sign uncertainty constant of Bourgain, Clozel and Kahane in dimension one
(Problem 6.11 of Georgiev, Gómez-Serrano, Tao and Wagner) is at most `7887/(8192π) < 0.30646`.

| Statement in the paper | Lean theorem |
|---|---|
| Lemma 2 | `FleetSignUncertainty.eig_hornerTP` |
| Lemma 3 | `FleetSignUncertainty.leavesOK_pos`, `FleetSignUncertainty.tail_pos` |
| `Q > 0` on `[7887/4096, ∞)` | `FleetSignUncertainty.sig_pos` |
| Theorem 1 | `FleetSignUncertainty.signUncertaintyConstant_le_cert`, `FleetSignUncertainty.signUncertaintyConstant_lt` |

```bash
lake build FleetSignUncertaintyCert1 && lake build FleetSignUncertaintyCert2 && lake build FleetSignUncertaintyCert3
lake build FleetSignUncertainty
lake env lean verification/SignUncertaintyAxioms.lean
```

Each `Cert` module takes about 20 minutes and about 10 GB of memory.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0` (see `lean-toolchain` and `lake-manifest.json`).

```bash
lake exe cache get
lake build FleetPrimePoleBoundRH FleetHeatPositivityRH FleetTwoPointConvexity FleetPrimeOnlyRH
```

`lake build` builds every module, including the vendored code under `OAI/`.

## Layout

- top level: explicit formula, Gaussian test functions, criteria
- `Kerr/`: number-theory modules shared with other projects
- `OAI/`: third-party code, see `NOTICE`

## Build record

`verification/` holds the build logs and the axiom printouts for the theorems cited in the two papers.

## License

Lean sources: Apache-2.0. Third-party code and credits are listed in `NOTICE`.
Paper (`paper/`): CC BY 4.0.
