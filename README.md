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

## The Dedekind zeta function of ℚ(√5)

`dedekind/` (Mathlib only, `lake build Dedekind`) proves, for every number field `K` of degree 2
containing a square root of 5 and every `s` with `Re s > 1`,

    NumberField.dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ₅ s

(`GoldenDedekind.dedekindZeta_eq_zeta_mul_L`; `χ₅` is the quadratic character modulo 5), with the
instance `K = ℚ[X]/(X² − 5)` (`dedekindZeta_QSqrtFive`).

| File | Content |
|---|---|
| `GoldenIntegers.lean` | the ring of integers is `ℤ[θ]`, `θ² = θ + 1` |
| `GoldenSplitting.lean` | a prime `p` splits, is inert or ramifies according to `χ₅(p) = 1, −1, 0` (Kummer–Dedekind and quadratic reciprocity) |
| `IdealCount.lean` | the number of ideals of norm `n` is multiplicative, and its values at prime powers in each of the three cases |
| `GoldenSeries.lean` | a sequence with `a(n) = Σ_{d∣n} χ₅(d)` has Dirichlet series `ζ(s)·L(s, χ₅)` |
| `DedekindRat.lean` | `dedekindZeta ℚ s = riemannZeta s` for `Re s > 1` |
| `GoldenDedekind.lean` | the identity, and `dedekind_quotient`: there is an entire `g` with `g · ζ_ℚ = ζ_K` on `Re s > 1` (the case `k = ℚ`, `K = ℚ(√5)` of the quotient form of Dedekind's conjecture) |

`unconditional/UnconditionalThree.lean` joins this to the library of the next section:
`Unconditional.dedekind_golden_critical_line` states that `ζ(s)·L(s, χ₅)` equals `ζ_K(s)` for
`Re s > 1` and that all its zeros with `0 < Re s < 1` have real part `1/2`. The seven files of
`dedekind/` compile unchanged on that library's toolchain; the output of the `--trust=0` build of
8 December 2026 is `unconditional/BUILD-LOG-3.txt`.

The identity is classical. A Lean proof of `ζ_K = ζ·L(χ_D)` for quadratic fields is described in
I. Kimura, arXiv:2610.21511 (repository `iwaokimura/cln-imq-2k`, built on the TauCeti and AINTLIB
libraries), and the extended Riemann hypothesis for totally real fields is the subject of
arXiv:2612.00545. The proof here uses Mathlib alone and was written independently of both; neither
was compared line by line.

## Unconditional consequences

`unconditional/Unconditional.lean` imports module `Main` of L. Alpöge's Lean library of
20 November 2026, which proves `riemannHypothesis` (Mathlib's `RiemannHypothesis`) and
`LFunction_ne_zero_of_half_lt_re` (no zeros of Dirichlet L-functions to the right of 1/2), and
applies the theorems of this repository to them. The statements below carry no hypothesis on zeros.

The sources at tag `v1.6`, which contain these results and the Dedekind section above, are archived at
DOI: [10.5281/zenodo.25110187](https://doi.org/10.5281/zenodo.25110187).

| Lean theorem | Statement |
|---|---|
| `Unconditional.nonresidue_log_power` | for every `A > 2` there is `C` such that every odd prime `p` has a quadratic nonresidue `n ≤ C (log p)^A` |
| `Unconditional.squarefree_error` | the number of squarefree `n ≤ x` is `6x/π² + O(x^(2/5+ε))` |
| `Unconditional.heat_positivity` | the Gaussian zero sum is nonnegative for `0 < b ≤ 1` and all real `α` (Theorem 1, zero side) |
| `Unconditional.weil_positivity_criterion_rhs` | the right-hand side of Formal Conjectures' `weil_positivity_criterion`, for every smooth compactly supported test function `g` (compiled 17 December 2026, same build, standard axioms) |
| `Unconditional.gaussian_arithmetic_positivity` | the arithmetic side of the explicit formula is nonnegative on the same Gaussians |
| `Unconditional.consequences` | the remaining equivalents collected in `AlpogeRHWiring.Consequences`, among them Weil positivity and `ψ(x) = x + O(x^(1/2+ε))` |
| `Unconditional.golden_critical_line` | every zero of `ζ(s)·L(s, χ₅)` in the open critical strip has real part `1/2` (`χ₅` the quadratic character mod 5; `UnconditionalTwo.lean`) |
| `Unconditional.arithmetic_two_interval` | the arithmetic inequality of P. Danesh's two-interval criterion (arXiv, 7 November 2026) holds for every admissible width (`UnconditionalTwo.lean`) |

These bounds are classical consequences of the two hypotheses (the nonresidue bound is Ankeny's,
and sharper constants are known); what is here is a machine-checked derivation from the released
proof. That library is pinned to Lean `v4.33.1` and Mathlib `0df444a3`, so `unconditional/` holds
copies of the source files of this repository that these theorems use, adapted to that
toolchain, and thirteen files (`FleetGoldenHeckeBridge`, `FleetDanesh*`) that appear only here. `AlpogeRHWiring.lean` states each consequence with `RiemannHypothesis` as a hypothesis;
its header was written before the import existed. `Unconditional.lean` was compiled with
`lean --trust=0` against the library's compiled files on 8 December 2026; the output is
`unconditional/BUILD-LOG.txt` and `BUILD-LOG-2.txt` (axioms `propext`, `Classical.choice`, `Quot.sound`). Alpöge's
library is not redistributed here.

## A Hilbert–Pólya operator

`hilbert-polya/` imports module `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` of OpenAI's
[`math`](https://github.com/openai/math) repository (commit `0a7d702b`), which proves
`riemannHypothesis` (Mathlib's `RiemannHypothesis`), together with 65 top-level files of this
repository, unchanged. The statements below carry no hypothesis on zeros.

The nontrivial zeros are indexed with multiplicity by `ZeroSumLimit.Index`; `height x` is the real
number with `x`-th zero `= 1/2 + i·height x`. The operator is multiplication by `height` on
`ℓ²(Index)`, with domain the vectors `f` for which `height · f` is again in `ℓ²`.

| Lean theorem | Statement |
|---|---|
| `HilbertPolya.exists_selfAdjoint_operator` | there is a self-adjoint operator `A` on `ℓ²(Index)` (`A† = A`, Mathlib's `IsSelfAdjoint` for `LinearPMap`) such that `μ` is an eigenvalue of `A` exactly when `ζ(1/2 + iμ) = 0`, `1/2 + iμ` is not a trivial zero and is not `1` |
| `HilbertPolya.hilbertPolya` | the operator above is self-adjoint, has those eigenvalues, and its spectrum satisfies the explicit formula (`TraceInterface.RealSpectrumRealizes`) |
| `HilbertPolya.eigenvalue_real` | every eigenvalue is real |
| `HilbertPolya.norm_sq_spectral` | for real smooth compactly supported `g` with `∫ g(x) e^{±x/2} dx = 0`: `‖(ft g (height x))ₓ‖² = −W(g ⋆ g(−·))`, where `W` is Formal Conjectures' Weil functional (`FleetWeilCriterion.weilSum`: the archimedean term plus a sum over primes) |
| `HilbertPolya.operator_spectral` | the operator sends the vector of `g` to `i` times the vector of `g′` |
| `HilbertPolya.fiber_sum_eq_zero` | a vector of `ℓ²(Index)` orthogonal to the vectors of all such `g` has zero sum over the indices of each zero |
| `HilbertPolya.tsum_fiber_eq_zero` | (Mathlib only) if `Σₓ aₓ e^{iθₓs} = 0` for every real `s` and `Σₓ ‖aₓ‖ < ∞`, then for each `θ₀` the `aₓ` with `θₓ = θ₀` sum to zero |

So on the test functions with the form `g ↦ −W(g ⋆ g(−·))`, which is defined from the primes and
the archimedean term, the map `g ↦ i g′` is carried isometrically to multiplication by the heights
of the zeros, and the image spans, up to closure, the vectors that are constant on the indices of
each zero.

### The Hilbert space of the Weil form and its operator

A test function `a` (`HilbertPolya.TF`) is real, smooth, compactly supported, with
`∫ a(x) e^{±x/2} dx = 0`. `a.Q = −W(a ⋆ a(−·))` and `B a b = (Q(a + b) − Q(a) − Q(b)) / 2`, where `W`
is the Weil functional (`FleetWeilCriterion.weilSum`: the archimedean term plus a sum over primes).

`HilbertPolya.HP` (`Space.lean`) is the completion of the complex test functions `a + i·b` under the
Hermitian form `ip` built from `B`. Its definition uses `W` only. `vec a : HP` is the vector of `a`,
and `primeOperator` is a `LinearPMap` on `HP`. `HilbertPolya.hilbertPolya_prime`
(`PrimeOperator.lean`) is the conjunction of the first six rows:

| Lean theorem | Statement |
|---|---|
| `HilbertPolya.inner_vec` | `⟪vec a, vec b⟫ = B a b` |
| `HilbertPolya.dense_span_vec` | the vectors `vec a` span a dense subspace of `HP` |
| `HilbertPolya.primeOperator_isSelfAdjoint` | `primeOperator† = primeOperator` |
| `HilbertPolya.primeOperator_vec` | `primeOperator (vec a) = i · vec a′` |
| `HilbertPolya.primeOperator_unique` | a self-adjoint operator `S` on `HP` with `S (vec a) = i · vec a′` for every test function `a` equals `primeOperator` |
| `HilbertPolya.primeOperator_eigenvalue_iff` | `μ` is an eigenvalue of `primeOperator` exactly when `1/2 + iμ` is a nontrivial zero of `ζ` |
| `HilbertPolya.primeOperator_eigenspace_one` | two eigenvectors for the same eigenvalue are proportional |
| `HilbertPolya.primeOperator_resolvent` | if `1/2 + iμ` is not a nontrivial zero, then `primeOperator − μ` maps its domain onto `HP` with a bounded inverse |
| `HilbertPolya.equivZ` | a unitary map `HP ≃ ℓ²(Z)`, `Z` the set of nontrivial zeros, sending `vec a` to `(√(mZ ρ) · ft a (hZ ρ))_ρ` (`hZ ρ` the height, `mZ ρ` the order of `ρ`) and `primeOperator` to multiplication by `hZ` |

Supporting statements on `ℓ²(Z)`: `HilbertPolya.hilbertPolya_arithmetic` (`Main.lean`),
`norm_sq_U`, `inner_U`, `dense_span_U`, `unique_selfAdjoint`, `eigenvalue_iff_Z`, `eigenvector_single`,
`resolvent_Z`. `HilbertPolya.zetaOrder_conj` (`Symmetry.lean`): a nontrivial zero and its conjugate
have the same order. `HilbertPolya.transport_isSelfAdjoint` (`Transport.lean`, Mathlib only):
self-adjointness of a `LinearPMap` is preserved by a unitary map.

Related work: M. Suzuki, *On the Hilbert space derived from the Weil distribution*, Canad. J. Math.
(2025), [doi:10.4153/S0008414X25101739](https://doi.org/10.4153/S0008414X25101739), constructs this
completion assuming the Riemann hypothesis, identifies it with the weighted `ℓ²` space over the zeros
(Lemma 5.4) and shows that with the operator `ψ ↦ iψ′` it is a Hilbert–Pólya space with simple
eigenvalues (Section 6). The files here are a Lean formalization of that picture on top of the
formalized Riemann hypothesis, with the uniqueness and resolvent statements above.

The sources at tag `v1.8`, which contain this section, are archived at
DOI: [10.5281/zenodo.25467654](https://doi.org/10.5281/zenodo.25467654).

Compiled with Lean `v4.34.1` on 21 December 2026 (UTC); the output is `hilbert-polya/BUILD-LOG.txt`
(axioms `propext`, `Classical.choice`, `Quot.sound`). To repeat it, build that module in a checkout
of OpenAI's repository and run `OAI_LEAN=<checkout>/lean sh hilbert-polya/build.sh`. OpenAI's
library is not redistributed here.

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

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/weil-gaussian-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## License

Lean sources: Apache-2.0. Third-party code and credits are listed in `NOTICE`.
Paper (`paper/`): CC BY 4.0.
