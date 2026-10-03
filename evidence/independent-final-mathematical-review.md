# Independent final mathematical review

Reviewed 2026-10-03 UTC. Scope: the seven source/configuration files identified below, independently checked against the primary Milgrom–Shannon (1994) paper and the proof plan recorded earlier in `reviews/independent-mathematical-review.md`. This review performs no publication or intake action.

## SHA-256-bound snapshot

| File | SHA-256 |
|---|---|
| `MilgromShannon/Definitions.lean` | `fed403df0b6bd1c0c536329b65811123427fc19cc56674f0ab263a82b4c70b2e` |
| `MilgromShannon/Characterization.lean` | `cae7fcd60cd07908c9169251c021e5a0c2531ef725b6d56ebe2506eb7ef887d2` |
| `MilgromShannon/Corollaries.lean` | `67f8a2dbcc72681ddc537095ff6c36fc7ee24a7c84b626959baef4f3f2b3e794` |
| `MilgromShannon/Examples.lean` | `1997a62cf2c4eca4924ce567da75d62ff44a9211ee94a3bffe4bc2a2290ce4f6` |
| `Challenge.lean` | `ffa1cfdfe62bc7d4a2ac2e7ad344cfb4adeb5d79a94a550b5d931e3ff0b0abfd` |
| `Solution.lean` | `4ea303df7b01f5e95341aedf358f2d3b5135bc041677ad9b958803e6b36ba3d3` |
| `comparator.json` | `a05bd4939d3cc9766bd8bf21eb429f39a85b1ffbaab41e216a637ab0f86c4b1b` |

The hashes were obtained before and after reading the files; they were unchanged. Any later change to one of these files lies outside this snapshot.

This refreshed snapshot follows a parent-reported first Comparator run that rejected differing generated universe names between the Challenge and Solution contracts. That was a structural contract mismatch, not a changed mathematical theorem. The refreshed source explicitly declares independent universes `u v` and types `X : Type u`, `T : Type v` in the definitions, characterization, Challenge and Solution. The Challenge's repeated section-variable declaration preserves those same universes, and the Solution's inherited section variables use the identical explicit binders. No universe equality, small-type restriction, typeclass strengthening or new mathematical assumption is introduced. The refreshed source therefore preserves full independent universe polymorphism. This source review does not itself claim that the rerun of Comparator passed.

## Decision: mathematical PASS

No mathematical, quantifier, vacuity or source-correspondence defect was found in the reviewed snapshot.

### Full theorem and genuine definitions

The main theorem is an actual biconditional. Its left side quantifies over every comparable parameter pair and every pair of strongly ordered arbitrary subsets of the action lattice. Its right side requires quasisupermodularity of every parameter section and both ordinary single-crossing clauses. The action type requires only `Lattice`; the parameter type requires only `PartialOrder`; the objective is real-valued.

All seven selected definitions in `Challenge.lean` and `Solution.lean` have their genuine mathematical bodies. They agree with their substantive-library counterparts by definitional equality. `Solution.lean` proves the selected `MS1994.monotonicity_iff` by the theorem in the distinct `MilgromShannon` namespace. `Challenge.lean` has a complete standalone reference proof without importing that library. `comparator.json` selects the actual biconditional and all seven relevant definitions, with exact matching names and only the three standard permitted axioms listed.

The independent primary-source inspection rendered printed pages 159, 160, 162 and 163 of the Stanford PDF. Theorem 4 appears on printed page 162, physical PDF page 7. The formal definitions have the orientation used there: a lower-set element's meet belongs to the lower set, and the join belongs to the upper set. Neither a feasible set nor its argmax is required to be nonempty.

### Correct handling of both proof directions

Sufficiency obtains feasible meet and join points from the strong-set premise. It first transfers the meet-versus-lower-optimizer comparison to the upper parameter by single crossing, then applies quasisupermodularity at that parameter. This valid order of steps establishes join optimality from the weak clauses. If the original lower optimizer were strictly preferred to the meet, the strict clauses would force the upper join to be strictly preferred to the upper optimizer, contradicting its optimality. This establishes meet optimality.

Necessity uses the two strongly ordered pair sets `{x ⊓ y,x}` and `{y,x ⊔ y}` to recover both complementarity clauses, and the chain pair `{x,y}` when `x ≤ y` to recover both single-crossing clauses. In each weak-clause argument, forced join optimality contradicts the failed conclusion. In each strict-clause argument, forced meet optimality contradicts the strict premise. The witnesses construct their optimizers directly from the assumed two-point payoff comparisons.

No global optimizer-existence theorem, finite-type restriction, compactness, continuity or completeness assumption occurs in these arguments. Empty argmax comparisons are vacuous, including for infinite unbounded objectives. The implementation does not treat the strong-set relation as a partial order on all subsets; it explicitly supplies self-comparison only for appropriate feasible sets.

### Exact bridge to the source's strict-order binders

`singleCrossing_iff_strict_orders` proves the equivalence between the package's weak-order binders and the paper's strictly distinct comparable action and parameter pairs. In the converse proof, equality of parameters leaves the original comparison unchanged, and equality of actions gives reflexivity for the weak clause and an impossible premise for the strict-comparison clause. This proof works for partial orders rather than silently assuming totality.

`StrictComparisonSingleCrossing` now names the strict-to-strict clause explicitly. Its documentation distinguishes this clause from the paper's stronger, separately named strict single-crossing property, which has a weak-to-strict implication. This resolves the earlier presentation concern.

### Corollaries

The fixed-sublattice corollary correctly supplies `StrongSetLE S S`, the sublattice-of-optimizers corollary allows an empty argmax, and the singleton comparison theorem correctly reduces the strong-set relation to the underlying lattice order. The unique-optimizer corollary genuinely assumes the stated singleton identity, so it does not silently assert existence or uniqueness. Quasisupermodularity of every function on a linearly ordered action space follows by splitting the two possible orders and evaluating meet and join.

### Counterexamples distinguish every ordinal clause

`weakOnly` satisfies the weak single-crossing clause but loses a strict preference to a tie. Its separate theorem refutes strict-comparison single crossing, and its direct fixed-domain optimizer comparison fails by forced meet membership. Because its action space is a chain, section quasisupermodularity contributes no obstruction.

`strictOnly` satisfies the strict-comparison clause but sends a lower-parameter tie to a strict preference for the lower action. Its theorem refutes weak single crossing, and its direct fixed-domain comparison fails by forced join membership. Thus the two ordinary single-crossing clauses are separated in both directions.

The `diamond` payoff has values 0 at the bottom, 1 at the first atom, and 2 at both points whose second coordinate is true. It satisfies the weak quasisupermodularity clause and has parameter-independent single crossing, but the strict quasisupermodularity clause fails at the incomparable atoms. Its full-domain argmax is exactly the two-point upper chain and is strongly monotone. Nevertheless the two explicitly strongly ordered feasible pair sets yield a failing optimizer comparison. This directly verifies that fixed-domain stability does not establish the full characterization and that varying feasible sets reveal the omitted strict complementarity clause.

`strictOnlyComplementarity` assigns zero to the bottom and both atoms and minus one to the top. Its strict complementarity antecedent is never satisfied, so the strict clause holds; its weak clause fails at the incomparable atoms. Parameter independence supplies ordinary single crossing. This separates weak from strict complementarity in the other direction. The fact that its strict clause is vacuous is explicit in its documentation and does not affect the counterexample's logical validity.

### Infinite empty-argmax example

`identity_argmax_empty` proves that the identity objective on the full real line has no maximizer by comparing any proposed point with that point plus one. `identity_monotoneArgmax` independently proves the theorem's monotonicity conclusion for that same unbounded objective. Together these confirm that the contract genuinely includes infinite feasible sets and empty optimizer sets.

## Trust and verification boundary

Source inspection and a targeted textual scan found no authored `sorry`, `admit`, custom axiom or proof placeholder in the six reviewed Lean files. Earlier local build logs report successful full, Challenge and Solution builds; the parent reports a rebuild in progress for the explicit-universe refresh. This independent mathematical review did not rerun those builds and does not substitute for the final kernel checks, transitive-constant audit, Comparator, NanoDa/con-ron validation, sanitizer, pinned-toolchain/Verso checks or hosted workflow checks. No success of the still-pending refreshed operational gates is asserted here. Those gates belong to the separate validation evidence. There is no remaining mathematical blocker within this reviewed snapshot.
