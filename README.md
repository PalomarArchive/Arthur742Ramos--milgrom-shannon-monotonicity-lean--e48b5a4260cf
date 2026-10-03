# Milgrom–Shannon's Monotonicity Theorem: the Full Characterization

A Lean formalization of Milgrom and Shannon (1994), Theorem 4, including **both directions** on an arbitrary lattice of actions and a partially ordered parameter space. The result characterizes strong-set monotonicity of maximizers when **both the parameter and an arbitrary feasible subset vary**.

Authors and responsible maintainers: Arthur Freitas Ramos, David Barros Hulak, and Ruy Jose Guerra Barretto de Queiroz.

## Exact statement

For `X`, `T`, `[Lattice X]`, `[PartialOrder T]`, and `f : X → T → ℝ`, define

```text
StrongSetLE A B  := ∀ x∈A, y∈B, x⊓y∈A and x⊔y∈B
argmax f t S    := {x∈S | ∀ z∈S, f z t ≤ f x t}
```

Then `MilgromShannon.monotonicity_iff` proves

```text
(∀ t≤t', ∀ S S', StrongSetLE S S' →
    StrongSetLE (argmax f t S) (argmax f t' S'))
  ↔
(∀ t, Quasisupermodular (fun x => f x t)) ∧ SingleCrossing f.
```

Quasisupermodularity includes both implications

```text
g (x⊓y) ≤ g x → g y ≤ g (x⊔y)
g (x⊓y) < g x → g y < g (x⊔y).
```

Single crossing includes both implications, for `x ≤ y` and `t ≤ t'`:

```text
f x t ≤ f y t → f x t' ≤ f y t'
f x t < f y t → f x t' < f y t'.
```

No finiteness, lattice completeness, topology, continuity, compactness, nonemptiness, existence, or uniqueness hypothesis is imposed. Empty feasible sets and nonempty sets without maximizers are included. `StrongSetLE` is a relation on arbitrary subsets; it is reflexive precisely on sublattices and compares the empty set both ways with every subset. It is not installed as a partial order on the full powerset.

## Source-to-binders map

The primary source is Paul Milgrom and Chris Shannon, “Monotone Comparative Statics,” *Econometrica* 62(1), 157–180 (1994), [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479), [author-hosted PDF](https://web.stanford.edu/~milgrom/publishedarticles/Monotone%20Comparative%20Statics.pdf).

| Published expression | Lean expression | Scope |
|---|---|---|
| Lattice `X` | `[Lattice X]` | Arbitrary type; no completeness |
| Partially ordered `T` | `[PartialOrder T]` | Arbitrary type |
| `f : X × T → R` | `f : X → T → ℝ` | Equivalent curried function |
| Strong set order, p.159 | `StrongSetLE` | Meet in lower set, join in upper set |
| Quasisupermodularity, p.162 | `Quasisupermodular` | Weak and strict clauses |
| Single crossing, p.160 | `SingleCrossing` | Weak and strict preference preservation |
| `arg max` over `S` | `argmax f t S` | Membership and all feasible comparisons |
| Increasing in `(t,S)`, Theorem 4 p.162 | `MonotoneArgmax` | All `t ≤ t'`, all `S S' : Set X`, strong-set premise |
| “if and only if” | `monotonicity_iff` | Necessity and sufficiency |

The source defines single crossing using strict action and parameter order. Our nonstrict order binders give the same property: equality cases are immediate, and comparable unequal pairs in a partial order are strictly ordered. The library proves this bridge. The name `StrictComparisonSingleCrossing` means preservation of an initial **strict preference** (`<` implies `<`). The paper separately names a stronger *strict single crossing property*, where an initial weak preference becomes strict; that stronger property is not assumed here.

The sufficiency proof first transfers the meet-versus-action comparison to the higher parameter, then uses quasisupermodularity there. The weak clauses give join optimality; the strict clauses rule out a strict loss at the meet. Necessity uses `{x⊓y,x}` and `{y,x⊔y}` at fixed `t` for quasisupermodularity, and the chain `{x,y}` across parameters for single crossing. Finite sets are witnesses in the converse, without restricting the theorem's types or feasible sets.

## Earlier Lean work

This project does not claim the first formalization of monotone comparative statics, or prove absence of every earlier formalization of the full characterization.

* **Econlib:** [actual source at `003655ccf010cdf44c4f67d6675167b54ce0e9df`](https://github.com/danlyng/Econlib/blob/003655ccf010cdf44c4f67d6675167b54ce0e9df/Econlib/Optimization/ComparativeStatics/MonotoneSelection.lean#L191), theorem `Econlib.Optimization.argmax_strongSetOrder_of_weakSingleCrossing`. It proves sufficiency for actions `ℝ`, linearly ordered parameters, and one fixed arbitrary feasible set. Its [WeakCardinalSingleCrossing](https://github.com/danlyng/Econlib/blob/003655ccf010cdf44c4f67d6675167b54ce0e9df/Econlib/Preferences/Geometry/SingleCrossing.lean#L126) already has both weak and strict preference preservation. The set-valued theorem itself needs no continuity or compactness; those enter later selection corollaries. Relation-level results there allow general linearly ordered actions under a stronger crossing condition.
* **nonmathlib4:** [`TopkisOrdinalMonotoneComparativeStatics.lean` at `6eeea82bf78e630e0b442ece29963a17904ee011`](https://github.com/sparckix/nonmathlib4/blob/6eeea82bf78e630e0b442ece29963a17904ee011/Nonmathlib/Strategy/TopkisOrdinalMonotoneComparativeStatics.lean), theorem `ordinalTopkis_compact_existence_and_strongSetMonotone_explicit`. It proves existence and ordinal strong-set monotonicity over the fixed whole domain, with a complete lattice, compact space, continuous sections, and both crossing clauses. It supplies earlier multidimensional lattice-based sufficiency in Lean.

Our selected result is the full necessity-and-sufficiency characterization on arbitrary lattices, including simultaneous feasible-set variation. The proof code was developed independently; these projects are cited for prior art and are not dependencies. A Palomar search for “Milgrom” on 2026-10-03 UTC was recorded as having no matching entries. That dated search is not a novelty proof.

## Examples and sharpness

The examples are proved declarations, including direct optimizer-set failures:

| Objective | Payoffs or domain | Verified distinction |
|---|---|---|
| `weakOnly` | Bool actions: `(0,1)` at the low parameter, `(0,0)` at the high | Weak crossing holds; strict preservation and optimizer monotonicity fail |
| `strictOnly` | Bool actions: `(0,0)` at the low parameter, `(1,0)` at the high | Strict preservation holds; weak crossing and optimizer monotonicity fail |
| `diamond` | Bool²: bottom `0`, `(true,false)` `1`, `(false,true)` and top `2` | Weak QSM and single crossing hold; strict QSM fails. Global argmax is a stable two-point sublattice, yet varying feasible sets exposes the failure |
| `strictOnlyComplementarity` | Bool²: bottom and atoms `0`, top `−1` | Strict QSM clause and single crossing hold; weak QSM and full optimizer monotonicity fail |
| Identity objective | Real actions, objective `x`, full feasible domain | Full theorem applies, while the global argmax is empty |

`diamond_feasible_set_failure` explicitly gives the strongly ordered sets `{(false,false),(true,false)}` and `{(false,true),(true,true)}` whose optimizer sets fail the strong comparison at the same parameter. Thus fixed-domain sufficiency cannot replace the advertised all-feasible-sets characterization.

## Files and trust boundary

* `MilgromShannon/Definitions.lean`: ordinary definitions.
* `MilgromShannon/Characterization.lean`: full two-direction proof.
* `MilgromShannon/Corollaries.lean`: sublattice and selection consequences, and the strict-order source bridge.
* `MilgromShannon/Examples.lean`: examples and counterexamples separating conditions and feasible-set scope.
* `Challenge.lean`: compact, standalone Mathlib-only reference with seven genuine definitions and a complete proof; no deliberate holes.
* `Solution.lean`: exact public `MS1994` contract, proved using the distinct `MilgromShannon` library.
* `comparator.json`: selects `MS1994.monotonicity_iff` and its seven genuine definitions.

Every authored mathematical declaration, including generated helper constants, is audited. Only `propext`, `Quot.sound`, and `Classical.choice` are allowed. No authored `sorry`, custom axiom, `native_decide`, or `Lean.ofReduceBool` is used. Challenge and Solution are audited in separate environments so their identically named contracts do not conflict.

## Reproduce validation

Toolchain: `leanprover/lean4:v4.35.0-rc2`; Mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`, with committed dependency manifest.

```sh
lake update
lake exe cache get Mathlib.Tactic Mathlib.Basic.Real.Basic Mathlib.Order.Lattice Mathlib.Data.Set.Insert
lake build
export PALOMAR_SUBMISSION_DIR=/absolute/path/to/pinned/PalomarSubmission
# The official checkout must be at 65f0154ed776cd26c224254aa57b379137f28b0d.
./scripts/verify.sh
python3 scripts/render_local.py
```

`verify.sh` runs the official configuration/metadata validators, full build, all authored constant audits, exact source-dependency closure, Comparator, and replay by Lean's default kernel, NanoDa, and con-ron. On macOS the Comparator sandbox is explicitly disabled; this is recorded as local evidence. The local rendering script uses exact pinned Verso, the official trusted core audit, and official sanitizer with an 8 MiB per-HTML margin. Hosted Linux checks and the official full reusable preflight are separate gates.

The reusable preflight driver pins both workflow and `pipeline_commit` to the same full official SHA, requests `mode: full` and `execution_profile: palomar-standard-v1`, and validates a twelve-character lowercase alphanumeric request ID. It is prepared for the exact source commit through `scripts/prepare_preflight.py`. Its mechanical report does not include rendering, editorial review, intake, or registration.

Actual completed checks, source hashes, independent AI reviews, and any limitations are recorded in `evidence/`. Human peer review and source-author endorsement are not claimed. Public publication and hosted verification are authorized for this repository; Palomar intake and registration are outside this task.
