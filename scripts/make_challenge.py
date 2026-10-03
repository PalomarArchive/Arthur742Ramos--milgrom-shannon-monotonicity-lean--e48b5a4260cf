"""Produce a compact, fully proved, Mathlib-only reference and proof-library export.

Every compared definition has its genuine body in both modules. The reference
proof is complete, so even Challenge introduces no deliberate proof holes.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
definitions = (ROOT / 'MilgromShannon/Definitions.lean').read_text()
proofs = (ROOT / 'MilgromShannon/Characterization.lean').read_text()
defs = definitions[definitions.index('@[expose] public section'):]
body = proofs[proofs.index('variable {X : Type u}'):proofs.rindex('end MilgromShannon')]
intro = '''module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Data.Set.Insert
import Mathlib.Tactic

/-! # Milgrom–Shannon's Monotonicity Theorem: the full characterization

Milgrom and Shannon (1994), Theorem 4, printed page 162. For an arbitrary
lattice `X`, partially ordered `T`, and real-valued `f`, strong-set monotonicity
of constrained maximizers over every pair of strongly ordered feasible subsets
is equivalent to quasisupermodularity of every section and both clauses of
single crossing. No finiteness, completeness, topology, continuity, compactness,
nonemptiness, or existence of maximizers is assumed. The empty-set comparisons
have their usual vacuous meaning. Single crossing uses nonstrict order binders;
the source's strict-order formulation is equivalent by the equality cases.

All seven definitions below have their genuine mathematical bodies. The compact
reference proof is also complete; this module has no deliberate proof holes.
The Solution uses the substantive MilgromShannon proof library in a distinct namespace.
The selected claim is `MS1994.monotonicity_iff`; other theorems here explain its
two directions. See README for the source-to-binders map and earlier Lean work.
-/

'''
reference = defs.replace('MilgromShannon', 'MS1994')
reference = reference[:reference.rindex('end MS1994')] + body + 'end MS1994\n'
(ROOT / 'Challenge.lean').write_text(intro + reference)
solution_intro = '''module

public import MilgromShannon

/-! Exact public contract, proved by the distinct substantive proof library. -/

'''
solution_defs = defs.replace('MilgromShannon', 'MS1994')
solution_defs = solution_defs[:solution_defs.rindex('end MS1994')]
solution_theorem = '''
/-- Milgrom–Shannon (1994), Theorem 4, with arbitrary feasible subsets. -/
theorem monotonicity_iff {f : X → T → ℝ} : MonotoneArgmax f ↔
    (∀ t, Quasisupermodular (fun x => f x t)) ∧ SingleCrossing f := by
  exact MilgromShannon.monotonicity_iff

end MS1994
'''
(ROOT / 'Solution.lean').write_text(solution_intro + solution_defs + solution_theorem)
config = {
    'challenge_module': 'Challenge', 'solution_module': 'Solution',
    'theorem_names': ['MS1994.monotonicity_iff'],
    'definition_names': ['MS1994.' + name for name in
        ['StrongSetLE', 'argmax', 'Quasisupermodular', 'WeakSingleCrossing',
         'StrictComparisonSingleCrossing', 'SingleCrossing', 'MonotoneArgmax']],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
}
(ROOT / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
print('Generated complete compact reference, genuine definitions, and Solution export')
