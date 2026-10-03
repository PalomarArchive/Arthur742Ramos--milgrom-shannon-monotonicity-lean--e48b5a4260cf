module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Data.Set.Insert

/-! # Ordinal complementarity and constrained maximization

Definitions from Milgrom and Shannon (1994), pages 159–162. No existence
condition is included in the optimizer set or its monotonicity predicate.
-/

@[expose] public section
namespace MilgromShannon

universe u v
variable {X : Type u} {T : Type v} [Lattice X] [PartialOrder T]

/-- Veinott's strong set comparison, including its usual vacuous empty-set cases. -/
def StrongSetLE (A B : Set X) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ B → x ⊓ y ∈ A ∧ x ⊔ y ∈ B

/-- The maximizers of `f` at `t` over `S`; the feasible set is arbitrary. -/
def argmax (f : X → T → ℝ) (t : T) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ z ∈ S, f z t ≤ f x t}

/-- Both the weak and strict implications defining quasisupermodularity. -/
def Quasisupermodular (g : X → ℝ) : Prop :=
  (∀ x y, g (x ⊓ y) ≤ g x → g y ≤ g (x ⊔ y)) ∧
  (∀ x y, g (x ⊓ y) < g x → g y < g (x ⊔ y))

/-- The weak single-crossing implication for ordered actions and parameters. -/
def WeakSingleCrossing (f : X → T → ℝ) : Prop :=
  ∀ ⦃x y t t'⦄, x ≤ y → t ≤ t' → f x t ≤ f y t → f x t' ≤ f y t'

/-- The strict-comparison clause of single crossing (`<` implies `<`).
This is distinct from the paper's stronger, separately named strict single-crossing property. -/
def StrictComparisonSingleCrossing (f : X → T → ℝ) : Prop :=
  ∀ ⦃x y t t'⦄, x ≤ y → t ≤ t' → f x t < f y t → f x t' < f y t'

/-- The paper's single-crossing property comprises both implications. -/
def SingleCrossing (f : X → T → ℝ) : Prop :=
  WeakSingleCrossing f ∧ StrictComparisonSingleCrossing f

/-- Optimizer monotonicity when both parameter and arbitrary feasible set vary. -/
def MonotoneArgmax (f : X → T → ℝ) : Prop :=
  ∀ ⦃t t'⦄, t ≤ t' → ∀ S S' : Set X,
    StrongSetLE S S' → StrongSetLE (argmax f t S) (argmax f t' S')

end MilgromShannon
