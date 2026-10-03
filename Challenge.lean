module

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

@[expose] public section
namespace MS1994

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

variable {X : Type u} {T : Type v} [Lattice X] [PartialOrder T] {f : X → T → ℝ}

/-- The sufficiency direction, without existence or topological hypotheses. -/
theorem monotoneArgmax_of_ordinal
    (hq : ∀ t, Quasisupermodular (fun x => f x t))
    (hc : SingleCrossing f) : MonotoneArgmax f := by
  intro t t' htt S S' hS x y hx hy
  obtain ⟨hm, hj⟩ := hS hx.1 hy.1
  have hm_le : f (x ⊓ y) t ≤ f x t := hx.2 _ hm
  have hj_ge : f y t' ≤ f (x ⊔ y) t' :=
    (hq t').1 x y (hc.1 inf_le_left htt hm_le)
  have hm_ge : f x t ≤ f (x ⊓ y) t := by
    by_contra hn
    have hs := (hq t').2 x y (hc.2 inf_le_left htt (lt_of_not_ge hn))
    exact hs.not_ge (hy.2 _ hj)
  exact ⟨⟨hm, fun z hz => (hx.2 z hz).trans hm_ge⟩,
    ⟨hj, fun z hz => (hy.2 z hz).trans hj_ge⟩⟩

/-- The two sets that detect ordinal complementarity are strongly ordered. -/
theorem strongSetLE_complementarity (x y : X) :
    StrongSetLE ({x ⊓ y, x} : Set X) ({y, x ⊔ y} : Set X) := by
  intro a b ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [inf_le_right, le_sup_left]

/-- Necessity of both complementarity implications using two-point feasible sets. -/
theorem quasisupermodular_of_monotoneArgmax (h : MonotoneArgmax f) (t : T) :
    Quasisupermodular (fun x => f x t) := by
  have witness (x y : X) (hx : f (x ⊓ y) t ≤ f x t)
      (hy : f (x ⊔ y) t ≤ f y t) :
      (x ⊓ y ∈ argmax f t {x ⊓ y, x}) ∧
      (x ⊔ y ∈ argmax f t {y, x ⊔ y}) := by
    apply h le_rfl _ _ (strongSetLE_complementarity x y)
    · refine ⟨by simp, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact le_rfl
    · refine ⟨by simp, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact hy
  constructor
  · intro x y hx
    by_contra hn
    have w := witness x y hx (le_of_lt (lt_of_not_ge hn))
    exact hn (w.2.2 y (by simp))
  · intro x y hx
    by_contra hn
    have w := witness x y (le_of_lt hx) (le_of_not_gt hn)
    exact hx.not_ge (w.1.2 x (by simp))

/-- A two-point chain is a sublattice, hence strongly ordered with itself. -/
theorem strongSetLE_pair {x y : X} (hxy : x ≤ y) :
    StrongSetLE ({x, y} : Set X) {x, y} := by
  intro a b ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [inf_eq_left.mpr hxy, inf_eq_right.mpr hxy, sup_eq_left.mpr hxy,
      sup_eq_right.mpr hxy]

/-- Necessity of weak and strict single crossing using a two-point chain. -/
theorem singleCrossing_of_monotoneArgmax (h : MonotoneArgmax f) :
    SingleCrossing f := by
  have witness {x y : X} {t t' : T} (hxy : x ≤ y) (htt : t ≤ t')
      (hy : f x t ≤ f y t) (hx : f y t' ≤ f x t') :
      x ∈ argmax f t {x, y} ∧ y ∈ argmax f t' {x, y} := by
    have w := h htt _ _ (strongSetLE_pair hxy)
      (show y ∈ argmax f t {x, y} from ⟨by simp, by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hy
        · exact le_rfl⟩)
      (show x ∈ argmax f t' {x, y} from ⟨by simp, by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact le_rfl
        · exact hx⟩)
    simpa [inf_eq_right.mpr hxy, sup_eq_left.mpr hxy] using w
  constructor
  · intro x y t t' hxy htt hy
    by_contra hn
    have w := witness hxy htt hy (le_of_lt (lt_of_not_ge hn))
    exact hn (w.2.2 x (by simp))
  · intro x y t t' hxy htt hy
    by_contra hn
    have w := witness hxy htt (le_of_lt hy) (le_of_not_gt hn)
    exact hy.not_ge (w.1.2 y (by simp))

/-- Milgrom–Shannon (1994), Theorem 4: the full characterization. -/
theorem monotonicity_iff : MonotoneArgmax f ↔
    (∀ t, Quasisupermodular (fun x => f x t)) ∧ SingleCrossing f := by
  exact ⟨fun h => ⟨quasisupermodular_of_monotoneArgmax h,
    singleCrossing_of_monotoneArgmax h⟩, fun h => monotoneArgmax_of_ordinal h.1 h.2⟩

end MS1994
