module

public import MilgromShannon.Characterization
import Mathlib.Tactic

@[expose] public section
namespace MilgromShannon

variable {X T : Type*} [Lattice X] [PartialOrder T] {f : X → T → ℝ}

/-- The weak-order binders in our definition agree with the paper's strict-order
formulation; equality of actions or parameters contributes only tautological cases. -/
theorem singleCrossing_iff_strict_orders : SingleCrossing f ↔
    (∀ ⦃x y t t'⦄, x < y → t < t' → f x t ≤ f y t → f x t' ≤ f y t') ∧
    (∀ ⦃x y t t'⦄, x < y → t < t' → f x t < f y t → f x t' < f y t') := by
  constructor
  · intro h
    exact ⟨fun {_ _ _ _} hxy htt hh => h.1 hxy.le htt.le hh,
      fun {_ _ _ _} hxy htt hh => h.2 hxy.le htt.le hh⟩
  · rintro ⟨hw, hs⟩
    constructor
    · intro x y t t' hxy htt hh
      rcases lt_or_eq_of_le hxy with hxy | rfl
      · rcases lt_or_eq_of_le htt with htt | rfl
        · exact hw hxy htt hh
        · exact hh
      · exact le_rfl
    · intro x y t t' hxy htt hh
      rcases lt_or_eq_of_le hxy with hxy | rfl
      · rcases lt_or_eq_of_le htt with htt | rfl
        · exact hs hxy htt hh
        · exact hh
      · exact False.elim (lt_irrefl _ hh)

/-- On a fixed feasible sublattice, the ordinal hypotheses imply optimizer monotonicity. -/
theorem fixed_sublattice_monotonicity
    (hq : ∀ t, Quasisupermodular (fun x => f x t)) (hc : SingleCrossing f)
    (S : Set X) (hS : StrongSetLE S S) {t t' : T} (htt : t ≤ t') :
    StrongSetLE (argmax f t S) (argmax f t' S) :=
  monotoneArgmax_of_ordinal hq hc htt S S hS

omit [PartialOrder T] in
/-- A quasisupermodular objective has a sublattice of maximizers on a sublattice.
The optimizer set may be empty. -/
theorem argmax_sublattice (t : T)
    (hq : Quasisupermodular (fun x => f x t)) (S : Set X)
    (hS : StrongSetLE S S) : StrongSetLE (argmax f t S) (argmax f t S) := by
  intro x y hx hy
  obtain ⟨hm, hj⟩ := hS hx.1 hy.1
  have hm_le : f (x ⊓ y) t ≤ f x t := hx.2 _ hm
  have hj_ge : f y t ≤ f (x ⊔ y) t := hq.1 x y hm_le
  have hm_ge : f x t ≤ f (x ⊓ y) t := by
    by_contra hn
    exact (hq.2 x y (lt_of_not_ge hn)).not_ge (hy.2 _ hj)
  exact ⟨⟨hm, fun z hz => (hx.2 z hz).trans hm_ge⟩,
    ⟨hj, fun z hz => (hy.2 z hz).trans hj_ge⟩⟩

/-- Strong comparison of singleton sets is precisely comparison of their elements. -/
theorem strongSetLE_singleton_iff (x y : X) :
    StrongSetLE ({x} : Set X) {y} ↔ x ≤ y := by
  constructor
  · intro h
    have hm := (h (x := x) (y := y) (by simp) (by simp)).1
    have heq : x ⊓ y = x := by simpa using hm
    exact heq ▸ inf_le_right
  · intro h a b ha hb
    have ha' : a = x := by simpa using ha
    have hb' : b = y := by simpa using hb
    subst a b
    simp [inf_eq_left.mpr h, sup_eq_right.mpr h]

/-- Unique optimizers on a fixed sublattice form a monotone choice function. -/
theorem monotone_unique_optimizer (h : MonotoneArgmax f) (S : Set X)
    (hS : StrongSetLE S S) (choice : T → X)
    (hchoice : ∀ t, argmax f t S = {choice t}) : Monotone choice := by
  intro t t' htt
  apply (strongSetLE_singleton_iff _ _).mp
  simpa only [hchoice] using h htt S S hS

/-- Every real-valued function on a linearly ordered action space is quasisupermodular. -/
theorem quasisupermodular_of_linearOrder {Y : Type*} [LinearOrder Y] (g : Y → ℝ) :
    Quasisupermodular g := by
  constructor <;> intro x y h <;> rcases le_total x y with hxy | hyx
  · simp [sup_eq_right.mpr hxy]
  · simpa [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx] using h
  · simp [inf_eq_left.mpr hxy] at h
  · simpa [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx] using h

end MilgromShannon
