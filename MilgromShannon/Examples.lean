module

public import MilgromShannon.Corollaries
public import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

@[expose] public section
namespace MilgromShannon.Examples

/-- An unbounded objective on an infinite feasible set has no maximizer. -/
theorem identity_argmax_empty (t : Unit) :
    argmax (fun (x : ℝ) (_ : Unit) => x) t Set.univ = ∅ := by
  ext x
  constructor
  · intro hx
    have hh := hx.2 (x + 1) (Set.mem_univ _)
    dsimp at hh
    simp only [Set.mem_empty_iff_false]
    linarith
  · simp

/-- The main theorem applies to the same unbounded objective, despite empty argmax. -/
theorem identity_monotoneArgmax :
    MonotoneArgmax (fun (x : ℝ) (_ : Unit) => x) := by
  apply monotoneArgmax_of_ordinal
  · intro t
    exact quasisupermodular_of_linearOrder _
  · constructor <;> intro x y t t' hxy htt h <;> exact h

/-- A strict preference at the low parameter becomes a tie at the high parameter. -/
def weakOnly (x t : Bool) : ℝ := if t then 0 else if x then 1 else 0

theorem weakOnly_weak : WeakSingleCrossing weakOnly := by
  intro x y t t' hxy htt h
  cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [weakOnly, Bool.le_iff_imp]

theorem weakOnly_not_strict : ¬ StrictComparisonSingleCrossing weakOnly := by
  intro h
  have hh := h (x := false) (y := true) (t := false) (t' := true)
    (by decide) (by decide) (by norm_num [weakOnly])
  norm_num [weakOnly] at hh

/-- Weak single crossing alone cannot guarantee the characterization's conclusion. -/
theorem weakOnly_not_monotoneArgmax : ¬ MonotoneArgmax weakOnly := by
  intro h
  exact weakOnly_not_strict (singleCrossing_of_monotoneArgmax h).2

/-- Its fixed-domain failure: the lower action enters the optimizer set at the higher parameter. -/
theorem weakOnly_fixed_domain_failure :
    ¬ StrongSetLE (argmax weakOnly false Set.univ) (argmax weakOnly true Set.univ) := by
  intro h
  have hx : true ∈ argmax weakOnly false Set.univ := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro z _
    cases z <;> norm_num [weakOnly]
  have hy : false ∈ argmax weakOnly true Set.univ := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro z _
    cases z <;> norm_num [weakOnly]
  have hh := (h hx hy).1.2 true (Set.mem_univ _)
  norm_num [weakOnly] at hh

/-- A low-parameter tie turns into a strict preference for the lower action. -/
def strictOnly (x t : Bool) : ℝ := if t then if x then 0 else 1 else 0

theorem strictOnly_strict : StrictComparisonSingleCrossing strictOnly := by
  intro x y t t' hxy htt h
  cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [strictOnly, Bool.le_iff_imp]

theorem strictOnly_not_weak : ¬ WeakSingleCrossing strictOnly := by
  intro h
  have hh := h (x := false) (y := true) (t := false) (t' := true)
    (by decide) (by decide) (by norm_num [strictOnly])
  norm_num [strictOnly] at hh

theorem strictOnly_not_monotoneArgmax : ¬ MonotoneArgmax strictOnly := by
  intro h
  exact strictOnly_not_weak (singleCrossing_of_monotoneArgmax h).1

/-- Its fixed-domain failure: the higher action leaves the optimizer set as the parameter rises. -/
theorem strictOnly_fixed_domain_failure :
    ¬ StrongSetLE (argmax strictOnly false Set.univ) (argmax strictOnly true Set.univ) := by
  intro h
  have hx : true ∈ argmax strictOnly false Set.univ := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro z _
    cases z <;> norm_num [strictOnly]
  have hy : false ∈ argmax strictOnly true Set.univ := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro z _
    cases z <;> norm_num [strictOnly]
  have hh := (h hx hy).2.2 false (Set.mem_univ _)
  norm_num [strictOnly] at hh

/-- A constant-parameter diamond payoff with a stable two-point global argmax. -/
def diamond (p : Bool × Bool) (_ : Bool) : ℝ :=
  if p.2 then 2 else if p.1 then 1 else 0

theorem diamond_singleCrossing : SingleCrossing diamond := by
  constructor <;> intro x y t t' hxy htt h <;> exact h

/-- This payoff satisfies the weak complementarity clause, isolating its strict-clause failure. -/
theorem diamond_weak_quasisupermodular (t : Bool) :
    ∀ x y, diamond (x ⊓ y) t ≤ diamond x t → diamond y t ≤ diamond (x ⊔ y) t := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diamond] at *

theorem diamond_global_argmax (t : Bool) :
    argmax diamond t Set.univ = {p | p.2 = true} := by
  ext ⟨a, b⟩
  cases a <;> cases b
  all_goals simp only [argmax, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  · constructor
    · intro h
      have hh := h (false, true) True.intro
      norm_num [diamond] at hh
    · simp
  · constructor
    · intro _
      exact True.intro
    · intro _ ⟨c, d⟩ _
      cases c <;> cases d <;> norm_num [diamond]
  · constructor
    · intro h
      have hh := h (false, true) True.intro
      norm_num [diamond] at hh
    · simp
  · constructor
    · intro _
      exact True.intro
    · intro _ ⟨c, d⟩ _
      cases c <;> cases d <;> norm_num [diamond]

/-- Fixed-domain optimizer monotonicity does not characterize quasisupermodularity. -/
theorem diamond_fixed_domain_monotone {t t' : Bool} (_htt : t ≤ t') :
    StrongSetLE (argmax diamond t Set.univ) (argmax diamond t' Set.univ) := by
  rw [diamond_global_argmax, diamond_global_argmax]
  intro ⟨a, b⟩ ⟨c, d⟩ hb hd
  simp only [Set.mem_ofPred_eq] at hb hd ⊢
  subst b d
  simp

/-- The strict complementarity implication fails on the incomparable diamond elements. -/
theorem diamond_not_quasisupermodular (t : Bool) :
    ¬ Quasisupermodular (fun p => diamond p t) := by
  intro h
  have hh := h.2 (true, false) (false, true) (by norm_num [diamond])
  norm_num [diamond] at hh

/-- Feasible-set variation exposes the failure hidden by the fixed full domain. -/
theorem diamond_not_monotoneArgmax : ¬ MonotoneArgmax diamond := by
  intro h
  exact diamond_not_quasisupermodular false (quasisupermodular_of_monotoneArgmax h false)

/-- These two feasible two-point sets directly witness the hidden complementarity failure. -/
theorem diamond_feasible_set_failure (t : Bool) :
    StrongSetLE ({(false, false), (true, false)} : Set (Bool × Bool))
      {(false, true), (true, true)} ∧
    ¬ StrongSetLE
      (argmax diamond t {(false, false), (true, false)})
      (argmax diamond t {(false, true), (true, true)}) := by
  constructor
  · simpa using strongSetLE_complementarity (true, false) (false, true)
  · intro h
    have hx : (true, false) ∈ argmax diamond t {(false, false), (true, false)} := by
      refine ⟨by simp, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> norm_num [diamond]
    have hy : (false, true) ∈ argmax diamond t {(false, true), (true, true)} := by
      refine ⟨by simp, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> norm_num [diamond]
    have hh := (h hx hy).1.2 (true, false) (by simp)
    norm_num [diamond] at hh

/-- Here the bottom and both atoms tie at zero, while the top receives minus one. -/
def strictOnlyComplementarity (p : Bool × Bool) (_ : Bool) : ℝ :=
  if p.1 then if p.2 then -1 else 0 else 0

theorem strictOnlyComplementarity_singleCrossing :
    SingleCrossing strictOnlyComplementarity := by
  constructor <;> intro x y t t' hxy htt h <;> exact h

/-- The strict complementarity antecedent is never satisfied in this table. -/
theorem strictOnlyComplementarity_strict (t : Bool) :
    ∀ x y, strictOnlyComplementarity (x ⊓ y) t < strictOnlyComplementarity x t →
      strictOnlyComplementarity y t < strictOnlyComplementarity (x ⊔ y) t := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [strictOnlyComplementarity] at *

/-- Its weak complementarity clause fails on the incomparable atoms. -/
theorem strictOnlyComplementarity_not_weak (t : Bool) :
    ¬ (∀ x y, strictOnlyComplementarity (x ⊓ y) t ≤ strictOnlyComplementarity x t →
      strictOnlyComplementarity y t ≤ strictOnlyComplementarity (x ⊔ y) t) := by
  intro h
  have hh := h (true, false) (false, true) (by norm_num [strictOnlyComplementarity])
  norm_num [strictOnlyComplementarity] at hh

theorem strictOnlyComplementarity_not_quasisupermodular (t : Bool) :
    ¬ Quasisupermodular (fun p => strictOnlyComplementarity p t) := by
  intro h
  exact strictOnlyComplementarity_not_weak t h.1

theorem strictOnlyComplementarity_not_monotoneArgmax :
    ¬ MonotoneArgmax strictOnlyComplementarity := by
  intro h
  exact strictOnlyComplementarity_not_quasisupermodular false
    (quasisupermodular_of_monotoneArgmax h false)

end MilgromShannon.Examples
