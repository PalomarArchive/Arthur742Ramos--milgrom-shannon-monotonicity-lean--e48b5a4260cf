module

public import MilgromShannon.Definitions
import Mathlib.Tactic

@[expose] public section
namespace MilgromShannon
universe u v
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

end MilgromShannon
