module

public import DiskCovering.Geometry.Radial.RadialBoundaryCycle
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial

@[expose] public section

/-!
Resources of the actual boundary-owner cycle.  The arc assigned to a site is
the difference of its two original unwrapped boundary turns.  The inverse
owner map is proved against the same cycle, so choosing distinct supporting
sites cannot duplicate an arc.  The resource lower bound is the complement
of their actual finite subset in the full turn sum.
-/

namespace DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle (BoundaryCycle)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.Radial.RadialNormalization
open scoped BigOperators

noncomputable section

def BoundaryCycle.arcShare {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : ℝ :=
  C.turns i.succ-C.turns i.castSucc

theorem BoundaryCycle.arcShare_pos {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : Fin C.count) : 0 < (BoundaryCycle.arcShare C) i :=
  C.arc_span_pos i

theorem BoundaryCycle.arcShare_sum {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) : (∑ i, (BoundaryCycle.arcShare C) i)=1 := C.turn_gap_sum

/-- The target radius in this conclusion can exceed the radius used for
normalization.  Endpoint distances always come from the supplied real cover.
The square-root endpoint belongs to the closed physical domain. -/
theorem BoundaryCycle.arcShare_physical
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (i : Fin C.count) :
    (BoundaryCycle.arcShare C) i ∈ physicalDomain r := by
  have hs := C.halfArc_sine_le h hR hc i
  have ha := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin
    (by linarith [C.halfArc_pos i,Real.pi_pos])
    (by linarith [C.halfArc_lt_pi_div_six h hR i,Real.pi_pos])] at ha
  refine ⟨((BoundaryCycle.arcShare_pos C) i).le,?_⟩
  apply (le_div_iff₀ Real.pi_pos).2
  simpa only [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc,BoundaryCycle.arcShare,mul_comm] using ha

/-- Inverse of the actual injective owner enumeration. -/
def BoundaryCycle.ownerIndex {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : {j : Fin n // j∈unitBoundaryCells centers}) :
    Fin C.count := Classical.choose ((C.owner_range i.val).1 i.prop)

@[simp] theorem BoundaryCycle.owner_ownerIndex
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (i : {j : Fin n // j∈unitBoundaryCells centers}) :
    C.owner ((BoundaryCycle.ownerIndex C) i)=i.val :=
  Classical.choose_spec ((C.owner_range i.val).1 i.prop)

theorem BoundaryCycle.ownerIndex_injective
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers) :
    Function.Injective (BoundaryCycle.ownerIndex C) := by
  intro i j hij
  apply Subtype.ext
  have h := congrArg C.owner hij
  simpa only [(BoundaryCycle.owner_ownerIndex C)] using h

def BoundaryCycle.ownerArc {n : ℕ} {centers : Fin n → Point}
    (C : BoundaryCycle centers) (i : {j : Fin n // j∈unitBoundaryCells centers}) : ℝ :=
  (BoundaryCycle.arcShare C) ((BoundaryCycle.ownerIndex C) i)

theorem BoundaryCycle.ownerArc_physical
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (i : {j : Fin n // j∈unitBoundaryCells centers}) :
    (BoundaryCycle.ownerArc C) i ∈ physicalDomain r := (BoundaryCycle.arcShare_physical C) h hR hc _

/-- Every omitted boundary arc is charged once, at its stated cap. -/
theorem BoundaryCycle.subset_arc_lower
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (s : Finset (Fin C.count)) {A : ℝ}
    (hcap : ∀ i, i∉s → (BoundaryCycle.arcShare C) i≤A) :
    1-((C.count : ℝ)-(s.card : ℝ))*A ≤ ∑ i∈s, (BoundaryCycle.arcShare C) i := by
  classical
  let rest : Finset (Fin C.count) := Finset.univ\s
  have hdis : Disjoint s rest := by
    apply Finset.disjoint_left.mpr
    intro i hi hrest
    exact (Finset.mem_sdiff.mp hrest).2 hi
  have htotal : s∪rest=Finset.univ := by
    ext i
    simp only [rest,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    tauto
  have hsplit : 1=(∑ i∈s,(BoundaryCycle.arcShare C) i)+(∑ i∈rest,(BoundaryCycle.arcShare C) i) := by
    have hsum := Finset.sum_union hdis (f := (BoundaryCycle.arcShare C))
    rw [htotal,(BoundaryCycle.arcShare_sum C)] at hsum
    exact hsum
  have hcard : (C.count : ℝ)=(s.card : ℝ)+(rest.card : ℝ) := by
    have hh := Finset.card_union_of_disjoint hdis
    rw [htotal,Finset.card_univ,Fintype.card_fin] at hh
    exact_mod_cast hh
  have hrest : (∑ i∈rest,(BoundaryCycle.arcShare C) i)≤(rest.card : ℝ)*A := by
    calc
      _ ≤ ∑ _i∈rest,A := Finset.sum_le_sum (fun i hi =>
        hcap i (Finset.mem_sdiff.mp hi).2)
      _ = _ := by simp
  rw [hcard]
  nlinarith

theorem BoundaryCycle.selected_arc_lower
    {n k : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (pick : Fin k → Fin C.count) (hinj : Function.Injective pick)
    {A : ℝ} (hcap : ∀ i,(BoundaryCycle.arcShare C) i≤A) :
    1-((C.count : ℝ)-(k : ℝ))*A ≤ ∑ i,(BoundaryCycle.arcShare C) (pick i) := by
  classical
  let s : Finset (Fin C.count) := Finset.univ.image pick
  have hcard : s.card=k := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have hsum : (∑ j∈s,(BoundaryCycle.arcShare C) j)=∑ i,(BoundaryCycle.arcShare C) (pick i) := by
    dsimp only [s]
    rw [Finset.sum_image hinj.injOn]
  have h := (BoundaryCycle.subset_arc_lower C) s (fun i _ => hcap i)
  rwa [hcard,hsum] at h

/-- Distinct real boundary supporters supply distinct original arcs. -/
theorem BoundaryCycle.support_arc_lower
    {n k : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers)
    (support : Fin k → {j : Fin n // j∈unitBoundaryCells centers})
    (hinj : Function.Injective support) {A : ℝ}
    (hcap : ∀ i,(BoundaryCycle.arcShare C) i≤A) :
    1-((C.count : ℝ)-(k : ℝ))*A ≤ ∑ i,(BoundaryCycle.ownerArc C) (support i) :=
  (BoundaryCycle.selected_arc_lower C) (fun i => (BoundaryCycle.ownerIndex C) (support i))
    ((BoundaryCycle.ownerIndex_injective C).comp hinj) hcap


end
end DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
