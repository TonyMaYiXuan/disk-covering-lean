module

public import DiskCovering.N16.Lower.Classification.TwoCoreCoreSupport
public import DiskCovering.N16.Lower.Classification.TwoCorePrices
public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapBudget
public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapArc
public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryWeight
public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryBinding

@[expose] public section

/-! The budget uses the supported core's original owner, face and witness
indices. Casting the boundary size changes no actual owner index. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

def TwoCoreSupportedCycle.guardIndex {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) : Fin n → Fin s.B :=
  fun i => Fin.cast c.boundary_eq (c.cycle.support i)

theorem TwoCoreSupportedCycle.guardIndex_injective {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) :
    Function.Injective c.guardIndex := by
  intro i j h
  apply c.support_injective
  apply Fin.ext
  have hval : (c.guardIndex i).val = (c.guardIndex j).val := congrArg Fin.val h
  simpa [TwoCoreSupportedCycle.guardIndex] using hval

theorem TwoCoreSupportedCycle.four_winding_lower {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn) :
    2*Real.pi ≤ |∑ i : Fin 4,
      signedIncrement (c.cycle.point i) (c.cycle.point (next i))| := by
  by_contra h
  apply c.winding_ne
  exact angle_zero_of_abs_lt_two_pi (fourCycle_coe_sum_zero c.cycle) (lt_of_not_ge h)

theorem TwoCoreSupportedCycle.five_winding_lower {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) :
    2*Real.pi ≤ |∑ i : Fin 5,
      signedIncrement (c.cycle.point i) (c.cycle.point (next i))| := by
  by_contra h
  apply c.winding_ne
  exact angle_zero_of_abs_lt_two_pi (fiveCycle_coe_sum_zero c.cycle) (lt_of_not_ge h)

/-- A guard really is adjacent to the original inner endpoint of its
supporting face, so short-side topology can exclude it without a new
abstract graph or a replacement witness. -/
theorem TwoCoreSupportedCycle.guard_adjacent_inner {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) (i : Fin n) :
    (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s (c.guardIndex i))
      (twoCoreInnerSite ρ s n hn i) := by
  let v := twoCoreInnerSite ρ s n hn i
  let owner := twoCoreBoundaryOwner ρ s (c.guardIndex i)
  have hv : s.B ≤ v.val := (s.inner_order (Fin.cast hn i)).property
  have howner : owner.val < s.B := (c.guardIndex i).isLt
  have hne : owner ≠ v := by
    intro he
    have he' := congrArg Fin.val he
    omega
  have hg : owner.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [owner,twoCoreBoundaryOwner,TwoCoreSupportedCycle.guardIndex]
  have hvface : v.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [v]
  exact twoCore_face_pair_actual_adj ρ s (c.face i) owner v hne hg hvface

/-- Any face price is taken from the actual row `c.face i`; the endpoints
remain the actual two-core centers selected by `c.point_eq`. -/
theorem TwoCoreSupportedCycle.actual_face_price {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (bound : Fin s.B → ℝ)
    (hbound : ∀ (j : Fin s.B) (u v : Fin 16) (h : Fin s.faces.length),
      j.val ∈ faceVertices (s.faces.get h) → u.val ∈ faceVertices (s.faces.get h) →
      v.val ∈ faceVertices (s.faces.get h) →
      |signedIncrement (s.centers u) (s.centers v)| < 2*Real.pi*bound j)
    (i : Fin n) :
    |signedIncrement (c.cycle.point i) (c.cycle.point (next i))| <
      2*Real.pi*bound (c.guardIndex i) := by
  let u := twoCoreInnerSite ρ s n hn i
  let v := twoCoreInnerSite ρ s n hn (next i)
  let j := c.guardIndex i
  have hj : j.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [j,TwoCoreSupportedCycle.guardIndex]
  have hu : u.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [u]
  have hv : v.val ∈ faceVertices (s.faces.get (c.face i)) := by
    rw [c.face_eq i]
    simp [v]
  have hp := hbound j u v (c.face i) hj hu hv
  change |signedIncrement (s.centers u) (s.centers v)| <
    2*Real.pi*bound j at hp
  simpa only [c.point_eq,u,v,j] using hp

theorem TwoCoreSupportedCycle.actual_F_price {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) (i : Fin n) :
    |signedIncrement (c.cycle.point i) (c.cycle.point (next i))| <
      2*Real.pi*(19/40-3*twoCoreArc ρ s (c.guardIndex i)) :=
  c.actual_face_price (fun j => 19/40-3*twoCoreArc ρ s j) (twoCore_price_three ρ s) i

theorem TwoCoreSupportedCycle.actual_F_six_fifths {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) (i : Fin n) :
    |signedIncrement (c.cycle.point i) (c.cycle.point (next i))| <
      2*Real.pi*(41/125-(6/5)*twoCoreArc ρ s (c.guardIndex i)) :=
  c.actual_face_price (fun j => 41/125-(6/5)*twoCoreArc ρ s j)
    (twoCore_price_six_fifths ρ s) i

theorem TwoCoreSupportedCycle.actual_F_twelve_sevenths {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn) (i : Fin n) :
    |signedIncrement (c.cycle.point i) (c.cycle.point (next i))| <
      2*Real.pi*(361/1000-(12/7)*twoCoreArc ρ s (c.guardIndex i)) :=
  c.actual_face_price (fun j => 361/1000-(12/7)*twoCoreArc ρ s j)
    (twoCore_price_twelve_sevenths ρ s) i

end
end DiskCovering.N16.Lower.Classification
