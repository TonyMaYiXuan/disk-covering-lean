module

public import DiskCovering.N16.Lower.Classification.TwoCoreGuardEar
public import DiskCovering.N16.Lower.Classification.TwoCoreFanReverse
public import DiskCovering.N16.Lower.Classification.TwoCoreEarSupport

@[expose] public section

/-! The two supported edges at a real two-guard ear form one net-angle
block.  Both prices use the input's original faces, centers and anchors. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem TwoCoreSupportedCycle.two_ear_guards {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2))
    (hcard : ((Finset.univ : Finset (Fin n)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card = 2) :
    ∃ i j : Fin n, i ≠ j ∧ c.guardIndex i = start ∧
      c.guardIndex j = (finRotate s.B)^[2] start ∧
      ((Finset.univ : Finset (Fin n)).filter
        (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)) = {i,j} := by
  classical
  let inside := (Finset.univ : Finset (Fin n)).filter
    (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)
  let right := (finRotate s.B)^[2] start
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hne : start ≠ right := by
    intro h
    have hne := twoCoreOwnerAfter_ne ρ s start (a := 0) (b := 2)
      (by omega) (by omega) (by decide)
    apply hne
    simpa [twoCoreOwnerAfter,right] using congrArg (twoCoreBoundaryOwner ρ s) h
  have hsub : inside.image c.guardIndex ⊆ ({start,right} : Finset (Fin s.B)) := by
    intro k hk
    obtain ⟨edge,he,rfl⟩ := Finset.mem_image.mp hk
    rcases c.guard_in_ear_endpoint start chord edge (Finset.mem_filter.mp he).2 with h | h
    · simp [h]
    · simp [right,h]
  have heq : inside.image c.guardIndex = ({start,right} : Finset (Fin s.B)) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ c.guardIndex_injective]
    simpa [hne] using (le_of_eq hcard.symm)
  obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp (show start ∈ inside.image c.guardIndex by rw [heq]; simp)
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp (show right ∈ inside.image c.guardIndex by rw [heq]; simp)
  have hij : i ≠ j := by
    intro h
    apply hne
    exact hi'.symm.trans ((congrArg c.guardIndex h).trans hj')
  refine ⟨i,j,hij,hi',hj',?_⟩
  change inside = {i,j}
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    have h := c.guard_in_ear_endpoint start chord k (Finset.mem_filter.mp hk).2
    rcases h with h | h
    · have hk' : k = i := c.guardIndex_injective (h.trans hi'.symm)
      simp [hk']
    · have hk' : k = j := c.guardIndex_injective (h.trans hj'.symm)
      simp [hk']
  · simpa [hij] using (le_of_eq hcard.symm)

/-- The two net-turn bounds hold for the same actual two-edge block. -/
theorem TwoCoreSupportedCycle.two_ear_guards_prices {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2))
    (hcard : ((Finset.univ : Finset (Fin n)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card = 2) :
    let inside := (Finset.univ : Finset (Fin n)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)
    let width := ∑ j ∈ twoCoreEarCap ρ s start, twoCoreArc ρ s j
    let turn := ∑ i ∈ inside, signedIncrement (c.cycle.point i) (c.cycle.point (next i))
    |turn| < 2*Real.pi*(10628/10000-3*width) ∧
    |turn| < 2*Real.pi*(5266/10000-(3/5)*
      (twoCoreArc ρ s start + twoCoreArc ρ s ((finRotate s.B)^[2] start))) := by
  classical
  let inside := (Finset.univ : Finset (Fin n)).filter
    (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)
  let width := ∑ j ∈ twoCoreEarCap ρ s start, twoCoreArc ρ s j
  let inc := fun i : Fin n => signedIncrement (c.cycle.point i) (c.cycle.point (next i))
  let right := (finRotate s.B)^[2] start
  change |∑ k ∈ inside, inc k| < 2*Real.pi*(10628/10000-3*width) ∧
    |∑ k ∈ inside, inc k| < 2*Real.pi*(5266/10000-(3/5)*
      (twoCoreArc ρ s start + twoCoreArc ρ s right))
  obtain ⟨i,j,hij,hi,hj,hinside⟩ := c.two_ear_guards start chord hcard
  obtain ⟨h,x,hx,hface,horder⟩ := c.ear_guards_adjacent start chord i j hi hj
  have hleft : start.val ∈ faceVertices (s.faces.get h) := by
    rw [hface]
    simp [twoCoreOwnerAfter,twoCoreBoundaryOwner]
  have hright : right.val ∈ faceVertices (s.faces.get h) := by
    rw [hface]
    simp [right,twoCoreOwnerAfter,twoCoreBoundaryOwner]
  have hxface : x.val ∈ faceVertices (s.faces.get h) := by rw [hface]; simp
  have hu (e : Fin n) : (twoCoreInnerSite ρ s n hn e).val ∈ faceVertices (s.faces.get (c.face e)) := by
    rw [c.face_eq e]
    simp
  have hv (e : Fin n) : (twoCoreInnerSite ρ s n hn (next e)).val ∈ faceVertices (s.faces.get (c.face e)) := by
    rw [c.face_eq e]
    simp
  have hg (e : Fin n) : (c.guardIndex e).val ∈ faceVertices (s.faces.get (c.face e)) := by
    rw [c.face_eq e]
    simp [TwoCoreSupportedCycle.guardIndex]
  have hgi : start.val ∈ faceVertices (s.faces.get (c.face i)) := by simpa [hi] using hg i
  have hgj : right.val ∈ faceVertices (s.faces.get (c.face j)) := by simpa [right,hj] using hg j
  have hbounds := twoCoreOwnerBlock_short_bounds ρ s start 2 (Or.inl rfl) h hleft hright
  change 0 ≤ width ∧ width ≤ 1 ∧ width < 1-21143/100000 ∧ width ≤ 21143/100000 ∧
    Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
      s.boundary.angle ⟨start.val,by omega⟩) = Real.cos (2*Real.pi*width) at hbounds
  obtain ⟨h0,h1,hbranch,_,hangle⟩ := hbounds
  have hsum : (∑ k ∈ inside, inc k) = inc i + inc j := by simp [inside,hinside,hij]
  rcases horder with ⟨hnxt,hx⟩ | ⟨hnxt,hx⟩
  · have hvx : (twoCoreInnerSite ρ s n hn j).val ∈ faceVertices (s.faces.get h) := by simpa [hx] using hxface
    have hvi : (twoCoreInnerSite ρ s n hn j).val ∈ faceVertices (s.faces.get (c.face i)) := by simpa [hnxt] using hv i
    have hw := twoCore_unit_fan_W_price ρ s start right
      (twoCoreInnerSite ρ s n hn i) (twoCoreInnerSite ρ s n hn j)
      (twoCoreInnerSite ρ s n hn (next j)) (c.face i) h (c.face j)
      hgi (hu i) hvi hleft hright hvx hgj (hu j) (hv j) width h0 h1 hbranch hangle
    have hl := twoCore_unit_fan_net_price ρ s start right
      (twoCoreInnerSite ρ s n hn i) (twoCoreInnerSite ρ s n hn j)
      (twoCoreInnerSite ρ s n hn (next j)) (c.face i) h (c.face j)
      hgi (hu i) hvi hleft hright hvx hgj (hu j) (hv j)
    rw [hsum]
    constructor
    · simpa only [inc,c.point_eq,hnxt] using hw
    · simpa only [inc,c.point_eq,hnxt] using hl
  · have hvx : (twoCoreInnerSite ρ s n hn i).val ∈ faceVertices (s.faces.get h) := by simpa [hx] using hxface
    have hvj : (twoCoreInnerSite ρ s n hn i).val ∈ faceVertices (s.faces.get (c.face j)) := by simpa [hnxt] using hv j
    have hw := twoCore_unit_fan_W_price_reverse ρ s start right
      (twoCoreInnerSite ρ s n hn j) (twoCoreInnerSite ρ s n hn i)
      (twoCoreInnerSite ρ s n hn (next i)) (c.face j) h (c.face i)
      hgj (hu j) hvj hleft hright hvx hgi (hu i) (hv i) width h0 h1 hbranch hangle
    have hl := twoCore_unit_fan_L_price_reverse ρ s start right
      (twoCoreInnerSite ρ s n hn j) (twoCoreInnerSite ρ s n hn i)
      (twoCoreInnerSite ρ s n hn (next i)) (c.face j) h (c.face i)
      hgj (hu j) hvj hleft hright hvx hgi (hu i) (hv i)
    rw [hsum]
    constructor
    · simpa only [inc,c.point_eq,hnxt,add_comm] using hw
    · simpa only [inc,c.point_eq,hnxt,add_comm] using hl

end
end DiskCovering.N16.Lower.Classification
