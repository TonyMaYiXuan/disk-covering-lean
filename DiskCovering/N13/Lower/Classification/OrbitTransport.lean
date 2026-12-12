module

public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.OrbitTransport
open Geometry.Basic (length vsub)

open DiskCovering.N13.Lower.Energy.Metric DiskCovering.N13.Lower.Classification.Reduction Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi

/-- The cut is the old *switch* sent to switch zero. For a reflection, old
owner cut+1 becomes owner zero. This one-place offset preserves both rods. -/
structure Chart (b : Nat) where
  cut : Fin b
  reflected : Bool

def Chart.switch {b : Nat} (a : Chart b) (i : Nat) : Nat :=
  if a.reflected then
    if i ≤ a.cut.val then a.cut.val-i else b+a.cut.val-i
  else if a.cut.val+i < b then a.cut.val+i else a.cut.val+i-b

def successor (b i : Nat) : Nat := if i+1 < b then i+1 else 0

theorem successor_eq {b i : Nat} (hi : i < b) : successor b i = (i+1)%b := by
  unfold successor
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    have he : i+1 = b := by omega
    rw [he,Nat.mod_self]

def Chart.owner {b : Nat} (a : Chart b) (i : Nat) : Nat :=
  if a.reflected then successor b (a.switch i) else a.switch i

theorem switch_lt {b : Nat} (a : Chart b) (i : Nat) (hi : i ≤ b) : a.switch i < b := by
  have hc := a.cut.isLt
  unfold Chart.switch
  split_ifs <;> omega

theorem owner_rods {b : Nat} (a : Chart b) (i : Nat) (hi : i < b) :
    (a.owner i = a.switch i ∧ a.owner ((i+1)%b) = (a.switch i+1)%b) ∨
    (a.owner i = (a.switch i+1)%b ∧ a.owner ((i+1)%b) = a.switch i) := by
  rw [← successor_eq hi, ← successor_eq (switch_lt a i hi.le)]
  have hc := a.cut.isLt
  cases hh : a.reflected
  · left
    simp only [Chart.owner,hh,Bool.false_eq_true,ite_false,true_and]
    simp only [Chart.switch,hh,Bool.false_eq_true,ite_false,successor]
    split_ifs <;> omega
  · right
    simp only [Chart.owner,hh,ite_true,true_and]
    simp only [Chart.switch,hh,ite_true,successor]
    split_ifs <;> omega

noncomputable def Chart.phase {b : Nat} (a : Chart b) (u : Nat → ℝ) (i : Nat) : ℝ :=
  if a.reflected then
    if i ≤ a.cut.val then u a.cut.val-u (a.cut.val-i)
    else 1+u a.cut.val-u (b+a.cut.val-i)
  else if a.cut.val+i < b then u (a.cut.val+i)-u a.cut.val
    else 1+u (a.cut.val+i-b)-u a.cut.val

noncomputable def Chart.transform {b : Nat} (a : Chart b) (u : Nat → ℝ) (p : Point) : Point :=
  if a.reflected then rotatePoint (u a.cut.val) (Geometry.Basic.OrthogonalPhase.reflect p)
  else rotatePoint (-u a.cut.val) p

theorem transform_distance {b : Nat} (a : Chart b) (u : Nat → ℝ) (p q : Point) :
    length (vsub (a.transform u p) (a.transform u q)) = length (vsub p q) := by
  apply Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq
  cases h : a.reflected
  · simp only [Chart.transform,h,Bool.false_eq_true,ite_false,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint]
  · simp only [Chart.transform,h,ite_true,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint,Geometry.Basic.OrthogonalPhase.reflect_distance]

theorem transform_anchor {b : Nat} (a : Chart b) (u : Nat → ℝ) (i : Nat) :
    a.transform u (boundaryPoint (u (a.switch i))) = boundaryPoint (a.phase u i) := by
  have rotate (t : ℝ) : Geometry.Basic.OrthogonalPhase.reflect (boundaryPoint t) = boundaryPoint (-t) := by
    simp [Geometry.Basic.OrthogonalPhase.reflect,boundaryPoint,Real.cos_neg,Real.sin_neg]
  cases hh : a.reflected
  · simp only [Chart.transform,Chart.phase,Chart.switch,hh,Bool.false_eq_true,ite_false,
      rotatePoint_boundaryPoint]
    by_cases h : a.cut.val+i < b
    · simp only [h,ite_true]
      congr 1
    · simp only [h,ite_false]
      rw [show 1+u (a.cut.val+i-b)-u a.cut.val = (-u a.cut.val+u (a.cut.val+i-b))+1 by ring,
        boundaryPoint_period_one]
      congr 1
      ring
  · simp only [Chart.transform,Chart.phase,Chart.switch,hh,ite_true,rotate,rotatePoint_boundaryPoint]
    by_cases h : i ≤ a.cut.val
    · simp only [h,ite_true]
      congr 1
      ring
    · simp only [h,ite_false]
      rw [show 1+u a.cut.val-u (b+a.cut.val-i) = (u a.cut.val-u (b+a.cut.val-i))+1 by ring,
        boundaryPoint_period_one]
      congr 1
      ring

theorem phase_zero {b : Nat} (a : Chart b) (u : Nat → ℝ) : a.phase u 0 = 0 := by
  cases hh : a.reflected <;> simp [Chart.phase,hh,a.cut.isLt]

theorem phase_close {b : Nat} (a : Chart b) (u : Nat → ℝ) : a.phase u b = a.phase u 0+1 := by
  rw [phase_zero]
  have hc := a.cut.isLt
  cases hh : a.reflected
  · simp [Chart.phase,hh,show ¬a.cut.val+b < b by omega]
  · simp [Chart.phase,hh,show ¬b ≤ a.cut.val by omega]

/-- Consecutive new lifted turns differ by an *old consecutive gap*, also
when an endpoint passes through the fixed anchor. -/
theorem phase_gap {b : Nat} {fs : List Triple} (P : Physical b fs) (a : Chart b)
    (i : Nat) (hi : i < b) : ∃ j < b,
    a.phase P.turn (i+1)-a.phase P.turn i = P.turn (j+1)-P.turn j := by
  let s := a.cut.val
  have hs : s < b := a.cut.isLt
  have hc := P.close
  cases hh : a.reflected
  · by_cases h : s+i+1 < b
    · refine ⟨s+i,by omega,?_⟩
      simp only [Chart.phase,hh,Bool.false_eq_true,ite_false]
      change (if s+(i+1)<b then _ else _) - (if s+i<b then _ else _) = _
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show s+(i+1)=s+i+1 by omega]
      ring
    · by_cases he : s+i+1 = b
      · refine ⟨s+i,by omega,?_⟩
        simp only [Chart.phase,hh,Bool.false_eq_true,ite_false]
        change (if s+(i+1)<b then _ else _) - (if s+i<b then _ else _) = _
        rw [ite_eq_right (by omega),ite_eq_left (by omega),show s+(i+1)-b=0 by omega,he]
        linarith
      · refine ⟨s+i-b,by omega,?_⟩
        simp only [Chart.phase,hh,Bool.false_eq_true,ite_false]
        change (if s+(i+1)<b then _ else _) - (if s+i<b then _ else _) = _
        rw [ite_eq_right (by omega),ite_eq_right (by omega),show s+(i+1)-b=s+i-b+1 by omega]
        ring
  · by_cases h : i < s
    · refine ⟨s-i-1,by omega,?_⟩
      simp only [Chart.phase,hh,ite_true]
      change (if i+1 ≤ s then _ else _) - (if i ≤ s then _ else _) = _
      rw [ite_eq_left (by omega), ite_eq_left h.le,
        show s-(i+1)=s-i-1 by omega, show s-i-1+1=s-i by omega]
      ring
    · by_cases he : i = s
      · refine ⟨b-1,by omega,?_⟩
        simp only [Chart.phase,hh,ite_true]
        change (if i+1 ≤ s then _ else _) - (if i ≤ s then _ else _) = _
        rw [ite_eq_right (by omega), ite_eq_left he.le,
          show b+s-(i+1)=b-1 by omega, show s-i=0 by omega, show b-1+1=b by omega]
        linarith
      · refine ⟨b+s-i-1,by omega,?_⟩
        simp only [Chart.phase,hh,ite_true]
        change (if i+1 ≤ s then _ else _) - (if i ≤ s then _ else _) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show b+s-(i+1)=b+s-i-1 by omega, show b+s-i-1+1=b+s-i by omega]
        ring

theorem phase_order {b : Nat} {fs : List Triple} (P : Physical b fs) (a : Chart b)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ b) : a.phase P.turn i ≤ a.phase P.turn j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · obtain ⟨k,hk,eq⟩ := phase_gap P a j (by omega)
      have hg := P.monotone k (k+1) (by omega) (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)

theorem phase_cap {b : Nat} {fs : List Triple} (P : Physical b fs) (a : Chart b)
    (i : Nat) (hi : i < b) : a.phase P.turn (i+1)-a.phase P.turn i ≤ (gapCapQ : ℝ) := by
  obtain ⟨k,hk,eq⟩ := phase_gap P a i hi
  rw [eq]
  exact P.gapCap k hk

/-- Pull an existing realization back along any dihedral boundary action and
any reassignment of interior labels supplied by the simplicial isomorphism.
Only the needed incidences enter, so sorting or reordering face rows is harmless. -/
noncomputable def reindex {b : Nat} {old fresh : List Triple} (P : Physical b old)
    (a : Chart b) (label : Nat → Nat) (face : Triple → Triple)
    (hboundary : ∀ i < b, label i = a.owner i)
    (hface : ∀ f ∈ fresh, face f ∈ old)
    (hvertices : ∀ f ∈ fresh, ∀ v ∈ vertices f, label v ∈ vertices (face f)) :
    Physical b fresh where
  rho := P.rho
  small := P.small
  turn := a.phase P.turn
  zero := phase_zero a _
  close := phase_close a _
  monotone := phase_order P a
  gapCap := phase_cap P a
  center := fun j => a.transform P.turn (P.center (label j))
  witness := fun f => a.transform P.turn (P.witness (face f))
  boundaryRod := by
    intro i hi j hj
    rw [← transform_anchor,transform_distance]
    have hnext : (i+1)%b < b := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    have hbdy := owner_rods a i hi
    apply P.boundaryRod _ (switch_lt a i hi.le)
    rcases hj with he | he
    · rw [he, hboundary i hi]
      rcases hbdy with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rw [he, hboundary _ hnext]
      rcases hbdy with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  witnessRod := by
    intro f hf v hv
    rw [transform_distance]
    exact P.witnessRod _ (hface f hf) _ (hvertices f hf v hv)

/-- Specify a dihedral map by the old label of the new *owner* zero.
The same offset convention now works for both orientations. -/
def ownerChart {b : Nat} (start : Fin b) (reverse : Bool) : Chart b :=
  if reverse then
    ⟨⟨if start.val = 0 then b-1 else start.val-1,by
      have hs := start.isLt
      split <;> omega⟩,true⟩
  else ⟨start,false⟩

def dihedralOwner (b start : Nat) (reverse : Bool) (i : Nat) : Nat :=
  if reverse then
    if i ≤ start then start-i else b+start-i
  else if start+i < b then start+i else start+i-b

theorem ownerChart_apply {b : Nat} (start : Fin b) (reverse : Bool) (i : Nat) (hi : i < b) :
    (ownerChart start reverse).owner i = dihedralOwner b start.val reverse i := by
  have hs := start.isLt
  cases reverse
  · simp only [ownerChart,Chart.owner,Chart.switch,dihedralOwner,Bool.false_eq_true,ite_false]
  · simp only [ownerChart,Chart.owner,Chart.switch,dihedralOwner,successor,ite_true]
    split_ifs <;> omega

def relabeledFace (label : Nat → Nat) (f : Triple) : Triple :=
  let x := label f.1
  let y := label f.2.1
  let z := label f.2.2
  let low := min x (min y z)
  let high := max x (max y z)
  (low,x+y+z-low-high,high)

theorem mem_relabeledFace (label : Nat → Nat) (f : Triple) {v : Nat} (h : v ∈ vertices f) :
    label v ∈ vertices (relabeledFace label f) := by
  rcases f with ⟨x,y,z⟩
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at h
  dsimp [vertices,relabeledFace]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases h with rfl | rfl | rfl <;> omega

/-- All changes in orientation and interior labels are resolved by the
given map. The remaining combinatorial obligation is containment of the
relabelled sorted faces in the old table. -/
noncomputable def transport {b : Nat} {old fresh : List Triple} (P : Physical b old)
    (start : Fin b) (reverse : Bool) (label : Nat → Nat)
    (hboundary : ∀ i < b, label i = dihedralOwner b start.val reverse i)
    (hface : ∀ f ∈ fresh, relabeledFace label f ∈ old) : Physical b fresh :=
  reindex P (ownerChart start reverse) label (relabeledFace label)
    (fun i hi => (hboundary i hi).trans (ownerChart_apply start reverse i hi).symm)
    hface (fun f _ _ hv => mem_relabeledFace label f hv)

theorem transport_radius {b : Nat} {old fresh : List Triple} (P : Physical b old)
    (start : Fin b) (reverse : Bool) (label : Nat → Nat)
    (hboundary : ∀ i < b, label i = dihedralOwner b start.val reverse i)
    (hface : ∀ f ∈ fresh, relabeledFace label f ∈ old) :
    (transport P start reverse label hboundary hface).rho = P.rho := rfl

end DiskCovering.N13.Lower.Classification.OrbitTransport
