module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B18.K9.Shell.PortRows
public import DiskCovering.N28.Lower.B18.OneEar.PortRows
public import DiskCovering.N28.Lower.Classification.AnnularRodRows
import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing

@[expose] public section

/-! Each face index uses its original Voronoi witness. Switch rods, face
rods, the oriented switch polygon and unit norms are paid by the normalized
cover; only the two original polygon area budgets enter as inequalities. -/

namespace DiskCovering.N28.Lower.B18.OriginalDeployment
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.B18.PortShape DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {rev : Bool} {s : Shape}

def Original (s : Shape) (label : Nat → Fin 28) (f : List Nat) (d : Fin 28 → Point) : Prop :=
  ∃ F : VoronoiFace d, ∀ j∈f, 18 ≤ j ∧ j < first s ∧ label j ∈ F.val

structure Chart (s : Shape) (C : BoundaryCycle d) (rev : Bool) where
  owners : Reading 18 C.count rev
  label : Nat → Fin 28
  owner_eq : ∀ i : Fin 18, label (18+i.val)=C.owner (owners.map i)
  original : ∀ f∈DiskCovering.N28.Lower.B18.PortShape.faces s, Original s label f d

namespace Chart

variable (L : Chart s C rev)

def witness (m : Nat) : Point :=
  match (DiskCovering.N28.Lower.B18.PortShape.faces s)[m]? with
  | none => (0,0)
  | some f => if h : Original s L.label f d then h.choose.witness else (0,0)

def point (a : Site) := reflected rev (
  if h : a.val<18 then C.switch (L.owners.edge ⟨a.val,h⟩)
  else if a.val<first s then d (L.label a.val) else L.witness (a.val-first s))

theorem anchor (i : Fin 18) :
    L.point (siteAt i.val)=reflected rev (C.switch (L.owners.edge i)) := by
  have h : i.val<86 := by have := i.isLt; omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,i.isLt]

theorem leg (hn : NormalizedCover d upperRadius) (a c : Site)
    (h : anchorRod a c ∨ faceRod (first s) (DiskCovering.N28.Lower.B18.PortShape.faces s) a c) :
    sqDist (L.point a) (L.point c) ≤ upperRadius^2 := by
  unfold point
  rw [reflected_distance]
  have low : 45 ≤ first s := by unfold first; split <;> decide
  rcases h with ⟨ha,he⟩|⟨ha,f,hf,hc⟩
  · let i : Fin 18 := ⟨a.val,ha⟩
    have root := C.switch_cells (L.owners.edge i)
    have st := L.owners.step i
    have touch : sqDist (C.switch (L.owners.edge i)) (d (C.owner (L.owners.map i)))≤upperRadius^2 ∧
        sqDist (C.switch (L.owners.edge i)) (d (C.owner (L.owners.map (finRotate 18 i))))≤upperRadius^2 := by
      have left := cell_distance_le hn.covering root.1
      have right := cell_distance_le hn.covering root.2
      rw [(boundary_next_eq_finRotate C)] at right
      cases rev <;> simp only [Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,ite_true] at left right st ⊢
      · exact ⟨left,by rw [st]; exact right⟩
      · exact ⟨st ▸ right,left⟩
    have legAt (j : Fin 18) (hj : c.val=18+j.val) :
        (if h : c.val<18 then C.switch (L.owners.edge ⟨c.val,h⟩)
         else if c.val<first s then d (L.label c.val) else L.witness (c.val-first s))=d (C.owner (L.owners.map j)) := by
      have h2 : c.val<first s := by have := j.isLt; omega
      rw [dite_eq_right (show ¬c.val<18 by omega), ite_eq_left h2, hj, L.owner_eq]
    rw [dite_eq_left ha]
    rcases he with he|he
    · rw [legAt i he]; exact touch.1
    · rw [legAt (finRotate 18 i) (by simpa only [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i] using he)]
      exact touch.2
  · cases hg : (DiskCovering.N28.Lower.B18.PortShape.faces s)[a.val-first s]? with
    | none => simp [hg] at hf
    | some t =>
      have eq : f=t := by simpa [hg] using hf
      subst f
      let hm := L.original t (List.mem_of_getElem? hg)
      obtain ⟨lo,hi,inc⟩ := hm.choose_spec c.val hc
      rw [dite_eq_right (show ¬a.val<18 by omega), ite_eq_right (not_lt_of_ge ha),
        dite_eq_right (show ¬c.val<18 by omega), ite_eq_left hi, witness, hg]
      dsimp only
      rw [dite_eq_left hm]
      exact cell_distance_le hn.covering (hm.choose.witness_mem hn.no_three_collinear _ inc)

theorem winding (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 18) L.point :=
  B16.LowDegree.UnmarkedRing.Layout.anchor_winding L.owners L.point L.anchor hc

/-- All projections refer to the original ordered centers and the original
Voronoi witness selected by each face index. -/
theorem deployment (hn : NormalizedCover d upperRadius)
    (hout : area (cycle 18 (ownerCount s)) L.point ≤ (outerCap s:ℝ)*(U:ℝ)^2)
    (hin : area (rim s) L.point ≤ (innerCap s:ℝ)*(U:ℝ)^2) : Deployment s L.point := by
  obtain ⟨g,hg,hs,hw⟩ := L.winding hn
  refine ⟨?_,L.leg hn,⟨g,hg,hs,fun i => (hw i).1⟩,hout,hin⟩
  intro v hv
  let i : Fin 18 := ⟨v.val,hv⟩
  have id : siteAt i.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  rw [←id,L.anchor]
  cases rev <;> simp [reflected,reflect_norm,C.switch_unit]

/-- Eliminate either kind of original nine-shell chart after paying the
areas of the two displayed polygons. -/
theorem excluded {clipped : Bool} {key : Nat}
    (hk : key ∈ (if clipped then DiskCovering.N28.Lower.B18.OneEar.keyGroups else K9.NineShell.keyGroups).flatten)
    (hs : DiskCovering.N28.Lower.B18.PortShape.read clipped key=some s) (hn : NormalizedCover d upperRadius)
    (hout : area (cycle 18 (ownerCount s)) L.point ≤ (outerCap s:ℝ)*(U:ℝ)^2)
    (hin : area (rim s) L.point ≤ (innerCap s:ℝ)*(U:ℝ)^2) : False := by
  cases clipped
  · exact K9.Shell.NineShell.PortRows.excludes_deployment key hk hs (L.deployment hn hout hin)
  · exact OneEar.PortRows.excludes_deployment key hk hs (L.deployment hn hout hin)

end Chart
end
end DiskCovering.N28.Lower.B18.OriginalDeployment
