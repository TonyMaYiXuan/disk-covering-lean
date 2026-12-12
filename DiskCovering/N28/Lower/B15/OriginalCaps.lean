module

public import DiskCovering.N28.Lower.B15.CapInterior
meta import DiskCovering.N28.Lower.B15.CapInterior

@[expose] public section

namespace DiskCovering.N28.Lower.B15.OriginalCaps
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.B15.CapFaces DiskCovering.N28.Lower.B15.CapContour Geometry.Rod.TwoLayerBoundaryCount Minimality.TwoSideCapacity
open Minimality.ThreeChain (sites vertices)
open Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators

def kind (k : Bool) (r : DiskCovering.N28.Lower.B15.CapPrices.Row) := if k then 3≤r.val else r.val<3
local instance (k : Bool) (r : DiskCovering.N28.Lower.B15.CapPrices.Row) : Decidable (kind k r) := by
  cases k <;> unfold kind <;> infer_instance

private def distance (a b : Fin 15) := max a.val b.val-min a.val b.val
private theorem distance_comm (a b : Fin 15) : distance a b=distance b a := by
  unfold distance; rw [max_comm a.val b.val,min_comm a.val b.val]
private theorem options : ∀ (k : Bool) (i j : Fin 15),i≠j →
    (distance i j≤DiskCovering.N28.Lower.B15.ShortCaps.steps k ∨ 15-distance i j≤DiskCovering.N28.Lower.B15.ShortCaps.steps k) →
    (∃ r : DiskCovering.N28.Lower.B15.CapPrices.Row,kind k r ∧ i+endIndex (width r)=j) ∨
    (∃ r : DiskCovering.N28.Lower.B15.CapPrices.Row,kind k r ∧ j+endIndex (width r)=i) := by native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def Received (h15 : C.count=15) (k : Bool) (i j : Fin C.count) (p s : Fin 28) :=
  ∃ a : Fin 15,∃ r : DiskCovering.N28.Lower.B15.CapPrices.Row,kind k r ∧ (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map 0=i ∧
    (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map (endIndex (width r))=j ∧
    ∃ F : Finset (VoronoiFace d),
      boundaryEdges F sides=DiskCovering.N28.Lower.B15.CapFaces.boundary h15 a r p s ∧ F.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r ∧
      ((sites F) \ vertices (DiskCovering.N28.Lower.B15.CapFaces.boundary h15 a r p s)).card ≤ interiorLimit r

private theorem filler (h15 : C.count=15) (p : Fin 28) : ∃ s,s∉unitBoundaryCells d ∧ p≠s := by
  have hc := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15] at hc
  by_contra! fail
  have sub : interiorSites d⊆{p} := by
    intro s hs; exact Finset.mem_singleton.mpr (fail s (mem_interiorSites.mp hs)).symm
  have h := Finset.card_le_card sub
  rw [Finset.card_singleton] at h
  omega

private theorem map0 (h15 : C.count=15) (i : Fin C.count) :
    (DiskCovering.N28.Lower.B15.FanRuns.shift h15 (finCongr h15 i)).map 0=i := by simp [DiskCovering.N28.Lower.B15.FanRuns.shift]
private theorem mapN (h15 : C.count=15) {i j : Fin C.count} {r : DiskCovering.N28.Lower.B15.CapPrices.Row}
    (eq : finCongr h15 i+endIndex (width r)=finCongr h15 j) :
    (DiskCovering.N28.Lower.B15.FanRuns.shift h15 (finCongr h15 i)).map (endIndex (width r))=j :=
  (congrArg (finCongr h15.symm) eq).trans ((finCongr h15).symm_apply_apply j)

/-- The path and its original endpoints determine one of the two directed
short caps. The dummy label vanishes from the two-edge boundary set. -/
theorem two (hn : NormalizedCover d upperRadius) (h15 : C.count=15) {i j : Fin C.count}
    (ne : i≠j) {p : Fin 28} (hi : p∉unitBoundaryCells d)
    (left : VoronoiAdjacent d (C.owner i) p) (right : VoronoiAdjacent d p (C.owner j)) :
    Received h15 false i j p p ∨ Received h15 false j i p p := by
  let x := finCongr h15 i
  let y := finCongr h15 j
  have range (a b : Fin 15) (ab : a≤b)
      (l : VoronoiAdjacent d (C.owner (finCongr h15.symm a)) p) (h : VoronoiAdjacent d p (C.owner (finCongr h15.symm b))) :
      distance a b≤3 ∨ 15-distance a b≤3 := by
    have raw := DiskCovering.N28.Lower.B15.ShortCaps.two hn h15 a b ab l h
    have bounds : a.val ≤ b.val := ab
    change max a.val b.val - min a.val b.val ≤ _ ∨ 15 - (max a.val b.val - min a.val b.val) ≤ _
    rw [max_eq_right bounds, min_eq_left bounds]
    exact raw
  have dist : distance x y≤3 ∨ 15-distance x y≤3 := by
    rcases le_total x y with ab|ba
    · exact range x y ab (by simpa [x] using left) (by simpa [y] using right)
    · rw [distance_comm x y]
      exact range y x ba (by simpa [y] using right.symm) (by simpa [x] using left.symm)
  obtain ⟨s,hs,ps⟩ := filler h15 p
  have make {i j : Fin C.count} (l : VoronoiAdjacent d (C.owner i) p)
      (h : VoronoiAdjacent d p (C.owner j)) {r : DiskCovering.N28.Lower.B15.CapPrices.Row} (small : r.val<3)
      (eq : finCongr h15 i+endIndex (width r)=finCongr h15 j) : Received h15 false i j p p := by
    let a := finCongr h15 i
    have first := map0 h15 i
    have last := mapN h15 eq
    let P : Path h15 a r := {
      p := p
      s := s
      innerP := hi
      innerS := hs
      distinct := ps
      left := by
        change VoronoiAdjacent d (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map 0)) p
        rwa [first]
      finish := by
        rw [ite_eq_left small]
        change VoronoiAdjacent d p (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map _))
        rwa [last]
    }
    obtain ⟨F,hF,cap,limit⟩ := filled P hn
    refine ⟨a,r,small,first,last,F,?_,cap,?_⟩
    · simpa [P,boundary,back,small] using hF
    · simpa [P,boundary,back,small] using limit
  rcases options false x y ((finCongr h15).injective.ne ne) dist with ⟨r,s,e⟩|⟨r,s,e⟩
  · exact Or.inl (make left right s e)
  · exact Or.inr (make right.symm left.symm s e)

theorem three (hn : NormalizedCover d upperRadius) (h15 : C.count=15) {i j : Fin C.count}
    (ne : i≠j) {p s : Fin 28} (hi : p∉unitBoundaryCells d) (hs : s∉unitBoundaryCells d)
    (left : VoronoiAdjacent d (C.owner i) p) (middle : VoronoiAdjacent d p s) (right : VoronoiAdjacent d s (C.owner j)) :
    Received h15 true i j p s ∨ Received h15 true j i s p := by
  let x := finCongr h15 i
  let y := finCongr h15 j
  have range {p s : Fin 28} (a b : Fin 15) (ab : a≤b)
      (l : VoronoiAdjacent d (C.owner (finCongr h15.symm a)) p) (m : VoronoiAdjacent d p s)
      (h : VoronoiAdjacent d s (C.owner (finCongr h15.symm b))) :
      distance a b≤5 ∨ 15-distance a b≤5 := by
    have raw := DiskCovering.N28.Lower.B15.ShortCaps.three hn h15 a b ab l m h
    have bounds : a.val ≤ b.val := ab
    change max a.val b.val - min a.val b.val ≤ _ ∨ 15 - (max a.val b.val - min a.val b.val) ≤ _
    rw [max_eq_right bounds, min_eq_left bounds]
    exact raw
  have dist : distance x y≤5 ∨ 15-distance x y≤5 := by
    rcases le_total x y with ab|ba
    · exact range x y ab (by simpa [x] using left) middle (by simpa [y] using right)
    · rw [distance_comm x y]
      exact range y x ba (by simpa [y] using right.symm) middle.symm (by simpa [x] using left.symm)
  have make {p s : Fin 28} {i j : Fin C.count} (hp : p∉unitBoundaryCells d) (hs : s∉unitBoundaryCells d)
      (l : VoronoiAdjacent d (C.owner i) p) (m : VoronoiAdjacent d p s)
      (h : VoronoiAdjacent d s (C.owner j)) {r : DiskCovering.N28.Lower.B15.CapPrices.Row} (large : 3≤r.val)
      (eq : finCongr h15 i+endIndex (width r)=finCongr h15 j) : Received h15 true i j p s := by
    let a := finCongr h15 i
    have first := map0 h15 i
    have last := mapN h15 eq
    let P : Path h15 a r := {
      p := p
      s := s
      innerP := hp
      innerS := hs
      distinct := m.1
      left := by
        change VoronoiAdjacent d (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map 0)) p
        rwa [first]
      finish := by
        rw [ite_eq_right (by omega : ¬r.val < 3)]
        refine ⟨m, ?_⟩
        change VoronoiAdjacent d s (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map _))
        rwa [last]
    }
    obtain ⟨F,hF,cap,limit⟩ := filled P hn
    exact ⟨a,r,large,first,last,F,hF,cap,limit⟩
  rcases options true x y ((finCongr h15).injective.ne ne) dist with ⟨r,s,e⟩|⟨r,s,e⟩
  · exact Or.inl (make hi hs left middle right s e)
  · exact Or.inr (make hs hi right.symm middle.symm left.symm s e)

end
end DiskCovering.N28.Lower.B15.OriginalCaps
