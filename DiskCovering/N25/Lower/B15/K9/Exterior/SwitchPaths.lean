module

public import DiskCovering.N25.Lower.B15.K9.Exterior.OrderedWord
public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowScale
public import DiskCovering.N25.Lower.Classification.Annulus.ShortFan
public import DiskCovering.N25.Lower.Classification.CentralCountAlternatives

@[expose] public section

/-! Original switches seen by an exterior fan, including an omitted owner. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi SupportOrder.NineExterior
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)

def TwoSteps : Prop := ∀ u v, VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) →
  DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan u v≤2

/-- The short, positively oriented interval between the two actual OSS owners. -/
structure Sector (i : Fin D.size) where
  start : Fin C.boundary.count
  steps : Nat
  short : steps≤4
  ends : Classification.Annulus.Endpoints C D i start (SupportOrder.NineExterior.Arc.point start steps)

def Sector.sees {i : Fin D.size} (s : Sector C D i) (z : Fin C.boundary.count) : Prop :=
  C.boundary.next z=s.start ∨ ∃ j≤s.steps, z=SupportOrder.NineExterior.Arc.point s.start j

private theorem short_side {n : Nat} (hn : n=15) (a b : Fin n)
    (h : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤4) : SupportOrder.NineExterior.Arc.position a b≤4 ∨ SupportOrder.NineExterior.Arc.position b a≤4 := by
  subst n
  have := a.isLt
  have := b.isLt
  simp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,SupportOrder.NineExterior.Arc.position] at h ⊢
  omega

theorem sector_exists (hB : C.boundary.count=15) (i : Fin D.size) : Nonempty (Sector C D i) := by
  let a := C.centralSupporter D (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)
  let b := C.centralSupporter D i
  have ends : Classification.Annulus.Endpoints C D i a b := Or.inl ⟨rfl,rfl⟩
  have on := Classification.Annulus.endpoints_on C D i ends
  have span := Classification.Annulus.common_span C D i on.1 on.2
  rcases short_side hB a b (by omega) with h|h
  · exact ⟨⟨a,SupportOrder.NineExterior.Arc.position a b,h,by simpa only [SupportOrder.NineExterior.Arc.point_position] using ends⟩⟩
  · exact ⟨⟨b,SupportOrder.NineExterior.Arc.position b a,h,by rw [SupportOrder.NineExterior.Arc.point_position]; exact Or.inr ⟨rfl,rfl⟩⟩⟩

private theorem short_coordinate {n : Nat} (hn : n=15) (a : Fin n) {j : Nat} (hj : j≤4) :
    Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a j)=(j : ℤ) := by
  subst n
  have := a.isLt
  simp only [Classification.Annulus.coordinate,SupportOrder.NineExterior.Arc.point,Fin.val_mk]
  split_ifs <;> omega

theorem side_owner (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center)
    (step : TwoSteps C) {i : Fin D.size} (s : Sector C D i)
    {z : Fin C.boundary.count} (seen : Sector.sees C D s z) :
    Classification.Annulus.OnFan C D i z ∨ Classification.Annulus.OnFan C D i (C.boundary.next z) := by
  obtain ⟨start,last⟩ := Classification.Annulus.endpoints_on C D i s.ends
  rcases seen with h|⟨j,hj,rfl⟩
  · exact Or.inr (by rwa [h])
  by_cases h0 : j=0
  · left
    simpa only [h0,SupportOrder.NineExterior.Arc.point_zero] using start
  by_cases he : j=s.steps
  · left
    simpa only [he] using last
  let a := s.start
  let t := SupportOrder.NineExterior.Arc.point a j
  have ht : Classification.Annulus.coordinate a t=(j : ℤ) := short_coordinate hB a (hj.trans s.short)
  have hl := short_coordinate hB a s.short
  have h := Classification.Annulus.intermediate_or_ear C D i full (by omega) (by omega) s.ends
    (show 0<Classification.Annulus.coordinate a t by rw [ht]; omega)
    (show Classification.Annulus.coordinate a t<Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a s.steps) by rw [ht,hl]; omega)
    (fun u v _ _ huv => step u v huv)
  rcases h with here | ⟨u,v,_,hv,_,_,right⟩
  · exact Or.inl here
  · right
    rw [owner_next_point]
    have hn := short_coordinate hB a (show j+1≤4 by have := s.short; omega)
    have eqn : v=SupportOrder.NineExterior.Arc.point a (j+1) := Classification.Annulus.coordinate_inj a (by
      change Classification.Annulus.coordinate a t + 1 = Classification.Annulus.coordinate a v at right
      rw [ht] at right
      rw [hn]
      omega)
    simpa only [eqn] using hv

theorem switch_to_shell (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center)
    (step : TwoSteps C) {i : Fin D.size} (s : Sector C D i)
    {z : Fin C.boundary.count} (seen : Sector.sees C D s z) :
    length (vsub (C.boundary.switch z) (C.center (D.vertex i)))≤3*ρ := by
  let o := C.boundary.owner
  have join (b : Fin C.boundary.count) (h : Classification.Annulus.OnFan C D i b)
      (rod : sqDist (C.boundary.switch z) (C.center (o b))≤ρ^2) :
      length (vsub (C.boundary.switch z) (C.center (D.vertex i)))≤3*ρ := by
    have r := length_le_radius_of_sqDist_le C.cover.1 rod
    have e := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover h
    have t := length_vsub_triangle (C.boundary.switch z) (C.center (o b)) (C.center (D.vertex i))
    linarith
  have rods := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover z
  rcases side_owner C D hB full step s seen with h|h
  · exact join z h rods.1
  · exact join (C.boundary.next z) h rods.2

theorem six_rods (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center)
    (step : TwoSteps C) {i : Fin D.size} (s : Sector C D i)
    {a b : Fin C.boundary.count} (ha : Sector.sees C D s a) (hb : Sector.sees C D s b) :
    length (vsub (C.boundary.switch a) (C.boundary.switch b))≤6*ρ := by
  let x := C.center (D.vertex i)
  have left := switch_to_shell C D hB full step s ha
  have right := switch_to_shell C D hB full step s hb
  have join := length_vsub_triangle (C.boundary.switch a) x (C.boundary.switch b)
  rw [length_vsub_swap x (C.boundary.switch b)] at join
  linarith

theorem eight_rods (hB : C.boundary.count=15) (full : C.centralBlock=interiorSites C.center)
    (step : TwoSteps C) {i j : Fin D.size} (s : Sector C D i) (t : Sector C D j)
    (side : VoronoiAdjacent C.center (D.vertex i) (D.vertex j))
    {a b : Fin C.boundary.count} (ha : Sector.sees C D s a) (hb : Sector.sees C D t b) :
    length (vsub (C.boundary.switch a) (C.boundary.switch b))≤8*ρ := by
  let x := C.center (D.vertex i)
  let y := C.center (D.vertex j)
  have left := switch_to_shell C D hB full step s ha
  have right := switch_to_shell C D hB full step t hb
  have mid := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover side
  have one := length_vsub_triangle (C.boundary.switch a) x (C.boundary.switch b)
  have two := length_vsub_triangle x y (C.boundary.switch b)
  rw [length_vsub_swap y (C.boundary.switch b)] at two
  linarith

/-- Every shoulder is a real switch of the same original covering. For a
central chord one may combine the shoulders of either endpoint, including
when the true exterior triangulation contains an ear. -/
theorem physical_caps (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)
    (step : TwoSteps C) :
    ∃ s : ∀ i : Fin D.size, Sector C D i,
      (∀ i a b, Sector.sees C D (s i) a → Sector.sees C D (s i) b → ShortTurn C 2 a b) ∧
      (∀ i j, VoronoiAdjacent C.center (D.vertex i) (D.vertex j) →
        ∀ a b, Sector.sees C D (s i) a → Sector.sees C D (s j) b → ShortTurn C 3 a b) := by
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  let s := fun i => Classical.choice (sector_exists C D hB i)
  refine ⟨s,?_,?_⟩
  · intro i a b ha hb
    apply angular_gap C 2 a b (turn_cos C a b)
    norm_num
    exact six_rods C D hB full step (s i) ha hb
  · intro i j e a b ha hb
    apply angular_gap C 3 a b (turn_cos C a b)
    norm_num
    exact eight_rods C D hB full step (s i) (s j) e ha hb

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths
