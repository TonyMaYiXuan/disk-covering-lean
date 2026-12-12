module

public import DiskCovering.N28.Lower.B17.PortFans

@[expose] public section

namespace DiskCovering.N28.Lower.B17.PortFans
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralBarrier (deepSites)
open DiskCovering.N28.Lower.B17.TwoDeep ClippedNinePorts.PortLinks DiskCovering.N28.Lower.Energy.Area.Network Geometry.Basic.OrthogonalPhase
open B18.SingleDeep.Links (site neighbor)
open DiskCovering.N28.Lower.Energy.Area.IndexedWords
open scoped Classical

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def selected (x y : Fin 28) (flip right : Bool) := if flip=right then x else y

def label (h9 : A.rim.size=9) (x y : Fin 28) (R : Equiv.Perm (Fin 9)) (flip : Bool) : Vertex → Fin 28
  | .rim i => site A h9 (R i)
  | .deep right => selected x y flip right

def HasFace (v : Vertex → Fin 28) (u : Triangle) :=
  let (i,j,k):=u.vertices
  ∃ f : VoronoiFace d,f.val={v i,v j,v k}

private theorem oriented_edge (h9 : A.rim.size=9) (rev : Bool) (t i : Fin 9) :
    let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
    VoronoiAdjacent d (site A h9 (R i)) (site A h9 (R (i+1))) := by
  dsimp only
  rw [DiskCovering.N28.Lower.B17.OrientedPorts.step]
  cases rev
  · exact next_edge A h9 _
  · simpa only [ite_true,sub_add_cancel] using (symm (next_edge A h9 (DiskCovering.N28.Lower.B17.OrientedPorts.order true t i-1)))

private theorem oriented_chord (h9 : A.rim.size=9) (rev : Bool) (t i : Fin 9)
    (tip : Tip A h9 (DiskCovering.N28.Lower.B17.OrientedPorts.order rev t i)) :
    let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
    VoronoiAdjacent d (site A h9 (R (i-1))) (site A h9 (R (i+1))) := by
  dsimp only
  let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
  have h : VoronoiAdjacent d (site A h9 (R i-1)) (site A h9 (R i+1)) := by
    change VoronoiAdjacent d (site A h9 (R i-1)) (site A h9 (R i-1+2)) at tip
    simpa only [show R i-1+2=R i+1 by abel] using tip
  have pre:=DiskCovering.N28.Lower.B17.OrientedPorts.step rev t (i-1)
  rw [sub_add_cancel] at pre
  rw [DiskCovering.N28.Lower.B17.OrientedPorts.step]
  cases rev
  · have eq : DiskCovering.N28.Lower.B17.OrientedPorts.order false t (i-1)=DiskCovering.N28.Lower.B17.OrientedPorts.order false t i-1 := by
      simp only [Bool.false_eq_true,ite_false] at pre; rw [pre,add_sub_cancel_right]
    rw [eq]; exact h
  · have eq : DiskCovering.N28.Lower.B17.OrientedPorts.order true t (i-1)=DiskCovering.N28.Lower.B17.OrientedPorts.order true t i+1 := by
      simp only [ite_true] at pre; rw [pre,sub_add_cancel]
    rw [eq]; exact symm h

private theorem colour_on {c : Fin 9 → Colour} {a b : Fin 9} {flip : Bool}
    (ends : ∀i,c i=3 ↔ i=a ∨ i=b) (sd : sides c a b flip) (right : Bool) {i : Fin 9}
    (ons : onSide (shapeOf c a b) right i) (nz : c i≠0) :
    c i=3 ∨ c i=(if flip=right then 1 else 2) := by
  by_cases ha:i=a
  · exact Or.inl ((ends i).2 (Or.inl ha))
  by_cases hb:i=b
  · exact Or.inl ((ends i).2 (Or.inr hb))
  have h:=sd i ha hb nz
  right
  cases flip <;> cases right <;> by_cases inside : a < i ∧ i < b <;>
    simp_all [onSide,shapeOf,between]

/-- On the same physical rim order as the priced word, both original deep
sites acquire their own consecutive arc. Every retained adjacent pair or
chord across an ear and its assigned deep form an original Voronoi face. -/
theorem actual_faces {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y}) (hne : x≠y)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (rev : Bool) (t : Fin 9) (P : Ports A h9 x y) (a b : Fin 9) (hab : a<b)
    (matchEnds : let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
        (R a=P.first ∧ R b=P.second) ∨ (R a=P.second ∧ R b=P.first)) :
    let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
    let c:=colour A (h9:=h9) x y ∘ R
    ∃ flip : Bool,∀ f,sound (shapeOf c a b) f → HasFace (d:=d) (label A h9 x y R flip) f := by
  dsimp only
  let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
  let c:=colour A (h9:=h9) x y ∘ R
  let s:=shapeOf c a b
  have dd:=adjacent A h9 hd hne hu hn hp
  have ends (i) : c i=3 ↔ i=a ∨ i=b := by
    change colour A (h9:=h9) x y (R i)=3 ↔ _
    rw [TwoDeep.Ports.end_colours A P hd dd hp]
    rcases matchEnds with ⟨h,j⟩|⟨h,j⟩
    · rw [←h,←j,R.injective.eq_iff,R.injective.eq_iff]
    · rw [←h,←j,R.injective.eq_iff,R.injective.eq_iff,or_comm]
  obtain ⟨flip,sd⟩ : ∃ z : Bool,sides c a b z := by
    rcases ordered hab ends (DiskCovering.N28.Lower.B17.OrientedPorts.local_comp (TwoDeep.Ports.local_rule A P hd hne hu hn hp) rev t) with l|r
    · exact ⟨false,l⟩
    · exact ⟨true,r⟩
  have bit (i) : neighbor s.tips i=decide (c i=0) := by simp [s,shapeOf,tipMask,B18.K9.Shell.NineShell.Links.neighbor_maskOf]
  have dep (side) (i) (ons:onSide s side i) (nz:neighbor s.tips i=false) :
      VoronoiAdjacent d (selected x y flip side) (site A h9 (R i)) := by
    have nn:c i≠0 := by simpa [bit] using nz
    have chosen:=colour_on ends sd side ons nn
    change colour A (h9:=h9) x y (R i)=3 ∨ colour A (h9:=h9) x y (R i)=(if flip=side then 1 else 2) at chosen
    cases flip <;> cases side <;>
      by_cases hx:VoronoiAdjacent d x (site A h9 (R i)) <;>
      by_cases hy:VoronoiAdjacent d y (site A h9 (R i)) <;> simp_all [colour,selected]
  have chord (i) (hm:neighbor s.tips i=true) :
      VoronoiAdjacent d (site A h9 (R (i-1))) (site A h9 (R (i+1))) :=
    oriented_chord A h9 rev t i ((tip_colour A h9 hd hne hu hn hp _).mp (of_decide_eq_true ((bit i).symm.trans hm)))
  have edge:=oriented_edge A h9 rev t
  refine ⟨flip,?_⟩
  intro f ht
  cases f with
  | ear i =>
    apply Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
    · change VoronoiAdjacent d (site A h9 (R (i-1))) (site A h9 (R i))
      have prev := edge (i-1)
      dsimp only at prev
      simpa only [sub_add_cancel] using prev
    · exact edge i
    · exact symm (chord i ht)
  | pair side i j =>
    obtain ⟨oi,oj,ni,nj,h⟩:=ht
    apply Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
    · change VoronoiAdjacent d (site A h9 (R i)) (site A h9 (R j))
      rcases h with rfl|⟨rfl,tip⟩
      · exact edge i
      · simpa only [add_sub_cancel_right,show i+1+1=i+2 by abel] using chord (i+1) tip
    · exact symm (dep side j oj nj)
    · exact dep side i oi ni
  | port side i =>
    have both:= (ends i).2 ht
    have hi:=both
    change colour A (h9:=h9) x y (R i)=3 at hi
    have xy : VoronoiAdjacent d x (site A h9 (R i)) ∧ VoronoiAdjacent d y (site A h9 (R i)) := by
      unfold colour at hi; split_ifs at hi <;> simp_all
    apply Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
    · cases flip <;> cases side <;> first | exact dd | exact symm dd
    · cases flip <;> cases side <;> first | exact xy.1 | exact xy.2
    · cases flip <;> cases side <;> first | exact symm xy.1 | exact symm xy.2

end
end DiskCovering.N28.Lower.B17.PortFans
