module

public import DiskCovering.N30.Lower.B18.OriginalEarsClosure

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation B16.StarFaceGeometry
open B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem two_cap_of_internal (length : 2<D.B) {i : Fin D.B} (edge : VoronoiAdjacent D.center (O D i) (vertex D i 2))
    (diag : Classification.OwnerChord.Internal D edge) :
    ∃ f : D.Face,Classification.OwnerChord.cap D edge={f} ∧ f.val={vertex D i 0,vertex D i 1,vertex D i 2} := by
  obtain ⟨f,labels⟩:=two_step_ear D edge
  let a:=vertex D i 0
  let b:=vertex D i 1
  let c:=vertex D i 2
  have unit : path D i 1=N D i:=path_step D i 0
  have ab : a≠b:=by rw [show b=O D (N D i) from congrArg (O D) unit];exact (boundary_labels D i).2.2
  have bc : b≠c:=by
    have ne:=(boundary_labels D (path D i 1)).2.2
    simpa only [b,c,vertex,path_step D i 1] using ne
  have af : a∈f.val:=by rw [labels];exact Finset.mem_insert_self _ _
  have bf : b∈f.val:=by rw [labels];simp [b,vertex]
  have cf : c∈f.val:=by rw [labels];simp [c,vertex]
  have hpos : 0<orient (D.center a) (D.center b) (D.center c):=by
    have step : b=D.boundary.owner (D.boundary.next i):=congrArg (O D) unit
    rw [step]
    exact boundary_face_third_left D.boundary D.normalizedCover D.rho_half i f af (step ▸ bf) cf
      edge.1.symm (step ▸ bc.symm)
  have pay : faceFlux D f=orient (D.center a) (D.center b) (D.center c):=by
    rw [show faceFlux D f=_ from Classification.OwnerAreaBudget.face_flux_eq D f,named_area af bf cf ab edge.1 bc,abs_of_pos hpos]
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne']
  have act:=inside_star D edge diag (by omega) (by decide : 0<1) (by decide : 1<2) f bf
  have integral:=Classification.OwnerChord.integrated D edge diag (by omega : 2≤D.B) (edgeFlux D)
    (fun x y=>by dsimp [edgeFlux,cross];ring)
  change (∑ g∈Classification.OwnerChord.cap D edge,faceFlux D g)=(∑ t∈steps D i 2,edgeCross D t)-cross (D.center a) (D.center c) at integral
  rw [arc_cross_sum D (by omega : 2≤D.B)] at integral
  have arc : arcCross D i 0 2=cross (D.center a) (D.center b)+cross (D.center b) (D.center c):=by
    simp [arcCross,Finset.sum_range_succ,a,b,c,point,vertex]
  rw [arc] at integral
  have det : orient (D.center a) (D.center b) (D.center c)=cross (D.center a) (D.center b)+
      cross (D.center b) (D.center c)-cross (D.center a) (D.center c):=by dsimp [orient,vsub,cross];ring
  have erased : (Classification.OwnerChord.cap D edge).erase f=∅:=by
    by_contra non
    have pos:=Finset.sum_pos (fun g (_:g∈(Classification.OwnerChord.cap D edge).erase f)=>genuine_face_pos D g)
      (Finset.nonempty_iff_ne_empty.mpr non)
    have split:=Finset.sum_erase_add (Classification.OwnerChord.cap D edge) (faceFlux D) act
    change 0<∑ g∈(Classification.OwnerChord.cap D edge).erase f,faceFlux D g at pos
    linarith only [pos,split,integral,pay,det]
  exact ⟨f,by rw [←Finset.insert_erase act,erased]; rfl,labels⟩

theorem two_cap (hb : D.B=18) {i : Fin D.B} (edge : VoronoiAdjacent D.center (O D i) (vertex D i 2)) :
    ∃ f : D.Face,Classification.OwnerChord.cap D edge={f} ∧ f.val={vertex D i 0,vertex D i 1,vertex D i 2} :=
  two_cap_of_internal D (by omega) edge (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) edge)

/-- Every face in a two- or three-step cap uses only original owners in that
window. In a four-owner cap each constituent face meets one of the two
intermediate owners. -/
theorem cap_sites (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B} {k : ℕ}
    (lo : 2≤k) (hi : k≤3) (edge : VoronoiAdjacent D.center (O D i) (vertex D i k)) {f : D.Face}
    (hf : f∈Classification.OwnerChord.cap D edge) :
    (∀ z∈f.val,∃ r≤k,z=vertex D i r) ∧ ∃ r,0<r ∧ r<k ∧ vertex D i r∈f.val := by
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · obtain ⟨g,eq,lab⟩:=two_cap D hb edge
    rw [eq,Finset.mem_singleton] at hf;subst f
    constructor
    · intro z hz;rw [lab,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with h|h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    · exact ⟨1,by decide,by decide,by rw [lab];simp⟩
  · obtain ⟨g,h,_,eq,pattern⟩:=Classification.OwnerChord.quadrilateral D hb hn hU edge
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hf
    have sub (u : D.Face) {a b c : Fin 4} (midB : 0<b.val ∧ b.val<3)
        (labs : u.val={Classification.OwnerChord.four D i a,Classification.OwnerChord.four D i b,Classification.OwnerChord.four D i c}) :
        (∀ z∈u.val,∃ r≤3,z=vertex D i r) ∧ ∃ r,0<r ∧ r<3 ∧ vertex D i r∈u.val:=by
      constructor
      · intro z hz;rw [labs,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with t|t|t
        · exact ⟨a.val,by have :=a.isLt;omega,t⟩
        · exact ⟨b.val,by have :=b.isLt;omega,t⟩
        · exact ⟨c.val,by have :=c.isLt;omega,t⟩
      · exact ⟨b.val,midB.1,midB.2,by rw [labs];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    rcases pattern with ⟨A,B⟩|⟨A,B⟩ <;> rcases hf with rfl|rfl
    · exact sub _ (by decide) A
    · exact sub _ (by decide) B
    · exact sub _ (by decide) A
    · exact sub _ (by decide) B

theorem cap_pure (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B} {k : ℕ}
    (lo : 2≤k) (hi : k≤3) (edge : VoronoiAdjacent D.center (O D i) (vertex D i k)) {f : D.Face}
    (hf : f∈Classification.OwnerChord.cap D edge) : IsOwnerFace D f:=by
  intro z hz
  obtain ⟨r,_,eq⟩:=(cap_sites D hb hn hU lo hi edge hf).1 z hz
  exact eq.symm ▸ D.boundary.owner_boundary _

end
end DiskCovering.N30.Lower.B18.OriginalEars
