module

public import DiskCovering.N26.Lower.B16.Caps.Incidence
public import DiskCovering.N26.Lower.B16.FanPrices.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open Caps.Residual.B16Caps.Fans (amount earStart fan fan_sums finish hops labelled_owner start trueFace)
open Caps.Residual.B16Caps (shape)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Minimality Minimality.LocalStars Minimality.FullRim Ring.Residual.B16Ring B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

def positiveSector (i offset : Nat) (ds : List Nat) : DiskCovering.N26.Lower.Residual.FanTopology.Faces :=
  (List.finRange ds.length).flatMap fun j =>
    let x := offset+advanceBefore ds j.val
    let w := ds[j.val]
    ⟨x%16,(x+w)%16,16+i⟩ :: (if w=2 then [⟨x%16,(x+1)%16,(x+2)%16⟩] else [])

def positiveRows (rs : List (List Nat)) : DiskCovering.N26.Lower.Residual.FanTopology.Faces :=
  (List.finRange rs.length).flatMap fun i =>
    let offset := advanceBefore (rs.map List.sum) i.val
    let left := (i.val+rs.length-1)%rs.length
    ⟨offset%16,16+i.val,16+left⟩ :: positiveSector i.val offset rs[i.val]

def rootRows (rs : List (List Nat)) (c : Nat) : DiskCovering.N26.Lower.Residual.FanTopology.Faces :=
  (List.finRange rs.length).filterMap fun i =>
    let j := (i.val+1)%rs.length
    if Classification.Uniform.triple (16+i.val) (16+j) 25 ∈ coreFaces c then some ⟨16+i.val,16+j,25⟩ else none

def rowTrue {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (place : Nat → Fin D.m) (q : DiskCovering.N26.Lower.Residual.FanTopology.Face) :=
  TrueFace D (place q.a) (place q.b) (place q.c)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)
  (cap : R≤workingUpper) (hm : D.m=26)

include cap hm in
theorem positiveSector_real (small : A.rim.size≤10) (i : Nat) (hi : i<A.rim.size) {face : DiskCovering.N26.Lower.Residual.FanTopology.Face}
    (hit : face∈positiveSector i (advanceBefore ((fan D hb A full cut).map List.sum) i)
      (hops D hb A full (sector A cut i))) :
    rowTrue D (fun n => label D A hb cut (modCenter n)) face := by
  let p := advanceBefore ((fan D hb A full cut).map List.sum) i
  let s := sector A cut i
  let ds := hops D hb A full s
  obtain ⟨j,_,which⟩ := List.mem_flatMap.mp hit
  let idx : Fin (A.advance s) := ⟨j.val,by simpa only [hops,List.length_ofFn] using j.isLt⟩
  let slot : Steps A := ⟨s,idx⟩
  let x := p+advanceBefore ds j.val
  have hop : ds[j.val]=amount D hb A full slot := by simp [ds,hops,slot,idx]
  let lbl := label D A hb cut
  have left : lbl (modCenter (x%16))=D.boundary.owner (start D A full slot) :=
    (labelled_owner D A hb cut x).trans (congrArg _ (Caps.Residual.B16Caps.Fans.address D A hb full cut cap hm i j.val hi idx.isLt.le))
  have right : lbl (modCenter ((x+ds[j.val])%16))=D.boundary.owner (finish D A full slot) := by
    dsimp only [lbl]
    rw [labelled_owner]
    apply congrArg _
    have addr := Caps.Residual.B16Caps.Fans.address D A hb full cut cap hm i (j.val+1) hi idx.isLt
    change D.boundary.next^[p+advanceBefore ds (j.val+1)] (firstOwner (D:=D) A cut)=
      finish D A full slot at addr
    have bound : j.val<ds.length := j.isLt
    have entry : ds[j.val]?.getD 0=ds[j.val] := by simp [bound]
    simpa only [x,advanceBefore,entry,←Nat.add_assoc] using addr
  rcases List.mem_cons.mp which with same|tip
  · subst face
    change TrueFace D (lbl (modCenter (x%16))) (lbl (modCenter ((x+ds[j.val])%16)))
      (lbl (modCenter (16+i)))
    rw [left,right,show lbl (modCenter (16+i))=A.rim.vertex s from lab_shell D A hb cut small i hi]
    exact trueFace D A full slot
  · split at tip <;> rename_i jump
    · obtain rfl := List.mem_singleton.mp tip
      have doubled : amount D hb A full slot=2 := hop.symm.trans jump
      have ear := K9.Residual.B16Nine.TwoEars.actualEar D hb (earStart D hb A full slot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,doubled⟩))
      obtain ⟨e⟩ := ear
      change TrueFace D (lbl (modCenter (x%16))) (lbl (modCenter ((x+1)%16))) (lbl (modCenter ((x+2)%16)))
      let a := start D A full slot
      have before : D.boundary.next^[x] (firstOwner (D:=D) A cut)=a :=
        Caps.Residual.B16Caps.Fans.address D A hb full cut cap hm i j.val hi idx.isLt.le
      rw [left,show lbl (modCenter ((x+1)%16))=_ from labelled_owner D A hb cut (x+1),
        show lbl (modCenter ((x+2)%16))=_ from labelled_owner D A hb cut (x+2)]
      simp only [show x+2=(x+1)+1 by omega,Function.iterate_succ_apply',before]
      have shape : e.front.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
          D.boundary.owner (D.boundary.next (D.boundary.next a))} := e.shape
      refine ⟨e.front,shape,?_⟩
      apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half a e.front
      · rw [shape]; exact Finset.mem_insert_self _ _
      · rw [shape]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact (List.not_mem_nil tip).elim


include cap hm in
theorem all_positive (small : A.rim.size≤10) :
    ∀ q∈positiveRows (fan D hb A full cut),rowTrue D (fun n => label D A hb cut (modCenter n)) q := by
  intro q h
  let rs := fan D hb A full cut
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp h
  have len : rs.length=A.rim.size := by simp [rs,fan]
  have hi : i.val<A.rim.size := len ▸ i.isLt
  let v := sector A cut i.val
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim v
  rcases List.mem_cons.mp mem with root|fanMem
  · subst q
    let o := D.boundary.owner (A.supportOwner p)
    have ol : label D A hb cut (modCenter ((advanceBefore (rs.map List.sum) i.val)%16))=o := by
      rw [labelled_owner,fan_sums D hb cap hm A full]
      exact congrArg _ (support_address D A (Ring.Residual.B16Ring.Winding.step D A hb) (transport D A hb) cut i.val hi.le).symm
    have sl : label D A hb cut (modCenter (16+i.val))=A.rim.vertex v := lab_shell D A hb cut small i.val hi
    have tl : label D A hb cut (modCenter (16+(i.val+rs.length-1)%rs.length))=A.rim.vertex p := by
      rw [congrArg (fun n => (i.val+n-1)%n) len,
        lab_shell D A hb cut small _ (Nat.mod_lt _ (by have := A.seven; omega)),←Ring.Residual.B16Ring.previous_sector]
    have e := join_triangle A p
    have nv : finRotate A.rim.size p=v := (finRotate A.rim.size).apply_symm_apply v
    dsimp only at e
    rw [nv] at e
    have directed : TrueFace D (A.rim.vertex v) (A.rim.vertex p) o :=
      ⟨A.rim.outsideFace p,e.1.trans (by ext z; simp [o,or_comm,or_left_comm]),e.2⟩
    change TrueFace D (label D A hb cut (modCenter ((advanceBefore (rs.map List.sum) i.val)%16)))
      (label D A hb cut (modCenter (16+i.val)))
      (label D A hb cut (modCenter (16+(i.val+rs.length-1)%rs.length)))
    rw [ol,sl,tl]
    exact (directed.rotate D).rotate D
  · exact positiveSector_real D A hb full cut cap hm small i.val hi
      (by
        simp only [fan,List.getElem_ofFn] at fanMem
        exact fanMem)

include full in
theorem deep_positive (s9 : A.rim.size=9) :
    ∀ q∈rootRows (fan D hb A full cut) (centralCode D A hb cut),
      rowTrue D (fun n => label D A hb cut (modCenter n)) q := by
  intro q h
  let rs := fan D hb A full cut
  obtain ⟨i,_,mem⟩ := List.mem_filterMap.mp h
  dsimp only at mem
  split at mem <;> rename_i row
  · obtain rfl := Option.some.inj mem
    let j := (i.val+1)%rs.length
    let place := fun n => label D A hb cut (modCenter n)
    have len : rs.length=A.rim.size := by simp [rs,fan]
    have hi : i.val<A.rim.size := len ▸ i.isLt
    have positive : 0<rs.length := len.symm ▸ (show 0<A.rim.size by omega)
    have hj : j<A.rim.size := len ▸ Nat.mod_lt _ positive
    let u := sector A cut i.val
    let v := finRotate A.rim.size u
    have sv : sector A cut j=v := by
      apply Fin.ext
      simp only [sector,finRotate_iterate_val,v,u,j,len,finRotate_val,s9,Nat.add_mod_mod,Nat.mod_add_mod]
      omega
    have x : place (16+i.val)=A.rim.vertex u := lab_shell D A hb cut (by omega) i.val hi
    have y : place (16+j)=A.rim.vertex v := (lab_shell D A hb cut (by omega) j hj).trans (congrArg _ sv)
    have z : place 25=A.root.val := by simp [place,label,modCenter,s9]
    obtain ⟨T,lab⟩ := labelled_central D A hb (by omega) cut
    let t := Classification.Uniform.triple (16+i.val) (16+j) 25
    obtain ⟨g,gt⟩ := T.faces t (List.mem_append_right _ row)
    have a : A.rim.vertex u∈g.val := by rw [←x]; simpa only [place,←lab] using gt _ (Finset.mem_insert_self _ _)
    have b : A.rim.vertex v∈g.val := by rw [←y]; simpa only [place,←lab] using gt _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have c : A.root.val∈g.val := by rw [←z]; simpa only [place,←lab] using gt _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have d : A.rim.vertex u≠A.rim.vertex v := A.rim.vertex.injective.ne (by
      intro eq; have := congrArg Fin.val eq; simp only [v,finRotate_val,s9] at this; have := u.isLt; omega)
    have away (b : Fin A.rim.size) : A.rim.vertex b≠A.root.val := fun e =>
      A.rootDeep (e ▸ (Finset.mem_inter.mp (A.rim.vertex_mem b)).2)
    have dc : A.rim.vertex v≠A.root.val := away v
    have ac : A.rim.vertex u≠A.root.val := away u
    have three := ((mem_voronoiFaces_iff D.center g.val).mp g.prop).1
    have shape : g.val={A.rim.vertex u,A.rim.vertex v,A.root.val} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro a (And.intro b c)
      · simp [three,d,dc,ac]
    have dirs := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle g)
      (positiveTriangle_valid D.normalizedCover g) (A.rim.vertex u) (A.rim.vertex v)).mpr
      ⟨d,by rwa [positiveTriangle_vertices],by rwa [positiveTriangle_vertices]⟩
    change TrueFace D (place (16+i.val)) (place (16+j)) (place 25)
    rw [x,y,z]
    refine ⟨g,shape,dirs.resolve_right (fun inv => ?_)⟩
    have eq := directed_edge_unique D.normalizedCover g (A.rim.outsideFace u) _ inv (A.rim.outside_edge u)
    have ext := eq ▸ c
    rw [A.rim.outside_vertices] at ext
    simp only [Finset.mem_insert,Finset.mem_singleton] at ext
    rcases ext with contradict|contradict|contradict
    · exact ac contradict.symm
    · exact dc contradict.symm
    · exact mem_interiorSites.mp A.root.property (contradict.symm ▸ A.rim.support_outer u)
  · contradiction

end
end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16Caps.Fans
