module

public import DiskCovering.N26.Lower.Residual.StarSevenData
public import DiskCovering.N26.Lower.Residual.StarSevenEar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N26.Lower.Residual.StarSevenData
meta import DiskCovering.N26.Lower.Residual.StarSevenEar
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (length length_nonneg)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem different {k : ℕ} (h : k=8) (i : Fin k) :
    (finRotate k).symm i≠i ∧ i≠finRotate k i ∧ (finRotate k).symm i≠finRotate k i := by
  subst k
  have q : ∀ j : Fin 8,(finRotate 8).symm j≠j ∧ j≠finRotate 8 j ∧
      (finRotate 8).symm j≠finRotate 8 j := by decide +kernel
  exact q i

/-- The physical ear face on the winding cycle, in its own original labels. -/
theorem missing_face (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (total : (DiskCovering.N26.Lower.Residual.Star.SevenEar.central A).card=8) (full : originalBlock A.root=interiorSites D.center)
    (h7 : (neighbors D.center A.root.val).card=7) (i : Fin C.cycle.length)
    (missing : nearFlag C A.root.val i=false) : ∃ F : D.Face,
      C.cycle.vertex ((finRotate _).symm i)∈F.val ∧ C.cycle.vertex i∈F.val ∧
      C.cycle.vertex (finRotate _ i)∈F.val := by
  let v := C.cycle.vertex
  let r := finRotate C.cycle.length
  let p := r.symm i
  let f := fun j => (C.support j).inside
  have return_i : r p=i := r.apply_symm_apply i
  have n : ¬VoronoiAdjacent D.center A.root.val (v i) := by
    simpa [nearFlag,mem_neighbors,v] using missing
  have inner (j : Fin C.cycle.length) : v j∈(f j).val ∧ v (r j)∈(f j).val := by
    change _∈(C.support j).inside.val ∧ _∈(C.support j).inside.val
    rw [(C.support j).inside_eq]
    simp [v,r]
  have root_ne : A.root.val≠v i := fun h => A.rootDeep (h.symm ▸ cycle_shell D C i)
  obtain ⟨only,eq⟩ := DiskCovering.N26.Lower.Residual.Star.SevenEar.only_outer_face A total h7
  have touching (j : Fin C.cycle.length) (h : v i∈(f j).val) : (f j).val=only := by
    have original : (f j).val∈DiskCovering.N26.Lower.Residual.Star.SevenEar.central A :=
      Finset.mem_filter.mpr ⟨(f j).prop,by
        rw [full]
        intro w hw
        exact mem_interiorSites.mpr (((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) _).mp (C.support j).insideIII w hw)⟩
    have away : A.root.val∉(f j).val := fun hz => n
      (Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover _ root_ne hz h)
    have hmem : (f j).val∈(DiskCovering.N26.Lower.Residual.Star.SevenEar.central A).filter (fun t => A.root.val∉t) :=
      Finset.mem_filter.mpr ⟨original,away⟩
    rwa [eq,Finset.mem_singleton] at hmem
  have lr : (f p).val=(f i).val :=
    (touching p (by simpa only [return_i] using (inner p).2)).trans (touching i (inner i).1).symm
  have atp : v p∈(f i).val := lr ▸ (inner p).1
  exact ⟨f i,atp,(inner i).1,(inner i).2⟩

/-- The two angular supports meeting at the missing spoke cannot share
their outside owner. Their two original inner triangles must be the same
ear. A common outside owner would complete a four-clique on its vertices. -/
theorem missing_changes_owner (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (eight : C.cycle.length=8) (full : originalBlock A.root=interiorSites D.center)
    (total : (DiskCovering.N26.Lower.Residual.Star.SevenEar.central A).card=8) (seven : (neighbors D.center A.root.val).card=7)
    (i : Fin C.cycle.length) (missing : nearFlag C A.root.val i=false) :
    ownerLabel C ((finRotate _).symm i)≠ownerLabel C i := by
  intro same
  let v := C.cycle.vertex
  let r := finRotate C.cycle.length
  let p := r.symm i
  let o := D.boundary.owner (ownerLabel C i)
  let g := fun j => (C.support j).outside
  obtain ⟨f,atp,atI,atN⟩ := missing_face C A total full seven i missing
  have outer (j : Fin C.cycle.length) : v j∈(g j).val ∧ v (r j)∈(g j).val ∧
      D.boundary.owner (ownerLabel C j)∈(g j).val := by
    change _∈(C.support j).outside.val ∧ _∈(C.support j).outside.val ∧ _∈(C.support j).outside.val
    rw [(C.support j).outside_eq]
    simp [v,r,ownerLabel]
  have interior (j : Fin C.cycle.length) : v j∈interiorSites D.center :=
    (Finset.filter_subset _ _) (cycle_shell D C j)
  have own : o∈D.boundaryOwners := (D.owner_iff _).mpr ⟨ownerLabel C i,rfl⟩
  have ne (j : Fin C.cycle.length) : v j≠o := fun h => (mem_interiorSites.mp (interior j)) (h.symm ▸ own)
  have op : o∈(g p).val := by
    change D.boundary.owner (ownerLabel C i)∈(g p).val
    have eq : ownerLabel C p=ownerLabel C i := same
    exact eq ▸ (outer p).2.2
  obtain ⟨before,after,apart⟩ := different eight i
  have e {F : D.Face} {a b : Fin D.m} (h : a≠b) (ha : a∈F.val) (hb : b∈F.val) :=
    Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover F h ha hb
  exact Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    (e (C.cycle.vertex_injective.ne before) atp atI)
    (e (C.cycle.vertex_injective.ne apart) atp atN)
    (e (ne p) (outer p).1 op)
    (e (C.cycle.vertex_injective.ne after) atI atN)
    (e (ne i) (outer i).1 (outer i).2.2)
    (e (ne (r i)) (outer i).2.1 (outer i).2.2)

def meets_missing {k : ℕ} (near marked : Fin k → Bool) : Prop :=
  ∃ i,marked ((finRotate k).symm i)=true ∧ marked i=true ∧
    (near ((finRotate k).symm i)=false ∨ near i=false ∨ near (finRotate k i)=false)

private theorem discrete {k : ℕ} (h : k=8) (a b : Fin k → Bool)
    (ha : count a=7) (hb : count b=2) (no : ¬SevenData.target a b) : meets_missing a b := by
  subst k
  have all : ∀ a b : Fin 8 → Bool,count a=7 → count b=2 → ¬SevenData.target a b → meets_missing a b := by
    unfold meets_missing
    native_decide
  exact all a b ha hb no

/-- A repeated support must run along two consecutive actual edges, meet
at a deep neighbor, and have the sole missing deep spoke at one end. -/
theorem repeated_meets_ear (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (h7 : (neighbors D.center z).card=7) (seven : (used (ownerLabel C)).card=7) :
    ∃ (o : Fin D.B) (i : Fin C.cycle.length),multiplicity (ownerLabel C) o=2 ∧
      ownerLabel C ((finRotate _).symm i)=o ∧ ownerLabel C i=o ∧ nearFlag C z i=true ∧
      (nearFlag C z ((finRotate _).symm i)=false ∨ nearFlag C z (finRotate _ i)=false) := by
  have eight := ((shell_cases C hm).2.2.2 hb).1
  obtain ⟨m,bind,_,_,_⟩ := seventeen_deep_mask D le_rfl C z eight hz shell
  have card : m.card=7 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at h7; exact h7
  have near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ m)
  obtain ⟨o,m2,m1⟩ := select_owner C eight seven
  let n := nearFlag C z
  let b := flag C o
  have cn : count n=7 := by
    have eq : Finset.univ.filter (fun j => n j=true)=m := by
      ext j; simp [n,nearFlag,←bind,Finset.mem_image,C.cycle.vertex_injective.eq_iff]
    rw [count,eq,card]
  have cb : count b=2 := by simpa only [count,b,flag,decide_eq_true_eq,multiplicity,fiber] using m2
  have no : ¬SevenData.target n b := by
    intro yes
    have hX : length (scaledSite D.center z)≤(E:ℝ) :=
      (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
    obtain ⟨j,hx,gap⟩ := SevenData.select eight n b cn cb yes (length_nonneg _) hX
    exact table_contradiction C hb hz shell near seven o m2 m1 (SevenData.row j) (SevenData.accept j) hx gap
  obtain ⟨i,bp,bi,far⟩ := discrete eight n b cn cb no
  have op : ownerLabel C ((finRotate _).symm i)=o := of_decide_eq_true bp
  have oi : ownerLabel C i=o := of_decide_eq_true bi
  have root : A.root.val=z := by
    have h : A.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    rwa [hz,Finset.mem_singleton] at h
  obtain ⟨_,_,total⟩ := seventeen_frame_size D le_rfl A C hm hb
  have center : n i=true := by
    cases h : n i with
    | true => rfl
    | false =>
      have bad := missing_changes_owner C A eight (Classification.ActualCentral.full_at_seventeen D A hb hm) total
        (root.symm ▸ h7) i (root.symm ▸ h)
      exact (bad (op.trans oi.symm)).elim
  exact ⟨o,i,m2,op,oi,center,far.elim Or.inl (fun h => h.elim (fun f => by simp [center] at f) Or.inr)⟩

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
