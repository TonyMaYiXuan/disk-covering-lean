module

public import DiskCovering.N26.Lower.B16.Uniform.Oriented
meta import DiskCovering.N26.Lower.B16.Uniform.Oriented

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators

def onlyCommon : List (Finset Center) := (mixed 0).filter (fun f => decide (f∈mixed 255))
def minimalFaces (c : Nat) : List (Finset Center) :=
  (centralLabels.zipIdx.filterMap fun (f,i) => if c.testBit i then some f else none) ++ onlyCommon

/-- The two central types and their positive-order mirror images on which the
eight genuine common outside faces alone leave a geometric possibility. -/
def unresolvedCore : List Nat := coreOptions.filter fun c =>
  !((pricedAt c).any fun g => g.usesOnly (minimalFaces c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unresolved_count : unresolvedCore.length=4 := by native_decide

theorem weak_excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {c : Nat}
    (T : RealizationOf D (minimalFaces c)) (cap : R≤workingUpper) (hc : c∈coreOptions) :
    c∈unresolvedCore := by
  by_contra h
  have hit : (pricedAt c).any (fun g => g.usesOnly (minimalFaces c))=true := by
    by_contra! bad
    exact h (List.mem_filter.mpr ⟨hc,by simp [bad]⟩)
  obtain ⟨g,_,ok⟩ := List.any_eq_true.mp hit
  exact g.excludesOnly T cap ok

private theorem common_faces : onlyCommon=(List.finRange 8).map (fun i =>
    Classification.Uniform.triple (2*i.val) (16+(i.val+7)%8) (16+i.val)) := by native_decide

private theorem common_symmetry : ∀ (k : Fin 8) (b : Bool), onlyCommon.all (fun f =>
    decide (f.image (backSite ⟨k,false,b⟩)∈onlyCommon))=true := by native_decide

noncomputable section
open Classification.ActualCentral
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {A : Frame D.center D.rho D.boundary}

private theorem bind_central : centralLabels.zipIdx =
    List.ofFn (fun i : Face => ((triple i).image add16,i.val)) := by native_decide

/-- Every physical uniform ordering of the eight actual shell support owners
reduces the central census to four labelled codes, prior to checking any
caps or reconstructing any advancing face. -/
theorem actual_common (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (s8 : A.rim.size=8)
    (arc : Anchor ≃ Fin D.B) (next : ∀i,arc (finRotate 16 i)=D.boundary.next (arc i))
    (support : ∀ i : Fin 8, A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s8.symm i))=
      arc ⟨2*i.val,by omega⟩) (cap : R≤workingUpper) :
    ∃ (l : Label → Fin D.m) (g : Action), Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      (∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i)) ∧
      g.reverse=false ∧ encoded g (realFaces (A:=A) l)∈unresolvedCore := by
  obtain ⟨l,g,il,hl,ho,rev,hc,hf⟩ := actual_orbit A hm hb ten s8
  rcases g with ⟨k,r,b⟩
  change r=false at rev
  subst r
  let g : Action := ⟨k,false,b⟩
  let c := encoded g (realFaces (A:=A) l)
  let actual := fun v : Center => if v.val<16 then D.boundary.owner (arc (outer v)) else l (inner v)
  have outerAt (i : Anchor) : actual (modCenter i.val)=D.boundary.owner (arc i) := by
    simp [actual,modCenter,outer,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (show i.val<26 by omega)]
  have innerAt (i : Label) : actual (add16 i)=l i := by
    simp [actual,add16,inner,Nat.mod_eq_of_lt i.isLt]
  have commonAt (f : Finset Center) (h : f∈onlyCommon) : ∃ t : D.Face,∀v∈f,actual v∈t.val := by
    rw [common_faces] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    let j := Fin.cast s8.symm i
    let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim j
    have perm : p=Fin.cast s8.symm (⟨(i.val+7)%8,by omega⟩ : Fin 8) := by
      apply (finRotate A.rim.size).injective
      rw [show finRotate A.rim.size p=j from (finRotate _).apply_symm_apply j]
      apply Fin.ext
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,j,s8]
      omega
    have first := (A.supportOwner_eq p).symm.trans (congrArg D.boundary.owner (support i))
    have step : finRotate A.rim.size p=j := (finRotate _).apply_symm_apply j
    have outerI : modCenter (2*i.val)=modCenter (⟨2*i.val,by omega⟩ : Anchor).val := rfl
    have shellI (z : Fin 8) : modCenter (16+z.val)=add16 (innerIndex z) := by
      apply Fin.ext; simp [modCenter,add16,innerIndex,Nat.mod_eq_of_lt (show 16+z.val<26 by omega)]
    refine ⟨A.rim.outsideFace p,?_⟩
    intro v hv
    simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
    rw [A.rim.outside_vertices,step,first]
    rcases hv with rfl|rfl|rfl
    · rw [outerI,outerAt]; simp
    · rw [shellI (⟨(i.val+7)%8,by omega⟩ : Fin 8),innerAt,ho,←perm]; simp
    · rw [shellI i,innerAt,ho]; simp [j]
  have read (f : Finset Center) (h : f∈minimalFaces c) :
      ∃ t : D.Face,∀v∈f,actual (backSite g v)∈t.val := by
    rw [minimalFaces,bind_central] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hz
      subst z
      cases hbit : c.testBit i.val with
      | false => simp [hbit] at he
      | true =>
        have eq : (triple i).image add16=f := by simpa [hbit] using he
        obtain ⟨a,src,id⟩ := (hf i).mp hbit
        refine ⟨⟨(triple a).image l,(Finset.mem_filter.mp src).1⟩,?_⟩
        intro v hv
        rw [←eq,id] at hv
        obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb'
        have inv : ∀ (j : Fin 8) (w : Bool) (d : Label),
            backSite ⟨j,false,w⟩ (add16 (perm ⟨j,false,w⟩ d))=add16 d := by native_decide
        rw [inv,innerAt]
        exact Finset.mem_image_of_mem l hd
    · obtain ⟨t,ht⟩ := commonAt _ (of_decide_eq_true (List.all_eq_true.mp (common_symmetry k b) f h))
      exact ⟨t,fun v hv => ht _ (Finset.mem_image_of_mem _ hv)⟩
  have pins : ∀(k : Fin 8)(i : Anchor)(b : Bool),
      backPin k (finRotate 16 i)=finRotate 16 (backPin k i) ∧
      backSite ⟨k,false,b⟩ (modCenter i.val)=modCenter (backPin k i).val := by native_decide
  let T : RealizationOf D (minimalFaces c) := {
    arc := (pinEquiv k).trans arc
    forward := fun i => by change arc (backPin k (finRotate 16 i))=D.boundary.next (arc (backPin k i)); rw [(pins k i b).1,next]
    label := actual ∘ backSite g
    outer := fun i => by change actual (backSite g (modCenter i.val))=_; rw [(pins k i b).2,outerAt]; rfl
    faces := read }
  exact ⟨l,g,il,hl,ho,rfl,weak_excludes T cap hc⟩

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
