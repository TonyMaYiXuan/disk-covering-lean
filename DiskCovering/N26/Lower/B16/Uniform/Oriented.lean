module

public import DiskCovering.N26.Lower.B16.Uniform.PhysicalCensus
meta import DiskCovering.N26.Lower.B16.Uniform.PhysicalCensus

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchEuler
open scoped Classical BigOperators

def add16 (v : Label) : Center := ⟨16+v.val,by omega⟩
def outer (v : Center) : Anchor := ⟨v.val%16,by omega⟩
def inner (v : Center) : Label := ⟨(v.val-16)%10,by omega⟩

def backPin (k : Fin 8) (i : Anchor) : Anchor := ⟨(i.val+16-2*k.val)%16,by omega⟩
def forwardPin (k : Fin 8) (i : Anchor) : Anchor := ⟨(i.val+2*k.val)%16,by omega⟩

def backSite (g : Action) (v : Center) : Center :=
  if v.val<16 then modCenter (backPin g.shift (outer v)).val
  else if v.val<24 then modCenter (16+(v.val-16+8-g.shift.val)%8)
  else if g.swap then modCenter (49-v.val) else v

def moveMask (k : Fin 8) (m : Nat) :=
  ((List.range 8).filter (fun j => m.testBit j)).foldl (fun b i => b ||| 2^((i+k.val)%8)) 0

theorem finitePins : ∀ (k : Fin 8) (i : Anchor),
    backPin k (forwardPin k i)=i ∧ forwardPin k (backPin k i)=i ∧
    backPin k (finRotate 16 i)=finRotate 16 (backPin k i) ∧
    backSite ⟨k,false,false⟩ (modCenter i.val)=modCenter (backPin k i).val ∧
    backSite ⟨k,false,true⟩ (modCenter i.val)=modCenter (backPin k i).val := by native_decide

private theorem finiteFaces : ∀ (k : Fin 8) (b : Bool), ∀ v : Label,
    backSite ⟨k,false,b⟩ (add16 (perm ⟨k,false,b⟩ v))=add16 v := by native_decide

private theorem mixed_table : ∀ (k : Fin 8) (b : Bool) (m : Fin 256),
    (mixed (moveMask k m.val)).all (fun f => decide (f.image (backSite ⟨k,false,b⟩)∈mixed m.val))=true ∧
    moveMask k m.val∈admissible := by native_decide

private theorem mixed_symmetry (k : Fin 8) (b : Bool) (m : Fin 256) :
    (∀ f∈mixed (moveMask k m.val), f.image (backSite ⟨k,false,b⟩)∈mixed m.val) ∧
    (m.val∈admissible → moveMask k m.val∈admissible) := by
  have tab := mixed_table k b m
  exact ⟨fun f hf => of_decide_eq_true (List.all_eq_true.mp tab.1 f hf),fun _ => tab.2⟩

private theorem mixed_small : ∀ m : Fin 256, (mixed m.val).all (fun s =>
    decide (∀v : Center,v∈s → v.val<24))=true := by native_decide

private theorem central_binding : centralLabels.zipIdx =
    List.ofFn (fun i : Face => ((triple i).image add16,i.val)) := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)

def pinEquiv (k : Fin 8) : Anchor ≃ Anchor :=
  ⟨backPin k,forwardPin k,fun i => (finitePins k i).2.1,fun i => (finitePins k i).1⟩

/-- Direct geometric data of the uniform outer annulus before any central
    type, price row, or proposed candidate map has been selected. -/
structure Annulus (s8 : A.rim.size=8) where
  arc : Anchor ≃ Fin D.B
  forward : ∀ i, arc (finRotate 16 i)=D.boundary.next (arc i)
  mask : Fin 256
  original : ∀ f∈mixed mask.val, ∃ t : D.Face, ∀ v∈f,
    (if v.val<16 then D.boundary.owner (arc (outer v))
    else A.rim.vertex (Fin.cast s8.symm ⟨(v.val-16)%8,by omega⟩))∈t.val

variable {A}
private def labelOf {s8 : A.rim.size=8} (B : Annulus A s8) (l : Label → Fin D.m)
    (v : Center) : Fin D.m :=
  if v.val<16 then D.boundary.owner (B.arc (outer v)) else l (inner v)

private theorem original_mixed {s8 : A.rim.size=8} (B : Annulus A s8) (l : Label → Fin D.m)
    (ord : ∀ i, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i)) (f : Finset Center) (hf : f∈mixed B.mask.val) :
    ∃ t : D.Face, ∀v∈f,labelOf B l v∈t.val := by
  have bound : ∀v : Center,v∈f → v.val<24 := of_decide_eq_true (List.all_eq_true.mp (mixed_small B.mask) f hf)
  obtain ⟨t,ht⟩ := B.original f hf
  refine ⟨t,fun v hv => ?_⟩
  have hh := ht v hv
  by_cases own : v.val<16
  · simpa [labelOf,own] using hh
  have small := bound v hv
  have eq : inner v = innerIndex (⟨(v.val-16)%8,by omega⟩ : Fin 8) := by
    apply Fin.ext; simp [inner,innerIndex,Nat.mod_eq_of_lt (show v.val-16<8 by omega),
      Nat.mod_eq_of_lt (show v.val-16<10 by omega)]
  simpa [labelOf,own,eq,ord] using hh

/-- Any positive ordering of the physical shell is accepted. The finite
    search chooses a rotation and possibly interchanges the two deep sites. -/
theorem of_annulus {s8 : A.rim.size=8} (B : Annulus A s8)
    (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (upper : R≤workingUpper) : Nonempty (CandidateMap D) := by
  obtain ⟨l,g,il,hl,ho,hr,hc,hf⟩ := actual_orbit A hm hb ten s8
  rcases g with ⟨k,rev,b⟩
  change rev=false at hr
  subst rev
  let g : Action := ⟨k,false,b⟩
  let c := encoded g (realFaces (A:=A) l)
  let m := moveMask k B.mask.val
  let actual := labelOf B l
  let p := (pinEquiv k).trans B.arc
  have outerEq (j : Anchor) : backSite g (modCenter j.val)=modCenter (backPin k j).val := by
    cases b
    · exact (finitePins _ _).2.2.2.1
    · exact (finitePins _ _).2.2.2.2
  have source (x : Finset Center) (hx : x∈parent c m) :
      ∃ t : D.Face, ∀v∈x,actual (backSite g v)∈t.val := by
    rw [parent,central_binding] at hx
    rcases List.mem_append.mp hx with central|outside
    · obtain ⟨z,hz,hx⟩ := List.mem_filterMap.mp central
      obtain ⟨f,ef⟩ := List.mem_ofFn.mp hz
      subst z
      have bit : c.testBit f.val=true := by cases h : c.testBit f.val <;> simp [h] at hx ⊢
      have eq : (triple f).image add16=x := by simpa [bit] using hx
      obtain ⟨j,sourceFace,same⟩ := (hf f).mp bit
      let t : D.Face := ⟨(triple j).image l,(Finset.mem_filter.mp sourceFace).1⟩
      refine ⟨t,fun v hv => ?_⟩
      rw [←eq,same] at hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      rw [finiteFaces]
      have real : inner (add16 a)=a := by apply Fin.ext; simp [inner,add16,Nat.mod_eq_of_lt a.isLt]
      change labelOf B l (add16 a)∈(triple j).image l
      simp [labelOf,add16,inner,Nat.mod_eq_of_lt a.isLt,Finset.mem_image_of_mem l ha]
    · have hmixed := (mixed_symmetry k b B.mask).1 x outside
      obtain ⟨t,ht⟩ := original_mixed B l ho _ hmixed
      exact ⟨t,fun v hv => ht _ (Finset.mem_image_of_mem _ hv)⟩
  let T : Realization D c m := {
    arc := p
    forward := fun i => by
      change B.arc (backPin k (finRotate 16 i))=D.boundary.next (B.arc (backPin k i))
      rw [(finitePins k i).2.2.1,B.forward]
    label := actual ∘ backSite g
    outer := fun i => by
      change labelOf B l (backSite g (modCenter i.val))=D.boundary.owner (B.arc (backPin k i))
      rw [outerEq]
      simp [labelOf,modCenter,outer,Nat.mod_eq_of_lt (backPin k i).isLt,
        Nat.mod_eq_of_lt (show (backPin k i).val<26 by omega)]
    faces := source }
  exact uniform_forces_candidate T upper hc ((mixed_symmetry k b B.mask).2 (List.mem_range.mpr B.mask.isLt))

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
