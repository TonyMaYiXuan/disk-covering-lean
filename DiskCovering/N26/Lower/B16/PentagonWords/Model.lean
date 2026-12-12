module

public import DiskCovering.N26.Lower.B16.UncappedWords.Catalog
public import DiskCovering.N26.Lower.B16.Ring.PentagonFaces

@[expose] public section

namespace DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Ring.Residual.B16Ring Ring.Residual.B16Ring.PentagonBudget Uniform.Residual.B16Uniform.Census Exact.Certificate.CompactStream
open scoped BigOperators

structure Layout where
  v : Fin 7 → Center
  apex : Fin 5 → Center
  net : List (Finset Center)

def Layout.face (L : Layout) : Fin 12 → Finset Center := fun j =>
  Fin.addCases (motive := fun _ => Finset Center)
    (fun i : Fin 7 => vertices L.v (tri i))
    (fun i : Fin 5 => {L.apex i,L.v (outerSite i),L.v (outerSite (finRotate 5 i))}) j

def Layout.check (L : Layout) (fs : List (Finset Center)) : Bool :=
  L.net.all (fun f => decide (f∈fs)) && decide (L.net.length=34 ∧ L.net.Nodup ∧
    Function.Injective L.v ∧ Function.Injective L.face ∧ ∀ i : Fin 12,
    (L.face i).card=3 ∧ L.face i∈L.net ∧ ∃a b : Center,a≠b ∧ 16≤a.val ∧ 16≤b.val ∧
      a∈L.face i ∧ b∈L.face i)

def layout (verts : List Center) (ends : List Center) (faces : List (Center × Center × Center)) : Layout :=
  ⟨fun i => verts.getD i.val 0,fun i => ends.getD i.val 0,faces.map (fun t => {t.1,t.2.1,t.2.2})⟩

def charts (w : List Nat) (specs : List (Nat × Layout)) : Bool :=
  specs.all (fun s => s.2.check (UncappedWords.Residual.B16UncappedWords.model w s.1))

private theorem site_cases (v : Center) :
    (∃i : Anchor,v=modCenter i.val) ∨ ∃j : Label,v=centerLabel j := by
  by_cases h : v.val<16
  · exact Or.inl ⟨⟨v.val,h⟩,Fin.ext (Nat.mod_eq_of_lt v.isLt).symm⟩
  · exact Or.inr ⟨⟨v.val-16,by omega⟩,Fin.ext (by change v.val=16+(v.val-16); omega)⟩

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)

include s8 ten

private theorem inner_not_owner (a : Center) (high : 16≤a.val) :
    label D A hb cut a∉unitBoundaryCells D.center := by
  obtain ⟨_,onto,_⟩ := eight_faces_complete D A hb cut s8 ten
  rcases site_cases a with ⟨i,rfl⟩|⟨j,rfl⟩
  · have e : (modCenter i.val).val=i.val := Nat.mod_eq_of_lt (by omega)
    rw [e] at high; omega
  · have inside : (label D A hb cut ∘ centerLabel) j∈originalBlock A.root :=
      onto ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact mem_interiorSites.mp (originalBlock_subset A.root inside)

private theorem label_injective : Function.Injective (label D A hb cut) := by
  obtain ⟨inj,_,_⟩ := eight_faces_complete D A hb cut s8 ten
  have disj (i : Anchor) (j : Label) : label D A hb cut (modCenter i.val)≠label D A hb cut (centerLabel j) := by
    intro eq
    have out := D.boundary.owner_boundary (Uniform.Residual.B16Uniform.Census.arcOf D hb (firstOwner (D:=D) A cut) i)
    rw [←lab_outer D A hb cut i,eq] at out
    exact inner_not_owner D A hb cut s8 ten _ (by change 16≤16+j.val; omega) out
  intro a b eq
  rcases site_cases a with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases site_cases b with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [lab_outer,D.boundary.owner_injective.eq_iff,Equiv.apply_eq_iff_eq] at eq
    rw [eq]
  · exact (disj i j eq).elim
  · exact (disj j i eq.symm).elim
  · exact congrArg centerLabel (inj eq)

theorem labelled_patch {fs : List (Finset Center)} (full : originalBlock A.root=interiorSites D.center)
    (cap : R≤workingUpper) (T : RealizationOf D fs) (binding : T.label=label D A hb cut)
    (L : Layout) (ok : L.check fs=true) : False := by
  obtain ⟨net,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,vInj,unique,pass⟩ := of_decide_eq_true ok
  let toSite := label D A hb cut
  have inj : Function.Injective toSite := label_injective D A hb cut s8 ten
  have names (i : Fin 12) : ∃F : D.Face,F.val=(L.face i).image toSite := by
    obtain ⟨F,belongs⟩ := T.faces (L.face i) (of_decide_eq_true (List.all_eq_true.mp net _ (pass i).2.1))
    have inc : (L.face i).image toSite⊆F.val := by
      rintro _ h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      simpa only [binding,toSite] using belongs x hx
    exact ⟨F,(Finset.eq_of_subset_of_card_le inc (by
      rw [Finset.card_image_of_injective _ inj,(pass i).1,F.card])).symm⟩
  choose F shape using names
  have J : Function.Injective F := by
    intro i j eq
    exact unique ((Finset.image_injective inj) ((shape i).symm.trans ((congrArg Subtype.val eq).trans (shape j))))
  have pool (i : Fin 12) : F i∈DiskCovering.N26.Lower.Residual.Star.pool A := by
    obtain ⟨a,b,ab,ta,tb,ha,hb'⟩ := (pass i).2.2
    apply DiskCovering.N26.Lower.Residual.Star.pool_contains_two A full (a:=toSite a) (b:=toSite b)
    · rw [shape]; exact Finset.mem_image_of_mem _ ha
    · rw [shape]; exact Finset.mem_image_of_mem _ hb'
    · exact inj.ne ab
    · exact inner_not_owner D A hb cut s8 ten a ta
    · exact inner_not_owner D A hb cut s8 ten b tb
  let P : Patch D A := {
    v := toSite ∘ L.v
    injective := inj.comp vInj
    face := F
    distinct := J
    inPool := pool
    apex := toSite ∘ L.apex
    core := fun i => by
      rw [shape]
      simp [Layout.face,vertices]
    opposite := fun i => by
      rw [shape]
      simp [Layout.face] }
  exact P.excludes cap hb ten full

theorem patch_contradiction (full : originalBlock A.root=interiorSites D.center)
    (uncap : IsEmpty (OwnerFace D.center)) (cap : R≤workingUpper)
    (L : Layout) (ok : L.check (UncappedWords.Residual.B16UncappedWords.model (word D A hb cut) (centralCode D A hb cut))=true) : False := by
  let fs := UncappedWords.Residual.B16UncappedWords.model (word D A hb cut) (centralCode D A hb cut)
  have fsOK : ∀f∈fs,f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++fanFaces D A hb full cut := by
    intro f mem
    rcases List.mem_append.mp mem with core|outer
    · exact List.mem_append_left _ (by simpa only [pins_eq] using core)
    · exact List.mem_append_right _ (ordinary_real D A hb full uncap cut f outer)
  obtain ⟨T,binding⟩ := labelled_full_faces D A hb full cut (by omega) fsOK
  exact labelled_patch D A hb cut s8 ten full cap T binding L ok

end
end DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords

namespace DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Ring.Residual.B16Ring UncappedWords.Residual.B16UncappedWords Exact.Certificate.CompactStream

structure Slice where
  word : List Nat
  hard : List Nat
  marks : List (Nat × Layout)
  code : Payload

def Slice.normalCodes (s : Slice) :=
  absoluteCodes.filter (fun c => !(s.hard++s.marks.map Prod.fst).contains c)

def Slice.check (s : Slice) :=
  match readProgram s.code with
  | none => false
  | some g => (g.word==s.word) && UncappedWords.Residual.B16UncappedWords.Program.valid s.normalCodes g && charts s.word s.marks

set_option maxHeartbeats 800000 in
theorem Slice.sound {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) (s : Slice) (pass : s.check=true) (matchWord : s.word=Ring.Residual.B16Ring.word D A hb cut) :
    centralCode D A hb cut∈s.hard := by
  let c := centralCode D A hb cut
  cases h : readProgram s.code with
  | none => simp [Slice.check,h] at pass
  | some g =>
    have bind : ((g.word==s.word) && UncappedWords.Residual.B16UncappedWords.Program.valid s.normalCodes g && charts s.word s.marks)=true := by
      simpa only [Slice.check,h] using pass
    obtain ⟨left,priced⟩ := Bool.and_eq_true_iff.mp bind
    obtain ⟨name,tree⟩ := Bool.and_eq_true_iff.mp left
    have each : (s.marks.all fun r => r.2.check (UncappedWords.Residual.B16UncappedWords.model s.word r.1))=true := priced
    by_contra missing
    have avoid : c∉s.marks.map Prod.fst := by
      intro yes
      obtain ⟨⟨code,L⟩,mem,eq⟩ := List.mem_map.mp yes
      have paid : L.check (UncappedWords.Residual.B16UncappedWords.model s.word code)=true :=
        List.all_eq_true.mp each (code,L) mem
      change code=centralCode D A hb cut at eq
      have modelEq := congrArg₂ UncappedWords.Residual.B16UncappedWords.model matchWord eq
      exact patch_contradiction D A hb cut s8 ten full uncap cap L (modelEq ▸ paid)
    have actual : c∈absoluteCodes := in_domain (eight_shape_at D A hb cut s8 ten full)
    have live : c∈s.normalCodes := List.mem_filter.mpr ⟨actual,by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_of_not_eq_true
      intro hit
      exact (List.mem_append.mp (List.contains_iff_mem.mp hit)).elim missing avoid⟩
    exact UncappedWords.Residual.B16UncappedWords.sound D A hb cut s8 ten full uncap cap g
      ((beq_iff_eq.mp name).trans matchWord) s.normalCodes live tree

end DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
