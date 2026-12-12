module

public import DiskCovering.N30.Lower.B17.Base16.Geometry223
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open B15.PositiveCells DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable {R : Ring D a x} {s : Fin R.K} (f : Fan R s)

def readIndex {k : ℕ} (rev : Bool) (i : Fin k) := if rev then i else i.rev
def readSite (rev : Bool) (i : Fin f.length) := f.vertex (readIndex rev i)
def readFace (rev : Bool) (i : Fin (f.length-1)) := f.face (readIndex rev i)

theorem readIndex_bijective {k : ℕ} (rev : Bool) : Function.Bijective (@readIndex k rev) := by
  cases rev
  · exact ⟨Fin.rev_injective, fun i => ⟨i.rev,Fin.rev_rev i⟩⟩
  · exact Function.bijective_id

theorem readSite_injective (rev : Bool) : Function.Injective (readSite f rev) :=
  f.vertex.injective.comp (readIndex_bijective rev).injective

theorem readFace_injective (rev : Bool) : Function.Injective (readFace f rev) :=
  f.face.injective.comp (readIndex_bijective rev).injective

theorem readFace_inner (rev : Bool) (i : Fin (f.length-1)) :
    readFace f rev i ∈ LongCells.SixPlain.Strips.Eleven.innerStar R s := by
  apply Finset.mem_sdiff.mpr
  refine ⟨(mem_star _ _).mpr ?_,f.face_allowed _⟩
  change R.shell s ∈ (f.face _).val
  rw [f.face_vertices]
  simp

theorem readFaces_exact (rev : Bool) :
    (List.ofFn (readFace f rev)).toFinset = LongCells.SixPlain.Strips.Eleven.innerStar R s := by
  ext e
  constructor
  · intro seen
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp seen)
    exact readFace_inner f rev i
  · intro seen
    obtain ⟨star,inside⟩ := Finset.mem_sdiff.mp seen
    obtain ⟨j,eq⟩ := f.face_complete e inside ((mem_star _ _).mp star)
    obtain ⟨i,hi⟩ := (readIndex_bijective rev).surjective j
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, by rw [readFace,hi,eq]⟩)

theorem readFaces_distinct (rev : Bool) : (List.ofFn (readFace f rev)).Nodup :=
  List.nodup_ofFn_ofInjective (readFace_injective f rev)

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Vertices are read from the preceding word slot to the following slot in
both rotations. Each consecutive pair names its own original directed face. -/
theorem read_marks {a : Fin (((Classification.MinimumStress.original M).val).B)} {x : Fin (((Classification.MinimumStress.original M).val).m)} (R : Ring (Classification.MinimumStress.original M).val a x) (s : Fin R.K) (f : Fan R s)
    (rev : Bool) (i : Fin (f.length-1)) :
    Mark (Classification.MinimumStress.original M).val rev (readFace f rev i)
      (readSite f rev ⟨i.val,by have := i.isLt; omega⟩) (R.shell s)
      (readSite f rev ⟨i.val+1,by have := i.isLt; omega⟩) := by
  cases rev
  · let j := i.rev
    obtain ⟨marks,_⟩ := face_marks M R s f j
    have ii := i.isLt
    have jj := j.isLt
    have l : (⟨i.val,by omega⟩ : Fin f.length).rev =
        ⟨j.val+1,by omega⟩ := by apply Fin.ext; dsimp [j,Fin.rev]; omega
    have r : (⟨i.val+1,by omega⟩ : Fin f.length).rev =
        ⟨j.val,by omega⟩ := by apply Fin.ext; dsimp [j,Fin.rev]; omega
    simpa only [readFace,readSite,readIndex,Bool.false_eq_true,ite_false,l,r] using marks
  · simpa only [readFace,readSite,readIndex,ite_true] using (face_marks M R s f i).2

/-- The endpoint labels are integers in the very same rotated eleven-letter
word that indexes the matrix. In particular the wrap around slot zero and
the reverse tour use the same shell witnesses as an interior slot. -/
theorem read_endpoints (rev : Bool) {j : ℕ} (hj : j < 11) (hk : R.K = 11)
    (hs : LongCells.SixPlain.Strips.Whole.index R rev j = s) :
    readSite f rev ⟨0,by have := f.length_ge_two; omega⟩ =
        R.shell (LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j)) ∧
    readSite f rev ⟨f.length-1,by have := f.length_ge_two; omega⟩ =
        R.shell (LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j)) := by
  have minL := f.length_ge_two
  have wrap : LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j+1) = s := by
    rw [← hs,← LongCells.SixPlain.Strips.Whole.cycleIndex R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j+1)]
    congr 1
    rw [hk]
    dsimp only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.before]
    omega
  have last : LongCells.SixPlain.Strips.Whole.index R rev (j+1) = LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) := by
    rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.after,← hk,LongCells.SixPlain.Strips.Whole.cycleIndex]
  have prev := LongCells.SixPlain.Strips.Whole.iterates R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j)
  have next := LongCells.SixPlain.Strips.Whole.iterates R rev j
  rw [wrap] at prev
  rw [hs,last] at next
  cases rev
  · change s = following R (LongCells.SixPlain.Strips.Whole.index R false (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j)) at prev
    change LongCells.SixPlain.Strips.Whole.index R false (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) = following R s at next
    have p : previous R s = LongCells.SixPlain.Strips.Whole.index R false (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) := by
      change (finRotate R.K).symm s = _
      exact (finRotate R.K).symm_apply_eq.mpr prev
    have lo : (⟨0,by omega⟩ : Fin f.length).rev = ⟨f.length-1,by omega⟩ := by rfl
    have hi : (⟨f.length-1,by omega⟩ : Fin f.length).rev = ⟨0,by omega⟩ := by
      apply Fin.ext
      dsimp [Fin.rev]
      omega
    exact ⟨by simp only [readSite,readIndex,Bool.false_eq_true,ite_false,lo,f.last_eq,p],
      by simp only [readSite,readIndex,Bool.false_eq_true,ite_false,hi,f.first_eq,next]⟩
  · change following R s = LongCells.SixPlain.Strips.Whole.index R true (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) at prev
    change following R (LongCells.SixPlain.Strips.Whole.index R true (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j)) = s at next
    have q : previous R s = LongCells.SixPlain.Strips.Whole.index R true (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) := by
      change (finRotate R.K).symm s = _
      exact (finRotate R.K).symm_apply_eq.mpr next.symm
    exact ⟨f.first_eq.trans (congrArg R.shell prev), f.last_eq.trans (congrArg R.shell q)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open B15.PositiveCells.ShellFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m : ℕ} [NeZero m] (hk : P.size=m)

structure Canonical (i : Fin m) where
  a : Fin M.diagram.B
  k : ℕ
  C : Cut D a (path D a k)
  sizes : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m
  small : 0<k ∧ k+10≤M.diagram.B
  start : C.p=vertex M P hk i 0
  finish : C.s=vertex M P hk i 3
  inside : insideSites D C={vertex M P hk i 1,vertex M P hk i 2}
  core : ∀ f : M.diagram.Face,C.p∈f.val → C.s∈f.val → f.val⊆M.diagram.interiorSites
  singles : ∀ f∈capFaces D C,(f.val∩M.diagram.interiorSites).card=1 →
    vertex M P hk i 1∈f.val ∨ vertex M P hk i 2∈f.val

include T in
/-- Cut exactly between the two physical rim supports. Its SOO triangles
have only the two intermediate receivers, also across the numbering origin. -/
theorem canonical (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i : Fin m) (chord : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk i) :
    Nonempty (Canonical M P hk i) := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let q:=fun d : Fin m=>(i+d).cast hk.symm
  let v:=vertex M P hk i
  let B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  let zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  let count:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full
  let first:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P
  have turn (j : Fin P.size) : path D (first j) (count j)=index M P j := by
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P T.full T.ears_le_one j (width M P T.full j) le_rfl
    dsimp only [first,count,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps]
    simpa only [last_serial] using h.symm
  have next (j : Fin P.size) : first (finRotate P.size j)=index M P j := by
    dsimp only [first,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,previous]
    rw [Equiv.symm_apply_apply]
  have step (d : Fin m) : finRotate P.size (q d)=q (d+1) := by
    apply Fin.ext
    dsimp only [q]
    rw [←add_assoc]
    rcases sz with rfl|rfl|rfl <;> simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have step01 : finRotate P.size (q 0)=q 1 := (step 0).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (0 % m + 1 % m) % m = 1 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have step12 : finRotate P.size (q 1)=q 2 := (step 1).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (1 % m + 1 % m) % m = 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have step23 : finRotate P.size (q 2)=q 3 := (step 2).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (2 % m + 1 % m) % m = 3 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  let a:=first (q 1)
  let k:=count (q 1)+count (q 2)
  have aeq : a=index M P (q 0) := by change first (q 1)=_;rw [←step01];exact next _
  have pivot : path D a (count (q 1))=first (q 2) := (turn _).trans (by rw [←step12,next])
  have endpoint : path D a k=index M P (q 2) := by
    dsimp only [k]
    rw [←path_add M,pivot,turn]
  have leftSupport : M.diagram.boundary.owner a=P.support (q 0) := by rw [aeq];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _
  have rightSupport : M.diagram.boundary.owner (path D a k)=P.support (q 2) := by rw [endpoint];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _
  have xi (j : Fin m) : v j∈Q D := (Finset.mem_filter.mp (site_mem M P hk (i+j))).1
  have left : VoronoiAdjacent M.diagram.center (M.diagram.boundary.owner a) (v 0) := by
    apply Classification.ShortCaps.original_pair D (Classification.ShortCaps.nonowner_ne D (xi 0) a).symm
      (f:=P.outsideFace (q 0))
    · rw [leftSupport,P.outside_vertices];simp
    · rw [P.outside_vertices];simp [v,q,vertex,Separator.SmallSide.site]
  have right : VoronoiAdjacent M.diagram.center (v 3) (M.diagram.boundary.owner (path D a k)) := by
    apply Classification.ShortCaps.original_pair D (Classification.ShortCaps.nonowner_ne D (xi 3) _) (f:=P.outsideFace (q 2))
    · rw [P.outside_vertices,step23];simp [v,q,vertex,Separator.SmallSide.site]
    · rw [rightSupport,P.outside_vertices];simp
  let C : Cut D a (path D a k):=⟨⟨v 0,v 3,left,chord,right⟩,xi 0,xi 3⟩
  have core (f : M.diagram.Face) (l : v 0∈f.val) (r : v 3∈f.val) : f.val⊆Q D := by
    by_contra external
    obtain ⟨t,eq⟩ := exposed M P T.full (edgeOfAdjacent chord)
      (Finset.insert_subset_iff.mpr ⟨xi 0,Finset.singleton_subset_iff.mpr (xi 3)⟩)
      f (Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩) external
    exact DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.chord_off M P hk i sz 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) chord t eq
  have positive : 0<k := by
    by_contra! bad
    have eq : path D a k=a := by rw [show k=0 by omega];rfl
    have right' : VoronoiAdjacent M.diagram.center (v 3) (M.diagram.boundary.owner a) := by simpa only [eq] using right
    obtain ⟨f,h⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points chord right' left
    exact out D a (core f (by rw [h];simp [v]) (by rw [h];simp [v]) (by rw [h];simp))
  have bound : k+10≤M.diagram.B := by
    have x:=B.cap (q 1)
    have y:=B.cap (q 2)
    change count (q 1)≤3 at x
    change count (q 2)≤3 at y
    dsimp only [k];omega
  have small:=two_site_capacity D C hm.le (Or.inl hb) (M.diagram.rho_lt.trans radius_lt_upperRadius) positive bound
  let W : ShellSide D:=⟨a,k,C,site_mem M P hk _,site_mem M P hk _,small,deep_free D C small⟩
  have base : W.base=edgeOfAdjacent chord := Subtype.ext (Finset.pair_comm _ _)
  have inside:= (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.sector_of M P hk i sz T.full 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) chord W base).2
  have fit : ({v 1,v 2}:Finset _)⊆insideSites D C := Finset.insert_subset_iff.mpr
    ⟨(inside 1).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show 0 < 1 % m ∧ 1 % m < 3 % m; rcases sz with rfl|rfl|rfl <;> omega⟩),
      Finset.singleton_subset_iff.mpr ((inside 2).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show 0 < 2 % m ∧ 2 % m < 3 % m; rcases sz with rfl|rfl|rfl <;> omega⟩))⟩
  have size : ({v 1,v 2}:Finset _).card=2 := Finset.card_pair ((vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have names := (Finset.eq_of_subset_of_card_le fit (small.trans_eq size.symm)).symm
  refine ⟨⟨a,k,C,sz,⟨positive,bound⟩,rfl,rfl,names,core,?_⟩⟩
  intro f selected one
  have layerOne : f∈layer D (Q D) 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩
  obtain ⟨e,ident⟩:=T.ledger.actual.2 ⟨f,layerOne⟩
  have atomEq : atom M P T.full e.1 e.2=f := congrArg Subtype.val ident
  let t:=path D (first e.1) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset M P T.full e.1 e.2.val)
  have eqF : Classification.BoundaryFacePrices.face D t=f := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_port M P T.full B zero e.1 e.2).2.trans atomEq
  have arc:=(boundary_face_side D C (by omega) t).mp (eqF.symm ▸ selected)
  obtain ⟨s,hs,st⟩:=Finset.mem_image.mp arc
  have sk : s<k:=Finset.mem_range.mp hs
  have receiver (j : Fin P.size) (u : ℕ) (h : u<count j) :
      P.vertex j∈(Classification.BoundaryFacePrices.face D (path D (first j) u)).val := by
    have finish := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P T.full B zero j (width M P T.full j) le_rfl
    change count j=width M P T.full j at finish
    let l : Fin (width M P T.full j):=⟨u,by omega⟩
    have port := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_port M P T.full B zero j l).2
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P T.full B zero j l.val l.isLt.le] at port
    rw [show Classification.BoundaryFacePrices.face D (path D (first j) u)=_ from port,(atom_incidence M P T.full j l).1]
    simp
  rw [←eqF,←st]
  by_cases firstRun : s<count (q 1)
  · left;exact receiver _ s firstRun
  · right
    have rest : s=count (q 1)+(s-count (q 1)) := by omega
    have h : s-count (q 1)<count (q 2) := by dsimp only [k] at sk;omega
    rw [rest,←path_add M,pivot]
    exact receiver _ _ h

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc
end
