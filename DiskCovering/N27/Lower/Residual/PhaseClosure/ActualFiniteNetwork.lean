module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork

@[expose] public section


/-!
One actual interpretation for the complete finite networks of all four
phase parents.  The original canonical parent, its lift and its physical
map are retained.  A two-deep exchange acts once on all 27 labels.  The
complete original central graph and all ordered Catalan outer choices
are used before any source or path is selected.

This module supplies no finite-cover assumption.  Its caller obtains the
original core key and outer choices from the actual entry theorems below.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport DiskCovering.N27.Lower.Residual.SourcePathDomain
open Classification.OuterFanProduct
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable abbrev physical {R : ℝ} {C : ActualCompetitor R} := DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical (C := C)
abbrev deepPermutation := DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.deepPermutation
abbrev OptionState {R : ℝ} {C : ActualCompetitor R} := DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.OptionState (C := C)
noncomputable abbrev outerOf {R : ℝ} {C : ActualCompetitor R} := DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.outerOf (C := C)

variable {n I : ℕ}

@[simp] theorem cast_back {a b : ℕ} (h : a=b) (i : Fin a) :
    Fin.cast h.symm (Fin.cast h i)=i := Fin.ext rfl

@[simp] theorem cast_forward {a b : ℕ} (h : a=b) (i : Fin b) :
    Fin.cast h (Fin.cast h.symm i)=i := Fin.ext rfl

@[simp] theorem cast_same {a : ℕ} (i : Fin a) : Fin.cast rfl i=i := rfl

def ownerLabel (hs : (n+1)+I=27) (i : Fin (n+1)) : Fin 27 :=
  Fin.cast hs (i.castAdd I)

def innerLabel (hs : (n+1)+I=27) (i : Fin I) : Fin 27 :=
  Fin.cast hs (Fin.natAdd (n+1) i)

def ownerEdge (hs : (n+1)+I=27) (a b : Fin 27) : Bool :=
  Fin.addCases (fun i : Fin (n+1) =>
    Fin.addCases (fun j : Fin (n+1) => decide (j=SourcePathDomain.Cyclic.next i ∨ i=SourcePathDomain.Cyclic.next j))
      (fun _ : Fin I => false) (Fin.cast hs.symm b))
    (fun _ : Fin I => false) (Fin.cast hs.symm a)

def coreEdge (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (a b : Fin 27) : Bool :=
  Fin.addCases (fun _ : Fin (n+1) => false)
    (fun i : Fin I => Fin.addCases (fun _ : Fin (n+1) => false)
      (fun j : Fin I => E i j) (Fin.cast hs.symm b)) (Fin.cast hs.symm a)

abbrev faceEdge := DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge

theorem faceEdge_union (F G : Finset (Finset (Fin 27))) (a b : Fin 27) :
    faceEdge (F ∪ G) a b=(faceEdge F a b || faceEdge G a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge_iff,Bool.or_eq_true,Finset.mem_union]
  constructor
  · rintro ⟨hne,f,hf,ha,hb⟩
    rcases hf with hf | hf
    · exact Or.inl ⟨hne,f,hf,ha,hb⟩
    · exact Or.inr ⟨hne,f,hf,ha,hb⟩
  · rintro (⟨hne,f,hf,ha,hb⟩ | ⟨hne,f,hf,ha,hb⟩)
    · exact ⟨hne,f,Or.inl hf,ha,hb⟩
    · exact ⟨hne,f,Or.inr hf,ha,hb⟩

theorem faceEdge_unionChoices {α : Type*}
    (pick : α → Finset (Finset (Fin 27))) (js : List α) (a b : Fin 27) :
    faceEdge (unionChoices pick js) a b=true ↔
      ∃ j ∈ js, faceEdge (pick j) a b=true := by
  induction js with
  | nil => simp [unionChoices,faceEdge,DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge]
  | cons j js ih =>
      rw [unionChoices,faceEdge_union,Bool.or_eq_true,ih]
      constructor
      · rintro (hj | ⟨k,hk,he⟩)
        · exact ⟨j,List.mem_cons_self,hj⟩
        · exact ⟨k,List.mem_cons_of_mem _ hk,he⟩
      · rintro ⟨k,hk,he⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl he
        · exact Or.inr ⟨k,hk,he⟩

def graph (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) : Target (n+1) 27 where
  owner := ownerLabel hs
  edge := fun a b => ownerEdge hs a b || faceEdge F a b || coreEdge hs E a b

def centralFaces (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool) :
    Finset (Finset (Fin 27)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (innerLabel hs) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount.cliques E)

def faces (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) : Finset (Finset (Fin 27)) := centralFaces hs E ∪ F

def neighbors (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (a : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter fun b => (graph hs E F).edge a b=true

@[simp] theorem coreEdge_inner (hs : (n+1)+I=27)
    (E : Fin I → Fin I → Bool) (a b : Fin I) :
    coreEdge hs E (innerLabel hs a) (innerLabel hs b)=E a b := by
  simp only [coreEdge,innerLabel,cast_back,Fin.addCases_right]

@[simp] theorem ownerLabel_canonical (hs : (n+1)+I=27) (a : Fin (n+1)) :
    ownerLabel hs a=DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label a.val := by
  apply Fin.ext
  exact (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by have := a.isLt; omega)).symm

@[simp] theorem innerLabel_canonical (hs : (n+1)+I=27) (a : Fin I) :
    innerLabel hs a=DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label ((n+1)+a.val) := by
  apply Fin.ext
  exact (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by have := a.isLt; omega)).symm

theorem innerLabel_injective (hs : (n+1)+I=27) : Function.Injective (innerLabel hs) := by
  intro a b he
  apply Fin.ext
  have hv := congrArg Fin.val he
  change (n+1)+a.val=(n+1)+b.val at hv
  omega

/-- Rotation and reflection preserve both the original owner rim and
the original shortest cyclic distance.  This one rule covers B16/B17. -/
def frameCheck (B : ℕ) [NeZero B] : Bool := decide
  (∀ (base : Fin B) (rev : Bool),
    (∀ i, DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev (SourcePathDomain.Cyclic.next i)=SourcePathDomain.Cyclic.next (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev i) ∨
      DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev i=SourcePathDomain.Cyclic.next (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev (SourcePathDomain.Cyclic.next i))) ∧
    (∀ i j, Classification.ShortPaths.cyclicSpan (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev i)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base rev j)=Classification.ShortPaths.cyclicSpan i j))

theorem frame_sixteen_checked : frameCheck 16=true := by native_decide
theorem frame_seventeen_checked : frameCheck 17=true := by native_decide

theorem frame_checked {B : ℕ} [NeZero B] (h : B=16 ∨ B=17) : frameCheck B=true := by
  rcases h with rfl | rfl
  · exact frame_sixteen_checked
  · exact frame_seventeen_checked

/-! The executable outer-face provider is independent of an actual
competitor.  Its option numbers are the original ordered Catalan rows,
not a filtered or renumbered catalogue.  In particular width zero uses
row 0 of `rows 2`, the empty ordered triangle list. -/
def sectorSize (word : List ℕ) (j : Fin word.length) : ℕ :=
  1+(word.get j+1)

def sectorLabel (B : ℕ) (word : List ℕ) (j : Fin word.length)
    (t : Fin (sectorSize word j)) : Fin 27 :=
  if t.val=0 then DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (B+(j.val+1)%word.length)
  else DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label ((DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support B word j+(t.val-1))%B)

def localTable (N : ℕ) (label : Fin N → Fin 27) (q : ℕ) :
    Finset (Finset (Fin 27)) :=
  if h : q < (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows N).length then
    table label ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows N).get ⟨q,h⟩).toFinset
  else ∅

def localFaces (B : ℕ) (word : List ℕ) (j : Fin word.length) (q : ℕ) :
    Finset (Finset (Fin 27)) :=
  localTable (sectorSize word j) (sectorLabel B word j) q

def oiiFaces (B : ℕ) (word : List ℕ) : Finset (Finset (Fin 27)) :=
  Finset.univ.image (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face B word)

def outerFaces (B : ℕ) (word : List ℕ) (qs : Fin word.length → ℕ) :
    Finset (Finset (Fin 27)) :=
  Finset.univ.image (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face B word) ∪
    unionChoices (fun j => localFaces B word j (qs j)) (List.finRange word.length)

theorem outerFaces_decomposition (B : ℕ) (word : List ℕ) (qs : Fin word.length → ℕ) :
    outerFaces B word qs = oiiFaces B word ∪
      unionChoices (fun j => localFaces B word j (qs j)) (List.finRange word.length) := rfl

theorem faces_outerFaces (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (word : List ℕ) (qs : Fin word.length → ℕ) :
    faces hs E (outerFaces (n+1) word qs) =
      (centralFaces hs E ∪ oiiFaces (n+1) word) ∪
        unionChoices (fun j => localFaces (n+1) word j (qs j)) (List.finRange word.length) := by
  simp only [faces,outerFaces_decomposition,Finset.union_assoc]

/-- A factorized finite mask need only bind the one rim, one complete
core, one OII family and the original selected local factors. -/
theorem edge_outerFaces_iff (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (word : List ℕ) (qs : Fin word.length → ℕ) (a b : Fin 27) :
    (graph hs E (outerFaces (n+1) word qs)).edge a b=true ↔
      ownerEdge hs a b=true ∨ coreEdge hs E a b=true ∨
        faceEdge (oiiFaces (n+1) word) a b=true ∨
          ∃ j, faceEdge (localFaces (n+1) word j (qs j)) a b=true := by
  simp only [graph,outerFaces_decomposition,faceEdge_union,Bool.or_eq_true,
    faceEdge_unionChoices,List.mem_finRange,true_and]
  tauto

/-- A fallback empty face set is never accepted as an original option:
the complete finite dispatch checks this bound for every sector. -/
def validOptions (word : List ℕ) (qs : Fin word.length → ℕ) : Bool :=
  decide (∀ j, qs j < (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize word j)).length)

def castOptions {left right : List ℕ} (h : left=right)
    (qs : Fin left.length → ℕ) : Fin right.length → ℕ :=
  fun j => qs (Fin.cast (congrArg List.length h).symm j)

theorem validOptions_cast {left right : List ℕ} (h : left=right)
    (qs : Fin left.length → ℕ) :
    validOptions right (castOptions h qs)=validOptions left qs := by
  subst right
  rfl

theorem outerFaces_cast (B : ℕ) {left right : List ℕ} (h : left=right)
    (qs : Fin left.length → ℕ) :
    outerFaces B right (castOptions h qs)=outerFaces B left qs := by
  subst right
  rfl

theorem sourceWord_cast {B B' k k' : ℕ} (hB : B=B') (hk : k=k')
    (i : Fin (Classification.SupportWordData.table B k).size) :
    List.ofFn (Classification.SupportWordCensus.sourceWord B k i) =
      List.ofFn (Classification.SupportWordCensus.sourceWord B' k'
        (Fin.cast (by rw [hB,hk]) i)) := by
  subst B'
  subst k'
  rfl

theorem localTable_get (N : ℕ) (label : Fin N → Fin 27)
    (q : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows N).length) :
    localTable N label q.val =
      table label ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows N).get q).toFinset := by
  simp only [localTable,dite_eq_left q.isLt]

theorem localTable_congr {m n : ℕ} (h : m=n)
    (left : Fin m → Fin 27) (right : Fin n → Fin 27)
    (hlabel : ∀ v, left v=right (Fin.cast h v)) (q : ℕ) :
    localTable m left q=localTable n right q := by
  subst n
  have he : left=right := funext (by simpa only [cast_same] using hlabel)
  rw [he]

theorem unionChoices_cast {k l : ℕ} (h : k=l)
    (pick : Fin l → Finset (Finset (Fin 27))) :
    unionChoices (fun j => pick (Fin.cast h j)) (List.finRange k) =
      unionChoices pick (List.finRange l) := by
  subst l
  rfl

def pointValCheck (B : ℕ) : Bool := decide
  (∀ (start : Fin B) (t : Fin 7),
    (Classification.ShellArcData.point start t.val).val=(start.val+t.val)%B)

theorem point_val_sixteen_checked : pointValCheck 16=true := by decide +kernel
theorem point_val_seventeen_checked : pointValCheck 17=true := by decide +kernel

theorem point_val_checked {B : ℕ} (hB : B=16 ∨ B=17) : pointValCheck B=true := by
  rcases hB with rfl | rfl
  · exact point_val_sixteen_checked
  · exact point_val_seventeen_checked

noncomputable section
open scoped Classical
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
  (hc : C.ownerCycle.count=n+1) (hs : (n+1)+I=27) (flip : Bool)
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩
local instance : NeZero P.D.size := ⟨Nat.ne_of_gt ((Nat.zero_lt_succ 2).trans_le P.D.size_ge_three)⟩

def FlipAllowed : Prop := flip=false ∨ C.ownerCycle.count+P.D.size=25

theorem physical_injective : Function.Injective (physical P flip) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical_injective P flip

theorem physical_surjective : Function.Surjective (physical P flip) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical_surjective P flip

include P hc in
private theorem owner_bound : n+1=16 ∨ n+1=17 := by
  simpa only [hc] using P.hcount

theorem physical_owner (i : Fin (n+1)) :
    physical P flip (ownerLabel hs i) =
      DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc
        (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast hc P.A.base) P.A.reverse i) := by
  change P.physical (deepPermutation flip (ownerLabel hs i)) = _
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.deepPermutation_fixed flip _ (by
    change i.val<25
    have hi := i.isLt
    rcases owner_bound P hc with h | h <;> omega),ownerLabel_canonical]
  calc
    P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val) = C.ownerCycle.owner
        (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner P.A.base P.A.reverse (Fin.cast hc.symm i)) :=
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_owner C P.D P.hsize P.A.f P.A.base P.A.reverse
        (Fin.cast hc.symm i)
    _ = _ := by
      rw [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.owner_cast hc]
      rfl

include hc in
theorem physical_owner_mem (i : Fin (n+1)) :
    physical P flip (ownerLabel hs i) ∈ C.owners := by
  rw [physical_owner P hc hs]
  exact Classification.ActualPhaseNetwork.owner_mem C _

include hc in
theorem owners_onto {v : Fin C.siteCount} (hv : v ∈ C.owners) :
    ∃ i : Fin (n+1), physical P flip (ownerLabel hs i)=v := by
  obtain ⟨j,hj⟩ := (C.ownerCycle_exact v).mp hv
  obtain ⟨i,hi⟩ := (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owners_bijective (owner_bound P hc)
    (Fin.cast hc P.A.base) P.A.reverse).2 (Fin.cast hc j)
  refine ⟨i,?_⟩
  rw [physical_owner P hc hs,hi]
  simpa only [DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,
    cast_back] using hj

include hc in
theorem physical_inner_not_owner (i : Fin I) :
    physical P flip (innerLabel hs i) ∉ C.owners := by
  intro hi
  obtain ⟨j,hj⟩ := owners_onto P hc hs flip hi
  have he := physical_injective P flip hj
  have hv := congrArg Fin.val he
  change j.val=(n+1)+i.val at hv
  have hjlt := j.isLt
  omega

include hc in
theorem physical_inner_mem (i : Fin I) :
    physical P flip (innerLabel hs i) ∈ C.block :=
  C.noOutside_nonowner_mem_block P.ha
    (mem_interiorSites.mpr (physical_inner_not_owner P hc hs flip i))

include hc in
theorem inner_onto {v : Fin C.siteCount} (hv : v ∈ C.block) :
    ∃ i : Fin I, physical P flip (innerLabel hs i)=v := by
  obtain ⟨a,ha⟩ := physical_surjective P flip v
  have hn : v ∉ C.owners := mem_interiorSites.mp (C.block_subset_nonowners hv)
  have aux : ∀ z : Fin ((n+1)+I), physical P flip (Fin.cast hs z)=v →
      ∃ i : Fin I, physical P flip (innerLabel hs i)=v := by
    intro z
    refine Fin.addCases ?_ ?_ z
    · intro j hj
      have hm := physical_owner_mem P hc hs flip j
      change physical P flip (Fin.cast hs (j.castAdd I)) ∈ C.owners at hm
      rw [hj] at hm
      exact False.elim (hn hm)
    · intro j hj
      exact ⟨j,hj⟩
  exact aux (Fin.cast hs.symm a) (by simpa only [cast_forward] using ha)

include hc in
private theorem physical_owner_next (i : Fin (n+1)) :
    VoronoiAdjacent C.centers (physical P flip (ownerLabel hs i))
      (physical P flip (ownerLabel hs (SourcePathDomain.Cyclic.next i))) := by
  rw [physical_owner P hc hs,physical_owner P hc hs]
  have hn (j : Fin (n+1)) : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc j) (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc (SourcePathDomain.Cyclic.next j)) := by
    have hh := Classification.OwnerBoundaryCoefficients.owner_step_adjacent C
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hc j)
    simpa only [DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex_next] using hh
  rcases ((of_decide_eq_true (frame_checked (owner_bound P hc)))
      (Fin.cast hc P.A.base) P.A.reverse).1 i with he | he
  · rw [he]
    exact hn _
  · rw [he]
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).adj_comm _ _ |>.mpr (hn _)

include hc in
theorem ownerEdge_sound {a b : Fin 27} (hab : ownerEdge hs a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  have aux : ∀ x y : Fin ((n+1)+I), ownerEdge hs (Fin.cast hs x) (Fin.cast hs y)=true →
      VoronoiAdjacent C.centers (physical P flip (Fin.cast hs x))
        (physical P flip (Fin.cast hs y)) := by
    intro x
    refine Fin.addCases ?_ ?_ x
    · intro i y
      refine Fin.addCases ?_ ?_ y
      · intro j hxy
        have hh : j=SourcePathDomain.Cyclic.next i ∨ i=SourcePathDomain.Cyclic.next j := by
          simpa only [ownerEdge,cast_back,Fin.addCases_left,
            decide_eq_true_eq] using hxy
        rcases hh with rfl | rfl
        · exact physical_owner_next P hc hs flip i
        · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).adj_comm _ _ |>.mpr
            (physical_owner_next P hc hs flip j)
      · intro j hxy
        simp only [ownerEdge,cast_back,Fin.addCases_left,
          Fin.addCases_right,Bool.false_eq_true] at hxy
    · intro i y hxy
      simp only [ownerEdge,cast_back,Fin.addCases_right,
        Bool.false_eq_true] at hxy
  exact aux (Fin.cast hs.symm a) (Fin.cast hs.symm b)
    (by simpa only [cast_forward] using hab)

variable (E : Fin I → Fin I → Bool) (F : Finset (Finset (Fin 27)))
  (hcore : ∀ a b, E a b=true ↔ VoronoiAdjacent C.centers
    (physical P flip (innerLabel hs a)) (physical P flip (innerLabel hs b)))
  (houter : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F =
    (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val)

include hcore in
theorem coreEdge_sound {a b : Fin 27} (hab : coreEdge hs E a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  have aux : ∀ x y : Fin ((n+1)+I), coreEdge hs E (Fin.cast hs x) (Fin.cast hs y)=true →
      VoronoiAdjacent C.centers (physical P flip (Fin.cast hs x))
        (physical P flip (Fin.cast hs y)) := by
    intro x
    refine Fin.addCases ?_ ?_ x
    · intro i y hxy
      simp only [coreEdge,cast_back,Fin.addCases_left,
        Bool.false_eq_true] at hxy
    · intro i y
      refine Fin.addCases ?_ ?_ y
      · intro j hxy
        simp only [coreEdge,cast_back,Fin.addCases_left,
          Fin.addCases_right,Bool.false_eq_true] at hxy
      · intro j hxy
        apply (hcore i j).mp
        simpa only [coreEdge,cast_back,Fin.addCases_right] using hxy
  exact aux (Fin.cast hs.symm a) (Fin.cast hs.symm b)
    (by simpa only [cast_forward] using hab)

include houter in
theorem faceEdge_sound {a b : Fin 27} (hab : faceEdge F a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge_sound P flip F houter hab

include hc hcore houter in
theorem edge_sound {a b : Fin 27} (hab : (graph hs E F).edge a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  have hh : ownerEdge hs a b=true ∨ faceEdge F a b=true ∨ coreEdge hs E a b=true := by
    simpa only [graph,Bool.or_eq_true,or_assoc] using hab
  rcases hh with hh | hh | hh
  · exact ownerEdge_sound P hc hs flip hh
  · exact faceEdge_sound P flip F houter hh
  · exact coreEdge_sound P hs flip E hcore hh

private theorem image_mem_iff (S : Finset (Fin 27)) (v : Fin 27) :
    physical P flip v ∈ S.image (physical P flip) ↔ v ∈ S := by
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
    exact (physical_injective P flip he) ▸ hw
  · intro hv
    exact Finset.mem_image.mpr ⟨v,hv,rfl⟩

include hc hcore houter in
theorem edge_iff_at_nonowner (a : Fin I) (b : Fin 27) :
    (graph hs E F).edge (innerLabel hs a) b=true ↔
      VoronoiAdjacent C.centers (physical P flip (innerLabel hs a)) (physical P flip b) := by
  constructor
  · exact edge_sound P hc hs flip E F hcore houter
  · intro hadj
    let y := Fin.cast hs.symm b
    have hy : Fin.cast hs y=b := Fin.ext rfl
    rw [←hy] at hadj ⊢
    clear hy
    revert hadj
    refine Fin.addCases ?_ ?_ y
    · intro j hadj
      change VoronoiAdjacent C.centers (physical P flip (innerLabel hs a))
        (physical P flip (ownerLabel hs j)) at hadj
      change (graph hs E F).edge (innerLabel hs a) (ownerLabel hs j) = true
      have hv := physical_inner_not_owner P hc hs flip a
      have ho := physical_owner_mem P hc hs flip j
      have hS : physical P flip (innerLabel hs a) ∈ shellSites C.centers :=
        Finset.mem_filter.mpr ⟨mem_interiorSites.mpr hv,
          physical P flip (ownerLabel hs j),ho,hadj⟩
      have hm := Finset.mem_inter.mpr ⟨physical_inner_mem P hc hs flip a,hS⟩
      rw [←P.D.vertex_image] at hm
      obtain ⟨s,_,hsa⟩ := Finset.mem_image.mp hm
      obtain ⟨g,hg,hga,hgb⟩ := Classification.ActualOuterData.outer_oi_retained C P.D P.L P.hp P.ha P.hdeep
        s (physical P flip (ownerLabel hs j)) ho (by simpa only [hsa] using hadj)
      have hm : g.val ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F := by
        rw [houter]
        exact Finset.mem_image.mpr ⟨g,hg,rfl⟩
      obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hm
      have ha : innerLabel hs a ∈ f := (image_mem_iff P flip f _).mp
        (he.symm ▸ (by simpa only [hsa] using hga))
      have hb : ownerLabel hs j ∈ f := (image_mem_iff P flip f _).mp (he.symm ▸ hgb)
      have hface : faceEdge F (innerLabel hs a) (ownerLabel hs j)=true :=
        (DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge_iff F _ _).mpr
          ⟨fun he => hadj.1 (congrArg (physical P flip) he),f,hf,ha,hb⟩
      simp only [graph,hface,Bool.or_true,Bool.true_or]
    · intro j hadj
      change (graph hs E F).edge (innerLabel hs a) (innerLabel hs j) = true
      have he := (hcore a j).mpr hadj
      simp only [graph,coreEdge_inner,he,Bool.or_true]

include hc hcore houter in
theorem neighbors_image (a : Fin I) :
    (neighbors hs E F (innerLabel hs a)).image (physical P flip) =
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (physical P flip (innerLabel hs a)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
      ((edge_iff_at_nonowner P hc hs flip E F hcore houter a b).mp (Finset.mem_filter.mp hb).2)
  · intro hv
    obtain ⟨b,rfl⟩ := physical_surjective P flip v
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (edge_iff_at_nonowner P hc hs flip E F hcore houter a b).mpr
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv)⟩,rfl⟩

include hc hcore houter in
theorem degree_exact (a : Fin I) :
    (neighbors hs E F (innerLabel hs a)).card =
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (physical P flip (innerLabel hs a))).card := by
  rw [←neighbors_image P hc hs flip E F hcore houter a,
    Finset.card_image_of_injective _ (physical_injective P flip)]

include hc hcore houter in
theorem degree_ge_four (a : Fin I) : 4 ≤ (neighbors hs E F (innerLabel hs a)).card := by
  rw [degree_exact P hc hs flip E F hcore houter a]
  exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points _ (physical_inner_not_owner P hc hs flip a)

include hc hcore houter in
theorem no_adjacent_four_four (a b : Fin I)
    (hadj : (graph hs E F).edge (innerLabel hs a) (innerLabel hs b)=true)
    (ha : (neighbors hs E F (innerLabel hs a)).card=4)
    (hb : (neighbors hs E F (innerLabel hs b)).card=4) : False := by
  rw [degree_exact P hc hs flip E F hcore houter a] at ha
  rw [degree_exact P hc hs flip E F hcore houter b] at hb
  exact C.no_adjacent_nonowner_degree_four (physical_inner_not_owner P hc hs flip a)
    (physical_inner_not_owner P hc hs flip b)
    (edge_sound P hc hs flip E F hcore houter hadj) ha hb

include hc hcore in
/-- Exact central face identity, using the already proved complete-core
clique interpretation.  No face-count equality substitutes for this map. -/
theorem centralFaces_image :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (centralFaces hs E) =
      (Classification.ActualOuterData.centralFaces C).image Subtype.val := by
  have he := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount.image_of_complete_labels C E
    (physical P flip ∘ innerLabel hs)
    ((physical_injective P flip).comp (innerLabel_injective hs))
    (physical_inner_mem P hc hs flip)
    (fun v hv => inner_onto P hc hs flip hv) hcore
  unfold centralFaces DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces
  rw [Finset.image_image]
  refine Eq.trans ?_ he
  apply Finset.image_congr
  intro s _
  exact Finset.image_image

include hc hcore houter in
/-- All original C.Face values are represented on the one canonical map,
including OOO outer faces and every original central face. -/
theorem faces_image :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (faces hs E F) =
      (Finset.univ : Finset C.Face).image Subtype.val := by
  rw [faces,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces_union,
    centralFaces_image P hc hs flip E hcore,houter,←Finset.image_union]
  change (Classification.ActualOuterData.allFaces C P.D P.L).image Subtype.val = _
  rw [P.all_faces]

private theorem image_injective :
    Function.Injective (fun S : Finset (Fin 27) => S.image (physical P flip)) := by
  intro S T he
  change S.image (physical P flip) = T.image (physical P flip) at he
  ext v
  rw [←image_mem_iff P flip S v,←image_mem_iff P flip T v,he]

include hc hcore houter in
/-- Every actual three-clique is one of the complete finite original
faces.  This is the semantic guard used by the missing-triangle rejects. -/
theorem clique_mem_faces {a b c : Fin 27}
    (hab : (graph hs E F).edge a b=true)
    (hbc : (graph hs E F).edge b c=true)
    (hca : (graph hs E F).edge c a=true) : {a,b,c} ∈ faces hs E F := by
  obtain ⟨f,hf⟩ := C.clique_has_actual_face
    (edge_sound P hc hs flip E F hcore houter hab)
    (edge_sound P hc hs flip E F hcore houter hbc)
    (edge_sound P hc hs flip E F hcore houter hca)
  have hm : f.val ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (faces hs E F) := by
    rw [faces_image P hc hs flip E F hcore houter]
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  obtain ⟨S,hS,himage⟩ := Finset.mem_image.mp hm
  have he : S={a,b,c} := by
    apply image_injective P flip
    change S.image (physical P flip) = ({a,b,c} : Finset (Fin 27)).image (physical P flip)
    rw [himage,hf]
    simp only [Finset.image_insert,Finset.image_singleton]
  exact he ▸ hS

include hc hcore houter in
theorem missing_triangle_false {a b c : Fin 27}
    (hab : (graph hs E F).edge a b=true)
    (hbc : (graph hs E F).edge b c=true)
    (hca : (graph hs E F).edge c a=true)
    (hmissing : {a,b,c} ∉ faces hs E F) : False :=
  hmissing (clique_mem_faces P hc hs flip E F hcore houter hab hbc hca)

include hc hcore houter in
/-- The short OO rejection uses the same global owner frame.  It does
not rotate the edge separately from the source and responsibility anchors. -/
theorem owner_edge_span (a b : Fin (n+1))
    (hab : (graph hs E F).edge (ownerLabel hs a) (ownerLabel hs b)=true) :
    Classification.ShortPaths.cyclicSpan a b ≤ (n+1)-13 := by
  have hadj := edge_sound P hc hs flip E F hcore houter hab
  rw [physical_owner P hc hs,physical_owner P hc hs] at hadj
  let oa := DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast hc P.A.base) P.A.reverse a
  let ob := DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast hc P.A.base) P.A.reverse b
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc oa) (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hc ob) :=
    .cons hadj .nil
  have hd := C.owner_one_edge_span p (by change 1 ≤ 1; omega)
  have hd' : Classification.ShortPaths.cyclicSpan oa ob ≤ (n+1)-13 := by
    simpa only [DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,
      Classification.ShortPaths.cyclicSpan,Fin.val_cast,←C.ownerCycle_count,hc] using hd
  have he := ((of_decide_eq_true (frame_checked (owner_bound P hc)))
    (Fin.cast hc P.A.base) P.A.reverse).2 a b
  exact he ▸ hd'

include hc hcore houter in
theorem long_owner_edge_false (a b : Fin (n+1))
    (hab : (graph hs E F).edge (ownerLabel hs a) (ownerLabel hs b)=true)
    (hlong : (n+1)-13 < Classification.ShortPaths.cyclicSpan a b) : False :=
  (not_le_of_gt hlong) (owner_edge_span P hc hs flip E F hcore houter a b hab)

/-- The actual source consumer receives the same map used above, with
the original canonical owner and anchor frame. -/
def relabel : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (graph hs E F)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C P.D hc P.hsize)
    (Fin.cast hc P.A.base) P.A.reverse where
  label := fun v => (P.A.relabel hc P.hsize P.ha).label (deepPermutation flip v)
  injective := (P.A.relabel hc P.hsize P.ha).injective.comp (deepPermutation flip).injective
  owner := by
    intro i
    change (P.A.relabel hc P.hsize P.ha).label
      (deepPermutation flip (ownerLabel hs i)) = _
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.deepPermutation_fixed flip _ (by
      change i.val<25
      have hi := i.isLt
      rcases owner_bound P hc with h | h <;> omega),ownerLabel_canonical]
    exact (P.A.relabel hc P.hsize P.ha).owner i
  edge := by
    intro a b hab
    apply (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.edge_iff C P.D hc P.hsize _ _).mpr
    rw [P.relabel_physical hc,P.relabel_physical hc]
    exact edge_sound P hc hs flip E F hcore houter hab

theorem relabel_same_physical (v : Fin 27) :
    Classification.ActualPhaseNetwork.site27 C P.D P.hsize
      ((relabel P hc hs flip E F hcore houter).label v)=physical P flip v :=
  P.relabel_physical hc (deepPermutation flip v)

include hc hcore houter in
theorem original_face_same_witness {f : Finset (Fin 27)} (hf : f ∈ faces hs E F) :
    ∃ g : C.Face, g.val=f.image (physical P flip) ∧
      ∀ v ∈ f, sqDist (C.faceWitness g) (C.centers (physical P flip v)) ≤ C.coveringRadius^2 := by
  have hm : f.image (physical P flip) ∈
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (faces hs E F) :=
    Finset.mem_image.mpr ⟨f,hf,rfl⟩
  rw [faces_image P hc hs flip E F hcore houter] at hm
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hm
  refine ⟨g,hg,?_⟩
  intro v hv
  exact C.faceWitness_rods g (hg.symm ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩)

end

section OuterTransport
open Classification.SupportWordEncoding
open Classification.SupportWordCensus
open scoped Classical
noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨Nat.ne_of_gt ((Nat.zero_lt_succ 2).trans_le P.D.size_ge_three)⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

theorem deepPermutation_fixed_outer (flip : Bool) (hf : FlipAllowed P flip)
    (v : Fin 27) (hv : v.val<C.ownerCycle.count+P.D.size) :
    deepPermutation flip v=v := by
  rcases hf with rfl | hsum
  · rfl
  · apply DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.deepPermutation_fixed
    omega

theorem canonicalLabel_fixed (flip : Bool) (hf : FlipAllowed P flip)
    (i : Fin P.D.size) (v : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)) :
    deepPermutation flip (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v := by
  apply deepPermutation_fixed_outer P flip hf
  have htotal := P.hsize
  refine Fin.addCases ?_ ?_ v
  · intro j
    simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,Fin.addCases_left]
    have hj := (finRotate P.D.size i).isLt
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by omega)]
    omega
  · intro j
    simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,Fin.addCases_right]
    have hj := (Classification.ShellArcData.point
      (sourceSupport C.ownerCycle.count P.D.size C.ownerCycle.count_pos P.A.f.index i) j.val).isLt
    have hk := P.D.size_ge_three
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by omega)]
    omega

theorem actual_options (flip : Bool) (hf : FlipAllowed P flip) :
    ∃ q : OptionState P, ∀ i,
      table (physical P flip ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)).get (q i)).toFinset =
          Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
  obtain ⟨q,hq⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.actual_option_state P
  refine ⟨q,?_⟩
  intro i
  have he : physical P flip ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i =
      P.physical ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i := by
    funext v
    change P.physical (deepPermutation flip
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v)) = _
    exact congrArg P.physical (canonicalLabel_fixed P flip hf i v)
  rw [he]
  exact hq i

theorem base_vertex_fixed (flip : Bool) (hf : FlipAllowed P flip)
    {f : Finset (Fin 27)} (hmem : f ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base C P.D P.L P.A)
    {v : Fin 27} (hv : v ∈ f) : deepPermutation flip v=v := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
  apply deepPermutation_fixed_outer P flip hf
  have htotal := P.hsize
  have hw := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  have hk := P.D.size_ge_three
  rcases (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face_members _ _ _ _).mp hv with rfl | rfl | rfl
  · have hj := j.isLt
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by omega)]
    omega
  · have hm := Nat.mod_lt (j.val+1) (by omega : 0<(DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C P.D P.A.f).length)
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by omega)]
    omega
  · have hm := Nat.mod_lt ((DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C P.D P.A.f).take j.val).sum
      C.ownerCycle.count_pos
    change (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label
      (((DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C P.D P.A.f).take j.val).sum%C.ownerCycle.count)).val < _
    rw [DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label_val (by omega)]
    omega

theorem base_image {n : ℕ} (hc : C.ownerCycle.count=n+1)
    (flip : Bool) (hf : FlipAllowed P flip) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base C P.D P.L P.A) =
      Classification.ActualOuterProduct.base C P.D := by
  have he : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base C P.D P.L P.A) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base C P.D P.L P.A) := by
    apply Finset.image_congr
    intro f hmem
    apply Finset.image_congr
    intro v hv
    change P.physical (deepPermutation flip v)=P.physical v
    rw [base_vertex_fixed P flip hf hmem hv]
  exact he.trans (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base_image C P.D P.L P.A hc P.hsize)

theorem outerOf_image {n : ℕ} (hc : C.ownerCycle.count=n+1)
    (flip : Bool) (hf : FlipAllowed P flip) (q : OptionState P)
    (hq : ∀ i, table
      (physical P flip ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)).get (q i)).toFinset =
        Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (outerOf P q) =
      (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  rw [outerOf,DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.outerOf,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces_union,
    base_image P hc flip hf,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces_unionChoices]
  have he : (fun i => DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip)
      (table (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
        ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)).get (q i)).toFinset)) =
      Classification.ActualOuterProduct.part C P.D P.L ∘ P.A.sectorIndex := by
    funext i
    exact (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces_table (n := DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)
      (physical P flip) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)).get (q i)).toFinset).trans
      (hq i)
  rw [he,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.unionChoices_reindex P.A.sectorIndex
    (Finite.surjective_of_injective P.A.sectorIndex_injective)]
  exact (Classification.ActualOuterProduct.outer_vertices_eq C P.D P.L).symm

theorem actual_outer {n : ℕ} (hc : C.ownerCycle.count=n+1)
    (flip : Bool) (hf : FlipAllowed P flip) :
    ∃ q : OptionState P,
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (outerOf P q) =
        (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  obtain ⟨q,hq⟩ := actual_options P flip hf
  exact ⟨q,outerOf_image P hc flip hf q hq⟩

theorem word_entry (j : Fin P.word.length) : P.word.get j =
    sourceWord C.ownerCycle.count P.D.size P.A.f.index
      (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j) := by
  exact List.get_ofFn (sourceWord C.ownerCycle.count P.D.size P.A.f.index) j

def originalIndex {B k : ℕ} (hc : C.ownerCycle.count=B) (hk : P.D.size=k) :
    Fin (Classification.SupportWordData.table B k).size :=
  Fin.cast (by rw [hc,hk]) P.A.f.index

theorem originalIndex_value {B k : ℕ} (hc : C.ownerCycle.count=B) (hk : P.D.size=k) :
    (originalIndex P hc hk).val=P.A.f.index.val := rfl

theorem original_word {B k : ℕ} (hc : C.ownerCycle.count=B) (hk : P.D.size=k) :
    P.word=List.ofFn (sourceWord B k (originalIndex P hc hk)) :=
  sourceWord_cast hc hk P.A.f.index

theorem sectorSize_binding (j : Fin P.word.length) : sectorSize P.word j =
    DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P
      (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j) := by
  simp only [sectorSize,DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize,Classification.ActualSectorLabels.count,
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.width_binding,word_entry]

/-- Formula on the actual local type.  The two ranges include both
closed owner endpoints; no positive-width assumption is used. -/
theorem canonicalLabel_formula (i : Fin P.D.size)
    (v : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i v =
      if v.val=0 then DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+(finRotate P.D.size i).val)
      else DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label
        (((sourceSupport C.ownerCycle.count P.D.size C.ownerCycle.count_pos P.A.f.index i).val+
          (v.val-1))%C.ownerCycle.count) := by
  refine Fin.addCases ?_ ?_ v
  · intro q
    have hq : q.val=0 := by have := q.isLt; omega
    simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,Fin.addCases_left,Fin.val_castAdd,
      hq,ite_true]
  · intro t
    have hne : 1+t.val ≠ 0 := by omega
    have hsub : 1+t.val-1=t.val := by omega
    simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel,Fin.addCases_right,Fin.val_natAdd,
      ite_eq_right hne,hsub]
    apply congrArg DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label
    exact (of_decide_eq_true (point_val_checked P.hcount))
      (sourceSupport C.ownerCycle.count P.D.size C.ownerCycle.count_pos P.A.f.index i)
      ⟨t.val,by
        have ht := t.isLt
        have hb := (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize_bounds P i).2
        simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize,Classification.ActualSectorLabels.count] at hb
        omega⟩

theorem sectorLabel_binding (j : Fin P.word.length) (t : Fin (sectorSize P.word j)) :
    sectorLabel C.ownerCycle.count P.word j t =
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A
        (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j)
        (Fin.cast (sectorSize_binding P j) t) := by
  have hf := canonicalLabel_formula P
    (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j)
    (Fin.cast (sectorSize_binding P j) t)
  refine Eq.trans ?_ hf.symm
  simp only [sectorLabel,Fin.val_cast]
  have hn : (j.val+1)%P.word.length =
      (finRotate P.D.size (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j)).val := by
    have len : P.word.length = P.D.size := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
    rw [shellNext_val (Classification.ShellChordFilling.shell_size_le_twelve C P.D)]
    change (j.val+1)%P.word.length = (j.val+1)%P.D.size
    exact congrArg (fun n : Nat => (j.val + 1) % n) len
  have hp := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.source_support C P.D P.A.f j
  change DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.support C.ownerCycle.count P.word j = _ at hp
  rw [hn,hp]

def optionNumbers (q : OptionState P) : Fin P.word.length → ℕ := fun j =>
  (q (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j)).val

theorem optionNumbers_valid (q : OptionState P) : validOptions P.word (optionNumbers P q)=true := by
  unfold validOptions
  apply decide_eq_true
  intro j
  rw [sectorSize_binding]
  exact (q (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j)).isLt

theorem localFaces_binding (q : OptionState P) (j : Fin P.word.length) :
    localFaces C.ownerCycle.count P.word j (optionNumbers P q j) =
      table (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A
        (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))
        ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P
          (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))).get
          (q (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))).toFinset := by
  unfold localFaces
  rw [localTable_congr (sectorSize_binding P j) _ _ (sectorLabel_binding P j)]
  exact localTable_get _ _ _

/-- The executable pure word/option data are exactly the original
complete actual outer choice, with unchanged original option indices. -/
theorem outerFaces_binding (q : OptionState P) :
    outerFaces C.ownerCycle.count P.word (optionNumbers P q)=outerOf P q := by
  unfold outerFaces outerOf DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.outerOf
  have he : (fun j => localFaces C.ownerCycle.count P.word j (optionNumbers P q j)) =
      (fun j => table (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A
        (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))
        ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P
          (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))).get
          (q (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))).toFinset) :=
    funext (localFaces_binding P q)
  rw [he]
  apply congrArg (fun Q => DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.base C P.D P.L P.A ∪ Q)
  exact unionChoices_cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f)
    (fun i => table (n := DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i)
      ((DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptions.localSize P i)).get (q i)).toFinset)

theorem actual_pure_outer {n : ℕ} (hc : C.ownerCycle.count=n+1)
    (flip : Bool) (hf : FlipAllowed P flip) :
    ∃ qs : Fin P.word.length → ℕ, validOptions P.word qs=true ∧
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip)
        (outerFaces C.ownerCycle.count P.word qs) =
          (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  obtain ⟨q,hq⟩ := actual_outer P hc flip hf
  refine ⟨optionNumbers P q,optionNumbers_valid P q,?_⟩
  rw [outerFaces_binding]
  exact hq

/-- Fixed parent counts transport only types.  The original word key
is unchanged, and all original outer choice numbers use that same word. -/
theorem actual_original_outer {n k : ℕ} (hc : C.ownerCycle.count=n+1)
    (hk : P.D.size=k) (flip : Bool) (hf : FlipAllowed P flip) :
    let word := List.ofFn (sourceWord (n+1) k (originalIndex P hc hk))
    ∃ qs : Fin word.length → ℕ, validOptions word qs=true ∧
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (outerFaces (n+1) word qs) =
        (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  obtain ⟨qs,hvalid,hphysical⟩ := actual_pure_outer P hc flip hf
  refine ⟨castOptions (original_word P hc hk) qs,?_,?_⟩
  · rw [validOptions_cast]
    exact hvalid
  · rw [outerFaces_cast,←hc]
    exact hphysical

end
end OuterTransport

section OriginalCores

def coreLabelCheck : Bool := decide
  ((∀ (flip : Bool) (a : Fin 11), deepPermutation flip (innerLabel (by decide : 16+11=27) a) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label 16 9 flip a) ∧
    (∀ a : Fin 11, deepPermutation false (innerLabel (by decide : 16+11=27) a) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label 16 10 a) ∧
    (∀ (flip : Bool) (a : Fin 10), deepPermutation flip (innerLabel (by decide : 17+10=27) a) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label 17 8 flip a) ∧
    (∀ a : Fin 10, deepPermutation false (innerLabel (by decide : 17+10=27) a) =
      DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label 17 9 a))

theorem core_label_checked : coreLabelCheck=true := by decide +kernel

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)

theorem first_core (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 6435, FlipAllowed P t.flip ∧ ∀ a b : Fin 11,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers
          (physical P t.flip (innerLabel (by decide : 16+11=27) a))
          (physical P t.flip (innerLabel (by decide : 16+11=27) b)) := by
  obtain ⟨t,ht⟩ := P.first_central h
  have hc : C.ownerCycle.count=16 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
  refine ⟨t,Or.inr (by omega),?_⟩
  intro a b
  have hlabel := (of_decide_eq_true core_label_checked).1 t.flip
  simpa only [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical,Function.comp_apply,hlabel,hc] using ht a b

theorem second_core (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second) :
    ∃ t : Fin 8008, ∀ a b : Fin 11,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesTenData.original t).adj a b=true ↔
        VoronoiAdjacent C.centers
          (physical P false (innerLabel (by decide : 16+11=27) a))
          (physical P false (innerLabel (by decide : 16+11=27) b)) := by
  obtain ⟨t,ht⟩ := P.second_central h
  have hc : C.ownerCycle.count=16 := C.ownerCycle_count.trans h.1
  refine ⟨t,?_⟩
  intro a b
  have hlabel := (of_decide_eq_true core_label_checked).2.1
  simpa only [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical,Function.comp_apply,hlabel,hc] using ht a b

theorem third_core (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 1320, FlipAllowed P t.flip ∧ ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers
          (physical P t.flip (innerLabel (by decide : 17+10=27) a))
          (physical P t.flip (innerLabel (by decide : 17+10=27) b)) := by
  obtain ⟨t,ht⟩ := P.third_central h
  have hc : C.ownerCycle.count=17 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=8 := P.D.size_eq_shell_card.trans h.2.1
  refine ⟨t,Or.inr (by omega),?_⟩
  intro a b
  have hlabel := (of_decide_eq_true core_label_checked).2.2.1 t.flip
  simpa only [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical,Function.comp_apply,hlabel,hc] using ht a b

theorem fourth_core (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth) :
    ∃ t : Fin 2002, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData.original t).adj a b=true ↔
        VoronoiAdjacent C.centers
          (physical P false (innerLabel (by decide : 17+10=27) a))
          (physical P false (innerLabel (by decide : 17+10=27) b)) := by
  obtain ⟨t,ht⟩ := P.fourth_central h
  have hc : C.ownerCycle.count=17 := C.ownerCycle_count.trans h.1
  refine ⟨t,?_⟩
  intro a b
  have hlabel := (of_decide_eq_true core_label_checked).2.2.2
  simpa only [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame.physical,Function.comp_apply,hlabel,hc] using ht a b

end
end OriginalCores












end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork
