module

public import DiskCovering.N22.Lower.Certificates.ArcSelections
public import DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
public import DiskCovering.N22.Lower.Certificates.BoundaryPinTransport
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
One finite description of the D3 annulus, retaining the original fourteen
owner labels.  Removing an outer ear shortens the core by one; it does not
remove that owner's responsibility arc from any network budget.

`Physical` is an incidence transport type. Its construction from the actual
Voronoi annulus is proved separately, rather than assumed by the lower goal.
-/

namespace DiskCovering.N22.Lower.Residual.D3Shape

open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N22.Lower.Certificates Certificates.ActualNetworkTransport Certificates.ArcCertificateTransport Certificates.CombinatorialCoverage
open scoped BigOperators

def next7 : Fin 7 → Fin 7 := finRotate 7
def previous7 : Fin 7 → Fin 7 := (finRotate 7).symm
def advance14 (o : Fin 14) (k : ℕ) : Fin 14 := (finRotate 14)^[k] o
private def advance14Mod (o : Fin 14) (k : ℕ) : Fin 14 :=
  ⟨(o.val + k) % 14, by omega⟩

@[local csimp] private theorem advance14_eq_mod : advance14 = advance14Mod := by
  funext o k
  exact Fin.ext (finRotate_iterate_val k o)

def stepIndex (k : ℕ) : Fin 7 := ⟨k%7,Nat.mod_lt _ (by decide)⟩

def midCount (gap : Fin 7 → Fin 3) (ear : Option (Fin 7)) (i : Fin 7) : ℕ :=
  (gap i).val+if ear=some i then 1 else 0

def Valid (gap : Fin 7 → Fin 3) (ear : Option (Fin 7)) : Prop :=
  (∑ i,midCount gap ear i)=7 ∧ ∀ i,ear=some i → gap i=0

instance (gap : Fin 7 → Fin 3) (ear : Option (Fin 7)) : Decidable (Valid gap ear) := by
  unfold Valid
  infer_instance

def ownerRun (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) : ℕ → Fin 14
  | 0 => base
  | k+1 => advance14 (ownerRun base gap ear k) (midCount gap ear (stepIndex k)+1)

def owner (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (i : Fin 7) : Fin 14 :=
  ownerRun base gap ear (i.val+1)

theorem owner_of_recurrence (v : Fin 7 → Fin 14)
    (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (hrec : ∀ i,v i=advance14 (v (previous7 i)) (midCount gap ear i+1)) :
    ∀ i,v i=owner (v 6) gap ear i := by
  intro i
  induction i using Fin.induction with
  | zero =>
      have hp : previous7 0=6 := by decide +kernel
      have hz : stepIndex 0=0 := by decide +kernel
      change v 0=advance14 (v 6) (midCount gap ear (stepIndex 0)+1)
      rw [hz]
      simpa only [hp] using hrec 0
  | succ i ih =>
      have hp : previous7 i.succ=i.castSucc := by
        have h : ∀ j : Fin 6,previous7 j.succ=j.castSucc := by decide +kernel
        exact h i
      have hi : stepIndex (i.val+1)=i.succ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have h := i.isLt; omega)
      change v i.succ=advance14 (ownerRun (v 6) gap ear (i.val+1))
        (midCount gap ear (stepIndex (i.val+1))+1)
      rw [hi,← show v i.castSucc=ownerRun (v 6) gap ear (i.val+1) from ih,← hp]
      exact hrec i.succ

def fanOwner (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (i : Fin 7) (t : ℕ) : Fin 14 :=
  advance14 (owner base gap ear (previous7 i))
    (t+if ear=some i ∧ 0<t then 1 else 0)

inductive SiteLabel where
  | origin
  | inner : Fin 7 → SiteLabel
  | outer : Fin 14 → SiteLabel
  deriving DecidableEq, Fintype

inductive FaceSource where
  | wheel : Fin 7 → FaceSource
  | support : Fin 7 → FaceSource
  | fan : Fin 7 → Fin 3 → FaceSource
  | ear : Fin 7 → FaceSource
  deriving DecidableEq, Fintype

def faceNodes (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) : FaceSource → Finset SiteLabel
  | .wheel i => {.origin,.inner i,.inner (next7 i)}
  | .support i => {.outer (owner base gap ear i),.inner i,.inner (next7 i)}
  | .fan i t => {.inner i,.outer (fanOwner base gap ear i t.val),
      .outer (fanOwner base gap ear i (t.val+1))}
  | .ear i => {.outer (owner base gap ear (previous7 i)),
      .outer (advance14 (owner base gap ear (previous7 i)) 1),
      .outer (owner base gap ear i)}

def faceAvailable (gap : Fin 7 → Fin 3) (ear : Option (Fin 7)) : FaceSource → Prop
  | .wheel _ => True
  | .support _ => True
  | .fan i t => t.val≤(gap i).val
  | .ear i => ear=some i

instance (gap : Fin 7 → Fin 3) (ear : Option (Fin 7)) (f : FaceSource) :
    Decidable (faceAvailable gap ear f) := by
  cases f <;> unfold faceAvailable <;> infer_instance

def endpointGood (p : Fin 15) : SiteLabel → Prop
  | .origin => False
  | .inner _ => False
  | .outer o => p.val%14=o.val ∨ p.val%14=(o.val+1)%14

instance (p : Fin 15) (s : SiteLabel) : Decidable (endpointGood p s) := by
  cases s <;> unfold endpointGood <;> infer_instance

def FacesGood {T : CheckedInterface} (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (site : Fin T.centers → SiteLabel) : Prop :=
  ∀ f,∃ s,faceAvailable gap ear s ∧
    ∀ j,site (T.face.face f j)∈faceNodes base gap ear s

instance {T : CheckedInterface} (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (site : Fin T.centers → SiteLabel) :
    Decidable (FacesGood base gap ear site) := by
  unfold FacesGood
  infer_instance

@[noinline] def checkStoredLabels {T : CheckedInterface}
    (site : Vector SiteLabel T.centers) (nodes : Vector (Finset SiteLabel) T.faces)
    (pin : Vector (Fin 15) T.pins) : Bool :=
  decide ((∀ f j, site[(T.face.face f j).val] ∈ nodes[f.val]) ∧
    ∀ e, endpointGood pin[(T.face.boundary e).1.val] site[(T.face.boundary e).2.val])

def checkLabels {T : CheckedInterface} (site : Fin T.centers → SiteLabel)
    (nodes : Fin T.faces → Finset SiteLabel) (pin : Fin T.pins → Fin 15) : Bool :=
  checkStoredLabels (Vector.ofFn site) (Vector.ofFn nodes) (Vector.ofFn pin)

theorem checkLabels_spec {T : CheckedInterface} (site : Fin T.centers → SiteLabel)
    (nodes : Fin T.faces → Finset SiteLabel) (pin : Fin T.pins → Fin 15) :
    checkLabels site nodes pin = true ↔
      (∀ f j, site (T.face.face f j) ∈ nodes f) ∧
      ∀ e, endpointGood (pin (T.face.boundary e).1) (site (T.face.boundary e).2) := by
  simp only [checkLabels, checkStoredLabels, decide_eq_true_eq, Vector.getElem_ofFn]

def EmbeddingGood {T : CheckedInterface} (S : Scheme T)
    (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (site : Fin T.centers → SiteLabel) (pin : Fin T.pins → Fin 15)
    (L : Layout 14 T.coordinates T.pins) : Prop :=
  layoutCheck pin S L=true ∧ FacesGood base gap ear site ∧
    ∀ e,endpointGood (pin (T.face.boundary e).1) (site (T.face.boundary e).2)

instance {T : CheckedInterface} (S : Scheme T)
    (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (site : Fin T.centers → SiteLabel) (pin : Fin T.pins → Fin 15)
    (L : Layout 14 T.coordinates T.pins) :
    Decidable (EmbeddingGood S base gap ear site pin L) := by
  unfold EmbeddingGood
  infer_instance

/-- The support carrying a template edge when the same whole cycle is
rotated or reflected.  Reflection changes the edge's start index. -/
def templateOwner (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (offset : Fin 7) (reverse : Bool) (i : Fin 7) : Fin 14 :=
  owner base gap ear (if reverse then previous7 (action7 offset reverse i)
    else action7 offset reverse i)

/-- The t-th omitted original owner in a template fan; all members of an
outer ear are retained in this original-owner list. -/
def templateMiddle (base : Fin 14) (gap : Fin 7 → Fin 3)
    (ear : Option (Fin 7)) (offset : Fin 7) (reverse : Bool)
    (i : Fin 7) (t : ℕ) : Fin 14 :=
  let j := action7 offset reverse i
  advance14 (owner base gap ear (previous7 j))
    (if reverse then midCount gap ear j-t else t+1)

noncomputable section

structure Physical (D : StrictVoronoiCover) where
  boundary_count : D.B=14
  inner : Fin 7 → Fin D.m
  origin : Fin D.m
  gap : Fin 7 → Fin 3
  ear : Option (Fin 7)
  valid : Valid gap ear
  base : Fin 14
  face_exists : ∀ s,faceAvailable gap ear s → ∃ f:D.Face,
    f.val=(faceNodes base gap ear s).image (fun x => match x with
      | .origin => origin
      | .inner i => inner i
      | .outer o => D.boundary.owner (Fin.cast boundary_count.symm o))

namespace Physical

variable {D : StrictVoronoiCover} (E : Physical D)

def eval : SiteLabel → Fin D.m
  | .origin => E.origin
  | .inner i => E.inner i
  | .outer o => D.boundary.owner (Fin.cast E.boundary_count.symm o)

def faceOf (s : FaceSource) (hs : faceAvailable E.gap E.ear s) : D.Face :=
  Classical.choose (E.face_exists s hs)

theorem faceOf_nodes (s : FaceSource) (hs : faceAvailable E.gap E.ear s) :
    (E.faceOf s hs).val=(faceNodes E.base E.gap E.ear s).image E.eval :=
  Classical.choose_spec (E.face_exists s hs)

def actualData {T : CheckedInterface} (site : Fin T.centers → SiteLabel)
    (pin : Fin T.pins → Fin 15)
    (hf : FacesGood E.base E.gap E.ear site)
    (hp : ∀ e,endpointGood (pin (T.face.boundary e).1) (site (T.face.boundary e).2)) :
    ActualData D T where
  site := fun i => E.eval (site i)
  face := fun f => E.faceOf (Classical.choose (hf f)) (Classical.choose_spec (hf f)).1
  pin := fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm) (pin i)
  face_mem := by
    intro f j
    rw [E.faceOf_nodes]
    exact Finset.mem_image.mpr ⟨site (T.face.face f j),
      (Classical.choose_spec (hf f)).2 j,rfl⟩
  endpoint := by
    intro e
    have h := hp e
    cases hs : site (T.face.boundary e).2 with
    | origin => simp [hs,endpointGood] at h
    | inner i => simp [hs,endpointGood] at h
    | outer o =>
        simp only [eval]
        apply Certificates.BoundaryPinTransport.endpoint_of_residue
        simpa only [hs,endpointGood,Fin.val_cast,E.boundary_count] using h

theorem actualData_layout {T : CheckedInterface} (S : Scheme T)
    (site : Fin T.centers → SiteLabel) (pin : Fin T.pins → Fin 15)
    (L : Layout 14 T.coordinates T.pins)
    (h : EmbeddingGood S E.base E.gap E.ear site pin L) :
    incidenceCheck (E.actualData site pin h.2.1 h.2.2) S
      (castLayout E.boundary_count.symm L)=true := by
  change layoutCheck (fun i => Fin.cast (congrArg Nat.succ E.boundary_count.symm) (pin i))
    S (castLayout E.boundary_count.symm L)=true
  rw [layoutCheck_cast]
  exact h.1

end Physical
end
end DiskCovering.N22.Lower.Residual.D3Shape
