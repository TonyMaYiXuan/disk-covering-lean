module

public import DiskCovering.N22.Lower.Certificates.ArcSelections
public import DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.N22.Lower.Certificates.DataAccess
meta import DiskCovering.N22.Lower.Certificates.ArcSelections
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
The nine D1 interfaces as subconfigurations of an actual ordered annulus.
The finite checks retain original owner labels, every selected face, and
the original endpoint chain. They quantify over all zero/one gap words,
all thirteen boundary cuts, and both orientations. No point is optimized
or identified by this relabeling.
-/

namespace DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N22.Lower.Certificates.ActualNetworkTransport DiskCovering.N22.Lower.Certificates.ArcCertificateTransport DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles

def next8 : Fin 8 → Fin 8 := finRotate 8
def previous8 : Fin 8 → Fin 8 := (finRotate 8).symm
def advance13 (o : Fin 13) (k : ℕ) : Fin 13 := (finRotate 13)^[k] o
def stepIndex (k : ℕ) : Fin 8 := ⟨k%8,Nat.mod_lt _ (by decide)⟩

def ownerRun (base : Fin 13) (gap : Fin 8 → Fin 2) : ℕ → Fin 13
  | 0 => base
  | k+1 => advance13 (ownerRun base gap k) ((gap (stepIndex k)).val+1)

def owner (base : Fin 13) (gap : Fin 8 → Fin 2) (i : Fin 8) : Fin 13 :=
  ownerRun base gap (i.val+1)

theorem owner_zero (base : Fin 13) (gap : Fin 8 → Fin 2) :
    owner base gap 0=advance13 base ((gap 0).val+1) := rfl

theorem owner_succ (base : Fin 13) (gap : Fin 8 → Fin 2) (i : Fin 7) :
    owner base gap i.succ=advance13 (owner base gap i.castSucc) ((gap i.succ).val+1) := by
  have hi : stepIndex (i.val+1)=i.succ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have h := i.isLt; omega)
  simp only [owner,Fin.val_succ,Fin.val_castSucc,ownerRun,hi]

/-- A support word is determined by its actual cyclic step equations and
one original owner. This avoids enumerating arbitrary maps into Fin 13. -/
theorem owner_of_recurrence (v : Fin 8 → Fin 13) (gap : Fin 8 → Fin 2)
    (hrec : ∀ i,v i=advance13 (v (previous8 i)) ((gap i).val+1)) :
    ∀ i,v i=owner (v 7) gap i := by
  intro i
  induction i using Fin.induction with
  | zero =>
      have hp : previous8 0=7 := by decide +kernel
      simpa only [owner_zero,hp] using hrec 0
  | succ i ih =>
      have hp : previous8 i.succ=i.castSucc := by
        have h : ∀ j : Fin 7,previous8 j.succ=j.castSucc := by decide +kernel
        exact h i
      rw [owner_succ,← ih,← hp]
      exact hrec i.succ

inductive SiteLabel where
  | inner : Fin 8 → SiteLabel
  | outer : Fin 13 → SiteLabel
  deriving DecidableEq

inductive FaceSource where
  | support : Fin 8 → FaceSource
  | ear
  | zeroFan : Fin 8 → FaceSource
  deriving DecidableEq

def faceNodes (base : Fin 13) (gap : Fin 8 → Fin 2) (ear : Fin 8) :
    FaceSource → Finset SiteLabel
  | .support i => {.outer (owner base gap i),.inner i,.inner (next8 i)}
  | .ear => {.inner ear,.inner (previous8 ear),.inner (next8 ear)}
  | .zeroFan i => {.inner i,.outer (owner base gap (previous8 i)),.outer (owner base gap i)}

def faceAvailable (gap : Fin 8 → Fin 2) : FaceSource → Prop
  | .support _ => True
  | .ear => True
  | .zeroFan i => gap i=0

instance (gap : Fin 8 → Fin 2) (f : FaceSource) : Decidable (faceAvailable gap f) := by
  cases f <;> unfold faceAvailable <;> infer_instance

def selectedZeros (row : Fin 9) (offset : Fin 8) (reverse : Bool)
    (gap : Fin 8 → Fin 2) : Prop :=
  ∀ i∈d1Zeros row,gap (action8 offset reverse i)=0

instance (row : Fin 9) (offset : Fin 8) (reverse : Bool) (gap : Fin 8 → Fin 2) :
    Decidable (selectedZeros row offset reverse gap) := by unfold selectedZeros; infer_instance

def retained (row : Fin 9) : List (Fin 16) :=
  (List.finRange 16).filter fun i =>
    !decide (i.val%2=1 ∧ (⟨i.val/2,by have h := i.isLt; omega⟩ : Fin 8)∈d1Zeros row)

theorem retained_length (row : Fin 9) :
    (retained row).length=(DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).coordinates ∧
    (retained row).length=(DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins := by
  fin_cases row <;> decide +kernel

def segmentAt (row : Fin 9) (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).coordinates) : Fin 16 :=
  (retained row).get ⟨i.val,by rw [(retained_length row).1]; exact i.isLt⟩

def pinSegmentAt (row : Fin 9) (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins) : Fin 16 :=
  (retained row).get ⟨i.val,by rw [(retained_length row).2]; exact i.isLt⟩

def segmentVertex (s : Fin 16) : Fin 8 := ⟨s.val/2,by have h := s.isLt; omega⟩

def templateOwner (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) (i : Fin 8) : Fin 13 :=
  owner base gap (if reverse then previous8 (action8 offset reverse i)
    else action8 offset reverse i)

def segmentBlock (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) (s : Fin 16) : Finset (Fin 13) :=
  let i := segmentVertex s
  if s.val%2=0 then {templateOwner base gap offset reverse (previous8 i)}
  else if gap (action8 offset reverse i)=0 then ∅
  else {advance13 (owner base gap (previous8 (action8 offset reverse i))) 1}

def segmentPin (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) (s : Fin 16) : Fin 14 :=
  let o := templateOwner base gap offset reverse (previous8 (segmentVertex s))
  if reverse then (if s.val%2=0 then o.succ else o.castSucc)
  else if s.val%2=0 then o.castSucc else o.succ

def pin (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool)
    (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins) : Fin 14 :=
  segmentPin base gap offset reverse (pinSegmentAt row i)

def zeroPin (row : Fin 9) : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins :=
  ⟨0,by fin_cases row <;> decide +kernel⟩

def layout (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) :
    Layout 13 (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).coordinates
      (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins :=
  DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutOf (pin row base gap offset reverse)
    (fun i => segmentBlock base gap offset reverse (segmentAt row i)) (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Distinct row)).pinPrefix (zeroPin row) reverse

def site (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool)
    (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).centers) : SiteLabel :=
  if hi : i.val<8 then .inner (action8 offset reverse ⟨i.val,hi⟩)
  else .outer (templateOwner base gap offset reverse ⟨i.val-8,by
    have hc : (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).centers=16 := by fin_cases row <;> rfl
    have h := i.isLt
    omega⟩)

def zeroAt (row : Fin 9) (k : ℕ) : Fin 8 :=
  if k=0 then 0 else if k=1 then (if row.val<4 then 1 else 2) else 5

def source (row : Fin 9) (offset : Fin 8) (reverse : Bool)
    (f : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).faces) : FaceSource :=
  if hf : f.val<8 then
    .support (if reverse then previous8 (action8 offset reverse ⟨f.val,hf⟩)
      else action8 offset reverse ⟨f.val,hf⟩)
  else if f.val=8 then .ear
  else .zeroFan (action8 offset reverse (zeroAt row (f.val-9)))

def endpointGood (p : Fin 14) : SiteLabel → Prop
  | .inner _ => False
  | .outer o => p.val%13=o.val ∨ p.val%13=(o.val+1)%13

instance (p : Fin 14) (s : SiteLabel) : Decidable (endpointGood p s) := by
  cases s <;> unfold endpointGood <;> infer_instance

def good (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) : Prop :=
  let T := DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)
  DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutCheck (pin row base gap offset reverse)
    (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Distinct row)) (layout row base gap offset reverse)=true ∧
  (∀ f,faceAvailable gap (source row offset reverse f)) ∧
  (∀ f j,site row base gap offset reverse (T.face.face f j)∈
    faceNodes base gap (action8 offset reverse (d1Ear row)) (source row offset reverse f)) ∧
  (∀ e,endpointGood (pin row base gap offset reverse (T.face.boundary e).1)
    (site row base gap offset reverse (T.face.boundary e).2))

instance (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) : Decidable (good row base gap offset reverse) := by
  unfold good
  infer_instance

def check (row : Fin 9) : Bool := decide (∀ gap : Fin 8 → Fin 2,
  (∑ i,(gap i).val)=5 → ∀ base : Fin 13,∀ offset : Fin 8,∀ reverse : Bool,
    selectedZeros row offset reverse gap → good row base gap offset reverse)

set_option maxHeartbeats 0 in
private theorem allChecked : ∀ row : Fin 9, check row = true := by native_decide

theorem checked (row : Fin 9) : check row = true := allChecked _

theorem checked0 : check 0 = true := checked 0

theorem checked1 : check 1 = true := checked 1

theorem checked2 : check 2 = true := checked 2

theorem checked3 : check 3 = true := checked 3

theorem checked4 : check 4 = true := checked 4

theorem checked5 : check 5 = true := checked 5

theorem checked6 : check 6 = true := checked 6

theorem checked7 : check 7 = true := checked 7

theorem checked8 : check 8 = true := checked 8

theorem good_of_selected (row : Fin 9) (base : Fin 13) (gap : Fin 8 → Fin 2)
    (offset : Fin 8) (reverse : Bool) (hsum : (∑ i,(gap i).val)=5)
    (hzero : selectedZeros row offset reverse gap) : good row base gap offset reverse := by
  have h := checked row
  unfold check at h
  exact (of_decide_eq_true h) gap hsum base offset reverse hzero

end DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
