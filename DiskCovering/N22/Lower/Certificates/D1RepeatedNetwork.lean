module

public import DiskCovering.N22.Lower.Certificates.D1DistinctNetwork
meta import DiskCovering.N22.Lower.Certificates.DataAccess
meta import DiskCovering.N22.Lower.Certificates.D1DistinctNetwork

@[expose] public section

/-! The five repeated-owner D1 interfaces. The same physical owner occurs
at both edges incident to inner vertex zero. The seven retained owner arcs
are used once each; their seven omitted intervals contain only six original
owners in total. Zero intervals and an arbitrary boundary cut are included. -/

namespace DiskCovering.N22.Lower.Certificates.D1RepeatedNetwork

open scoped BigOperators
open DiskCovering.N22.Lower.Certificates.ActualNetworkTransport DiskCovering.N22.Lower.Certificates.ArcCertificateTransport DiskCovering.N22.Lower.Certificates.CombinatorialCoverage
open DiskCovering.N22.Lower.Certificates.D1DistinctNetwork

def next7 : Fin 7 → Fin 7 := finRotate 7
def previous7 : Fin 7 → Fin 7 := (finRotate 7).symm
def stepIndex7 (k : ℕ) : Fin 7 := ⟨k%7,Nat.mod_lt _ (by decide)⟩

def ownerRun7 (base : Fin 13) (gap : Fin 7 → Fin 2) : ℕ → Fin 13
  | 0 => base
  | k+1 => advance13 (ownerRun7 base gap k) ((gap (stepIndex7 k)).val+1)

def owner7 (base : Fin 13) (gap : Fin 7 → Fin 2) (i : Fin 7) : Fin 13 :=
  ownerRun7 base gap i.val

theorem owner7_zero (base : Fin 13) (gap : Fin 7 → Fin 2) : owner7 base gap 0=base := rfl

theorem owner7_succ (base : Fin 13) (gap : Fin 7 → Fin 2) (i : Fin 6) :
    owner7 base gap i.succ=advance13 (owner7 base gap i.castSucc) ((gap i.castSucc).val+1) := by
  have hi : stepIndex7 i.val=i.castSucc := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have h := i.isLt; omega)
  simp only [owner7,Fin.val_succ,Fin.val_castSucc,ownerRun7,hi]

theorem owner7_of_successive (v : Fin 7 → Fin 13) (gap : Fin 7 → Fin 2)
    (hrec : ∀ i : Fin 6,v i.succ=advance13 (v i.castSucc) ((gap i.castSucc).val+1)) :
    ∀ i,v i=owner7 (v 0) gap i := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [owner7_succ,← ih]; exact hrec i

def edgeOwnerIndex (i : Fin 8) : Fin 7 := ⟨i.val%7,Nat.mod_lt _ (by decide)⟩

def faceNodes (base : Fin 13) (gap : Fin 7 → Fin 2) (ear : Fin 8) :
    FaceSource → Finset SiteLabel
  | .support i => {.outer (owner7 base gap (edgeOwnerIndex i)),.inner i,.inner (next8 i)}
  | .ear => {.inner ear,.inner (previous8 ear),.inner (next8 ear)}
  | .zeroFan _ => ∅

def templateOwner (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (i : Fin 7) : Fin 13 := owner7 base gap (action7 0 reverse i)

def segmentOwner (s : Fin 14) : Fin 7 := ⟨s.val/2,by have h := s.isLt; omega⟩

def segmentBlock (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (s : Fin 14) : Finset (Fin 13) :=
  let i := segmentOwner s
  let j := if reverse then previous7 (action7 0 reverse i) else i
  if s.val%2=0 then {templateOwner base gap reverse i}
  else if gap j=0 then ∅ else {advance13 (owner7 base gap j) 1}

def segmentPin (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (s : Fin 14) : Fin 14 :=
  let o := templateOwner base gap reverse (segmentOwner s)
  if reverse then (if s.val%2=0 then o.succ else o.castSucc)
  else if s.val%2=0 then o.castSucc else o.succ

theorem dimensions (row : Fin 5) :
    (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).coordinates=14 ∧
    (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins=14 ∧
    (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).centers=15 ∧
    (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).faces=9 := by fin_cases row <;> exact ⟨rfl,rfl,rfl,rfl⟩

def coordinateLabel (row : Fin 5)
    (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).coordinates) : Fin 14 :=
  Fin.cast (dimensions row).1 i

def pinLabel (row : Fin 5) (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins) : Fin 14 :=
  Fin.cast (dimensions row).2.1 i

def pin (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins) : Fin 14 :=
  segmentPin base gap reverse (pinLabel row i)

def zeroPin (row : Fin 5) : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins :=
  ⟨0,by rw [(dimensions row).2.1]; decide +kernel⟩

def layout (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2) (reverse : Bool) :
    Layout 13 (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).coordinates
      (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins :=
  DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutOf (pin row base gap reverse)
    (fun i => segmentBlock base gap reverse (coordinateLabel row i)) (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Repeated row)).pinPrefix (zeroPin row) reverse

def site (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (i : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).centers) : SiteLabel :=
  if hi : i.val<8 then .inner (action8 0 reverse ⟨i.val,hi⟩)
  else .outer (templateOwner base gap reverse ⟨i.val-8,by
    have hc := (dimensions row).2.2.1
    have h := i.isLt
    omega⟩)

def source (row : Fin 5) (reverse : Bool)
    (f : Fin (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).faces) : FaceSource :=
  if hf : f.val<8 then
    .support (if reverse then previous8 (action8 0 reverse ⟨f.val,hf⟩)
      else action8 0 reverse ⟨f.val,hf⟩)
  else .ear

def good (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2) (reverse : Bool) : Prop :=
  let T := DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)
  DiskCovering.N22.Lower.Certificates.ArcCertificateTransport.layoutCheck (pin row base gap reverse)
    (DiskCovering.N22.Lower.Certificates.ArcSelections.get (.d1Repeated row)) (layout row base gap reverse)=true ∧
  (∀ f j,site row base gap reverse (T.face.face f j)∈
    faceNodes base gap (action8 0 reverse (repeatedEar row)) (source row reverse f)) ∧
  (∀ e,endpointGood (pin row base gap reverse (T.face.boundary e).1)
    (site row base gap reverse (T.face.boundary e).2))

instance (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2) (reverse : Bool) :
    Decidable (good row base gap reverse) := by unfold good; infer_instance

def check (row : Fin 5) : Bool := decide (∀ gap : Fin 7 → Fin 2,
  (∑ i,(gap i).val)=6 → ∀ base : Fin 13,∀ reverse : Bool,good row base gap reverse)

set_option maxHeartbeats 0 in
private theorem allChecked : ∀ row : Fin 5, check row = true := by native_decide

theorem checked (row : Fin 5) : check row = true := allChecked _

theorem checked0 : check 0 = true := checked 0

theorem checked1 : check 1 = true := checked 1

theorem checked2 : check 2 = true := checked 2

theorem checked3 : check 3 = true := checked 3

theorem checked4 : check 4 = true := checked 4

theorem good_of_sum (row : Fin 5) (base : Fin 13) (gap : Fin 7 → Fin 2)
    (reverse : Bool) (hsum : (∑ i,(gap i).val)=6) : good row base gap reverse := by
  have h := checked row
  unfold check at h
  exact (of_decide_eq_true h) gap hsum base reverse

end DiskCovering.N22.Lower.Certificates.D1RepeatedNetwork
