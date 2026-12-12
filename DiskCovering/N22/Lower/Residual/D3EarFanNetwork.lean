module

public import DiskCovering.N22.Lower.Residual.D3TwoFanNetwork
meta import DiskCovering.N22.Lower.Certificates.DataAccess
meta import DiskCovering.N22.Lower.Residual.D3TwoFanNetwork

@[expose] public section

/-!
The actual unique-ear/neighboring-two-fan subnetwork. The four omitted
original owners are retained in the arc ledger. The optional other
neighbor may still have gap two; no unrelated fan is silently truncated.
-/

namespace DiskCovering.N22.Lower.Residual.D3EarFanNetwork

open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi
open DiskCovering.N22.Lower.Certificates Certificates.ActualNetworkTransport Certificates.ArcCertificateTransport Certificates.CombinatorialCoverage
open DiskCovering.N22.Lower.Residual.D3Shape
open scoped BigOperators

abbrev template := Certificates.Catalog.d3EarFan
abbrev scheme := Certificates.ArcCatalog.d3EarFan

def arcAt : Fin 15 → DiskCovering.N22.Lower.Residual.D3TwoFanNetwork.ArcSource :=
  ![.owner 6,.middle 0 0,.owner 0,.middle 1 0,.middle 1 1,.owner 1,
    .gap 2,.owner 2,.gap 3,.owner 3,.gap 4,.owner 4,.gap 5,.owner 5,.gap 6]

def Selected (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) : Prop :=
  ear=some (action7 offset reverse 0) ∧ gap (action7 offset reverse 1)=2 ∧
    ∀ i : Fin 7, (2 : ℕ) ≤ i.val → i.val ≤ 5 → (gap (action7 offset reverse i)).val ≤ 1

instance (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) : Decidable (Selected gap ear offset reverse) := by
  unfold Selected
  infer_instance

def site (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) (c : Fin template.centers) : SiteLabel :=
  if c.val=0 then .origin
  else if hc : c.val<8 then .inner (action7 offset reverse ⟨c.val-1,by omega⟩)
  else if hc : c.val<15 then
    .outer (templateOwner base gap ear offset reverse ⟨c.val-8,by omega⟩)
  else if c.val=15 then .outer (templateMiddle base gap ear offset reverse 0 0)
  else .outer (templateMiddle base gap ear offset reverse 1 (c.val-16))

def pin (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) (i : Fin template.pins) : Fin 15 :=
  DiskCovering.N22.Lower.Residual.D3TwoFanNetwork.pinOf base gap ear offset reverse (arcAt i)

def block (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) (i : Fin template.coordinates) : Finset (Fin 14) :=
  DiskCovering.N22.Lower.Residual.D3TwoFanNetwork.blockOf base gap ear offset reverse (arcAt i)

def zeroPin : Fin template.pins := ⟨0,by decide +kernel⟩

def layout (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) : Layout 14 template.coordinates template.pins :=
  layoutOf (pin base gap ear offset reverse)
    (block base gap ear offset reverse) scheme.pinPrefix (zeroPin) reverse

def source (offset : Fin 7) (reverse : Bool) (f : Fin template.faces) : FaceSource :=
  if hf : f.val<14 then
    let i : Fin 7 := ⟨f.val/2,by omega⟩
    let j := if reverse then previous7 (action7 offset reverse i)
      else action7 offset reverse i
    if f.val%2=0 then .wheel j else .support j
  else if f.val=14 then .fan (action7 offset reverse 0) 0
  else if f.val=15 then .ear (action7 offset reverse 0)
  else .fan (action7 offset reverse 1)
    ⟨if reverse then 2-(f.val-16) else f.val-16,by have h := f.isLt; change f.val<19 at h; split <;> omega⟩

def Good (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) : Prop :=
  layoutCheck (pin base gap ear offset reverse) scheme (layout base gap ear offset reverse)=true ∧
  (∀ f,faceAvailable gap ear (source offset reverse f)) ∧
  (∀ f j,site base gap ear offset reverse (template.face.face f j)∈
    faceNodes base gap ear (source offset reverse f)) ∧
  (∀ e,endpointGood (pin base gap ear offset reverse (template.face.boundary e).1)
    (site base gap ear offset reverse (template.face.boundary e).2))

instance (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) : Decidable (Good base gap ear offset reverse) :=
  decidable_of_iff
    (layoutCheck (pin base gap ear offset reverse) scheme (layout base gap ear offset reverse) = true ∧
      (∀ f, faceAvailable gap ear (source offset reverse f)) ∧
      checkLabels (site base gap ear offset reverse)
        (fun f => faceNodes base gap ear (source offset reverse f)) (pin base gap ear offset reverse) = true)
    (by rw [checkLabels_spec]; rfl)

def check : Bool := decide (∀ gap : Fin 7 → Fin 3,∀ ear : Option (Fin 7),
  Valid gap ear → ∀ offset : Fin 7,∀ reverse : Bool,
    Selected gap ear offset reverse → ∀ base : Fin 14,Good base gap ear offset reverse)

set_option maxHeartbeats 0 in
theorem checked : check = true := by
  have codes : ∀ code : Fin (3^7),
      let gap : Fin 7 → Fin 3 := gapCode code
      ∀ ear : Option (Fin 7), Valid gap ear → ∀ offset : Fin 7, ∀ reverse : Bool,
        Selected gap ear offset reverse → ∀ base : Fin 14, Good base gap ear offset reverse := by
    native_decide
  unfold check
  exact decide_eq_true ((forall_gapCode _).mp codes)

theorem embeddingGood (base : Fin 14) (gap : Fin 7 → Fin 3) (ear : Option (Fin 7))
    (offset : Fin 7) (reverse : Bool) (hv : Valid gap ear)
    (hs : Selected gap ear offset reverse) :
    EmbeddingGood scheme base gap ear (site base gap ear offset reverse)
      (pin base gap ear offset reverse) (layout base gap ear offset reverse) := by
  have checkResult := checked
  unfold check at checkResult
  have h := (of_decide_eq_true checkResult) gap ear hv offset reverse hs base
  refine ⟨h.1,?_,h.2.2.2⟩
  intro f
  exact ⟨source offset reverse f,h.2.1 f,h.2.2.1 f⟩

def selectionCheck : Bool := decide (∀ gap : Fin 7 → Fin 3,∀ e : Fin 7,
  (∃ i,gap i=2) → (∀ i,gap i=2 → i=next7 e ∨ i=previous7 e) →
    ∃ reverse : Bool,Selected gap (some e) e reverse)

theorem selectionChecked : selectionCheck = true := by native_decide

noncomputable section

theorem excludes {D : StrictVoronoiCover} (E : Physical D)
    (offset : Fin 7) (reverse : Bool) (hs : Selected E.gap E.ear offset reverse) : False := by
  have h := embeddingGood E.base E.gap E.ear offset reverse E.valid hs
  let A := E.actualData (site E.base E.gap E.ear offset reverse)
    (pin E.base E.gap E.ear offset reverse) h.2.1 h.2.2
  let L := castLayout E.boundary_count.symm (layout E.base E.gap E.ear offset reverse)
  exact Certificates.ArcCatalog.d3EarFan_excludes A L (E.actualData_layout scheme
    (site E.base E.gap E.ear offset reverse) (pin E.base E.gap E.ear offset reverse)
    (layout E.base E.gap E.ear offset reverse) h)

theorem excludes_adjacent {D : StrictVoronoiCover} (E : Physical D)
    (e : Fin 7) (he : E.ear=some e) (hex : ∃ i,E.gap i=2)
    (hnear : ∀ i,E.gap i=2 → i=next7 e ∨ i=previous7 e) : False := by
  have checkResult := selectionChecked
  unfold selectionCheck at checkResult
  obtain ⟨reverse,hs⟩ := (of_decide_eq_true checkResult) E.gap e hex hnear
  exact excludes E e reverse (by simpa only [he] using hs)

end
end DiskCovering.N22.Lower.Residual.D3EarFanNetwork
