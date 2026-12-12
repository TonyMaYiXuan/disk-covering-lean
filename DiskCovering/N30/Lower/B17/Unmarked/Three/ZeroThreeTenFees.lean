module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBalanced
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFees
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

/-- Place a representative back into the numbered shell of the original central disk. -/
def original (v : List Nat) (s : Motion 10) : Code 10:=
  ⟨fun j=>(digitCode v).step (s.rimEquiv.symm j),none⟩

theorem undo (w : Code 10) (no : w.ear=none) (s : Motion 10) :
    original (movingWord w s) s=w:=by
  have step (j : Fin 10) :
      (digitCode (movingWord w s)).step (s.rimEquiv.symm j)=w.step j:=by
    apply Fin.ext
    have eq:=readWord w s (s.rimEquiv.symm j)
    rw [←site_equiv,s.rimEquiv.apply_symm_apply] at eq
    exact eq
  cases w with
  | mk st e=>
    change e=none at no
    subst e
    change Rings.RingMesh.Code.mk _ none=Rings.RingMesh.Code.mk st none
    rw [funext step]

def catalog:=Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees.rows
def array:=catalog.toArray
def index : Std.HashMap Nat (List Nat):=catalog.zipIdx.foldl (fun h (p,i)=>
  let spelling:=signature p.widths
  h.insert spelling (i::h.getD spelling [])) {}

/-- The indexed tariff is verified once on its own 88-coordinate network. Each use
below checks the actual rotation, every named cap face and both available deficits. -/
structure Quote where
  row : Nat
  axis : Motion 10
  caps : List Cell
  base : ℚ
  collar : ℚ

def quotes (w : Code 10) (v : List Nat) : List Quote:=
  let name:=signature v
  (rotations 10).flatMap fun axis=>
    if movingWord w axis=v then
      (index.getD name []).filterMap fun i=>do
        let r←array[i]?
        guard (decide (∀j,advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code r) j=advance w (axis.site j)))
        return ⟨i,axis,r.caps.map (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.lift axis),(r.baseTax:ℚ)/10000,(r.collarTax:ℚ)/10000⟩
    else []

def use (fs : Cells) (b j : ℚ) (p : Quote) := decide (p.base≤b ∧ p.collar≤j ∧ ∀f∈p.caps,f∈fs)

theorem price_of {w : Code 10} {v : List Nat} {fs : Cells} {p : Quote}
    (atRow : p∈quotes w v)
    (paid : use fs (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find 10 fs)).val)
      (DiskCovering.N30.Lower.B17.BareCollar.joint (find 10 fs)) p=true) :
    ∃r∈catalog,DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.fits fs w p.axis r:=by
  obtain ⟨s,_,used⟩:=List.mem_flatMap.mp atRow
  by_cases eq:movingWord w s=v
  · rw [ite_eq_left eq] at used
    obtain ⟨i,_,h⟩:=List.mem_filterMap.mp used
    cases addr:array[i]? with
    | none=>simp [addr] at h
    | some r=>
      have tag : catalog[i]?=some r:=by simpa [array] using addr
      by_cases good : ∀j,advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code r) j=advance w (s.site j)
      · have same : (⟨i,s,r.caps.map (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.lift s),(r.baseTax:ℚ)/10000,
            (r.collarTax:ℚ)/10000⟩ : Quote)=p:=by simpa [addr,good] using h
        subst p
        obtain ⟨b,j,faces⟩:=of_decide_eq_true paid
        exact ⟨r,List.mem_of_getElem? tag,good,fun t h=>faces _ (List.mem_map.mpr ⟨t,h,rfl⟩),b,j⟩
      · simp [addr,good] at h
  · simp [eq] at used

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w)
    (v : List Nat) (p : Quote) (atRow : p∈quotes w v) :
    use (ten m) (Ten.ZeroTenMulti.fee m).1 (Ten.ZeroTenMulti.fee m).2 p=false:=by
  cases e:use (ten m) (Ten.ZeroTenMulti.fee m).1 (Ten.ZeroTenMulti.fee m).2 p with
  | false=>rfl
  | true=>
    obtain ⟨r,mem,fit⟩:=price_of atRow e
    have paid:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp Certificates.Ten.ThreeCapFees.Zero10ThreeCapFees.verified r mem)
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.physical M P hk hb whole (Or.inl rfl) hm S none K.low (Whole.Ten.TenLowMount.motion f)
      (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk threeCount K) (ten_atlas m) K.word p.axis r fit
      (of_decide_eq_true paid.1) paid.2)

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFees
