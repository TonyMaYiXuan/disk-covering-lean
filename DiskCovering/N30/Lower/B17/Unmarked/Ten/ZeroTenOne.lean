module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.OneBox.Zero10OneBox
meta import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.OneBox.Zero10OneBox

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.BareCollar Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast
def catalog:=Certificates.Ten.Zero10OneCapRates.catalog
def catalogArr:=catalog.toArray
def index:=book catalog
def core (m : Fin 1976) := triangles 13 (ten m)
def circuit (b : Model.ZeroBoxRows.Box):=decide (b.model<1976) && Model.ZeroBoxRows.check 10 (core (b.model:Fin 1976)) b

set_option maxRecDepth 200000 in
private theorem circuits : Certificates.Ten.OneBox.Zero10OneBox.rows.all circuit=true:=by native_decide

def localPay (m : Fin 1976) (w : Code 10):=
  offer catalog index (ten m) w (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m).1 (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m).2 (capsList 10 (ten m)) (alignments w)
def scan (m : Fin 1976) :=
  if (shellCaps 10 (ten m)).card=1 ∧ (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m).2<368/100 then
    (digits 10 17).all fun ds=>
      let w:Code 10:=digitCode ds
      if DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.valid m w then
        localPay m w || DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted Certificates.Ten.OneBox.Zero10OneBox.rows m.val (core m) w else true
  else true

def scanFast (m : Fin 1976) :=
  let fs:=ten m
  let f:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m
  if (shellCaps 10 fs).card=1 ∧ f.2<368/100 then
    let cs:=capsList 10 fs
    let c:=core m
    let inc:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.incTable m
    let adj:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.adjTable m
    DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.words10Aligned.all fun wa=>
      if DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.validFast inc adj wa.1 then
        (requests index cs wa.2).any (available catalogArr fs wa.1 f.1 f.2) ||
        DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted Certificates.Ten.OneBox.Zero10OneBox.rows m.val c wa.1
      else true
  else true

private theorem scanFast_eq_scan (m : Fin 1976) : scanFast m=scan m:=by
  simp only [scanFast,scan,localPay,offer,catalogArr,DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.words10Aligned,List.all_map,Function.comp_def,DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.validFast_eq,decide_eq_true_eq]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem allFast : ∀m : Fin 1976,scanFast m=true:=by native_decide

theorem all : ∀m : Fin 1976,scan m=true:=fun m=>(scanFast_eq_scan m).symm.trans (allFast m)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0) {m : Fin 1976}
    {p : Whole.Ten.TenContours.Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
    (bound : ∀i,advance w i≤2) (one : (shellCaps 10 (ten m)).card=1) : False:=by
  let move:=Whole.Ten.TenLowMount.motion p
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  have atlas:=ten_atlas m
  by_cases high:368/100≤(DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m).2
  · exact DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit.excluded M P hk move N atlas (by decide) hm hb whole S none high
  have chk:=all m
  rw [scan,ite_eq_left ⟨one,lt_of_not_ge high⟩] at chk
  have un : w.ear=Option.none:=by have h:=A.word.flag;cases e:w.ear <;> simp_all
  obtain ⟨ds,mem,same⟩:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.words w A.word.total un bound
  have row:=List.all_eq_true.mp chk ds mem
  simp only [same,ite_eq_left (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.physical M P hk three hm hb whole A none)] at row
  rcases Bool.or_eq_true_iff.mp row with short|box
  · obtain ⟨axis,r,hit,fit⟩:=offer_sound catalog index (ten m) w _ _ short
    have live:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.ten_paid (List.mem_append_left Certificates.Ten.Zero10MultiCapRates.catalog hit)
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.physical M P hk hb whole (Or.inl rfl) hm S none A.low move N atlas A.word axis r fit live.1 live.2
  · obtain ⟨b,used,key,path⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.accepted_sound _ _ _ _ box
    have paid:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp circuits b used)).2
    have eq:(b.model:Fin 1976)=m:=Fin.ext (by simp [key])
    rw [eq] at paid
    exact Model.ZeroBoxMesh.physical M P hk hb move (Whole.Ten.TenLowMount.name M P hk three p) hm none (Whole.Ten.TenLowMount.source m)
      A.centerFaces (Whole.Ten.TenLowMount.shellName M P hk three p) w A.mesh (core m)
      (DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.there (Whole.Ten.TenLowMount.source m)) b paid path

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne
