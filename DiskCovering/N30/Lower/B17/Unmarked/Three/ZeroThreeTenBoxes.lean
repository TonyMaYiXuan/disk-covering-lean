module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingletons
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingletons

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenBoxes
open DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Model.ZeroBoxRows DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open Leaves.K9.LeafNineTariff
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def boxes:=Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes.rows++Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes.rows
def arr:=boxes.toArray
abbrev core := Certificates.Ten.ThreeSingleBoxes.BoxCheck.core
abbrev certified := Certificates.Ten.ThreeSingleBoxes.BoxCheck.certified

private theorem prices : boxes.all certified=true:=by
  have hcf : certified = Certificates.Ten.ThreeSingleBoxes.BoxCheck.certifiedFast :=
    funext (fun b => (Certificates.Ten.ThreeSingleBoxes.BoxCheck.certifiedFast_eq b).symm)
  rw [hcf, boxes, List.all_append, Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingleBoxes.verified,
    Certificates.Ten.ThreeBareBoxes.Zero10ThreeBareBoxes.verified]
  rfl

def interval (b : Box) (j : Nat) :=
  let l:=b.lo.getD j 100;let h:=b.hi.getD j 0
  (List.range (h+1-l)).map (l+·)

def prefixes (b : Box) :=
  (interval b 1).flatMap fun a=>(interval b 2).flatMap fun c=>
    (interval b 3).flatMap fun d=>(interval b 4).map fun e=>[a,c,d,e]

def index : Std.HashMap (Nat×List Nat) (List Nat) := boxes.zipIdx.foldl (fun ht (b,j)=>
  (prefixes b).foldl (fun h p=>
    let key:=(b.model,p)
    h.insert key (j::h.getD key [])) ht) {}

def accepted (m : Fin 1976) (w : Code 10) :=
  let pref:=((List.ofFn (advance w)).scanl (·+·) 0).drop 1 |>.take 4
  (index.getD (m.val,pref) []).any fun i=>arr[i]?.any fun b=>
    decide (b.model=m.val) && DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.admissible (core m) w b

def digits (w : Code 10) := List.ofFn (advance w)
def special (m : Fin 1976) (w : Code 10) := decide (m.val=1975) &&
  Certificates.Ten.ThreeSingleBoxes.Zero10ThreeSingletons.bank.any (DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree.physicalCheck m (digits w))

theorem identity (w : Code 10) (no : w.ear=none) : digitCode (digits w)=w:=by
  have step (j : Fin 10) : (digitCode (digits w)).step j=w.step j:=by
    apply Fin.ext
    fin_cases j <;> simp [digitCode,digits,advance]
  cases w with
  | mk st e=>
    change e=Option.none at no
    subst e
    exact congrArg (fun f=>Rings.RingMesh.Code.mk f none) (funext step)

theorem pays {m : Fin 1976} {w : Code 10} (ok : accepted m w=true) :
    ∃b,check 10 (core m) b=true ∧ Model.ZeroBoxMesh.lifts w (core m) b=true:=by
  obtain ⟨i,_,yes⟩:=List.any_eq_true.mp ok
  cases hit:arr[i]? with
  | none=>simp [hit] at yes
  | some b=>
    have pass : (decide (b.model=m.val) && DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.admissible (core m) w b)=true:=by simpa [hit] using yes
    obtain ⟨same,paths⟩:=Bool.and_eq_true_iff.mp pass
    have sm:b.model=m.val:=of_decide_eq_true same
    have key : (b.model:Fin 1976)=m:=Fin.ext (by simp [sm])
    have addr:boxes[i]?=some b:=by simpa [arr] using hit
    have checked:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp prices _ (List.mem_of_getElem? addr))).2
    rw [key] at checked
    exact ⟨b,checked,(Bool.and_eq_true_iff.mp paths).2⟩

def test (m : Fin 1976) := if (shellCaps 10 (ten m)).card≤1 then
  (remaining m).all (fun e=>accepted m e.word || special m e.word) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem complete : ∀m : Fin 1976,test m=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) (small : (shellCaps 10 (ten m)).card≤1) : False:=by
  obtain ⟨e,mem,same⟩:=DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain.physical M P hk threeCount hm hb whole S none K
  have all:=complete m
  rw [test,ite_eq_left small] at all
  have use:=List.all_eq_true.mp all e mem
  rw [same] at use
  rcases Bool.or_eq_true_iff.mp use with h|h
  · obtain ⟨b,paid,path⟩:=pays h
    exact Model.ZeroBoxMesh.physical M P hk hb (Whole.Ten.TenLowMount.motion f) (Whole.Ten.TenLowMount.name M P hk threeCount f)
      hm none (Whole.Ten.TenLowMount.source m) K.centerFaces (Whole.Ten.TenLowMount.shellName M P hk threeCount f) w K.mesh
      (core m) (DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup.there (Whole.Ten.TenLowMount.source m)) b paid path
  · obtain ⟨t,_,paid⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    have ear:w.ear=Option.none:=by have h:=K.word.flag;cases mark:w.ear <;> simp_all
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree.physical M P hk threeCount hm hb whole ((identity w ear).symm ▸ K) S none t paid

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenBoxes
