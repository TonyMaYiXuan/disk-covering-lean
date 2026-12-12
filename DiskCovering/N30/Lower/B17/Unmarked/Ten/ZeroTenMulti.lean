module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree
meta import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.BareCollar
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def rates:=Certificates.Ten.Zero10MultiCapRates.catalog
def ratesArr:=rates.toArray
def index:=book rates
def words10Aligned : List (Code 10 × List (Motion 10 × Nat)) :=
  (digits 10 17).map fun ws => let w : Code 10 := digitCode ws; (w, alignments w)

def fee (m : Fin 1976) :=
  let i:=find 10 (ten m)
  (DiskCovering.N30.Lower.B17.BareCollar.debit (bare i).val,joint i)

def requested (m : Fin 1976) (w : Code 10) :=
  offer rates index (ten m) w (fee m).1 (fee m).2 (capsList 10 (ten m)) (alignments w)

def scan (m : Fin 1976) : Bool:=
  if 2≤(shellCaps 10 (ten m)).card ∧ (fee m).2<368/100 then
    (digits 10 17).all fun ws=>
      let w:Code 10:=digitCode ws
      if DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.valid m w then requested m w else true
  else true

def validFast (inc : Array Nat) (adj : Array Bool) (w : Code 10) : Bool :=
  let deg (x : Fin 13) : Nat := inc.getD x.val 0 + (if x.val < 10 then Rings.RingMesh.advance w (x.val : Fin 10) + 1 else 0)
  (List.finRange 10).all (fun j => decide (4 ≤ deg (Rings.RingRows.shellLabel j))) &&
  (List.finRange 13).any (fun i => decide (deg i ≤ 5)) &&
  (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
    !(adj.getD (i.val * 10 + j.val) false) ||
    !(decide (deg (Rings.RingRows.shellLabel i) = 4) && decide (deg (Rings.RingRows.shellLabel j) = 4))))

def incTable (m : Fin 1976) : Array Nat :=
  let ts := Whole.Ten.TenLowMount.source m
  Array.ofFn (fun x : Fin 13 => DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.incidence ts x)

def adjTable (m : Fin 1976) : Array Bool :=
  let ts := Whole.Ten.TenLowMount.source m
  Array.ofFn (fun p : Fin 100 =>
    decide (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.occurs ts
      (Rings.RingRows.shellLabel (k:=10) ⟨p.val / 10, by omega⟩)
      (Rings.RingRows.shellLabel (k:=10) ⟨p.val % 10, by omega⟩)))

theorem validFast_eq (m : Fin 1976) (w : Code 10) :
    validFast (incTable m) (adjTable m) w = decide (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.valid m w) := by
  have hdeg : ∀ x : Fin 13,
      (incTable m).getD x.val 0 + (if x.val < 10 then Rings.RingMesh.advance w (x.val : Fin 10) + 1 else 0) =
      DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.degree m w x := fun x => by
    unfold incTable DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.degree
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left x.isLt, Option.getD_some]
  have hadj : ∀ i j : Fin 10,
      (adjTable m).getD (i.val * 10 + j.val) false =
      decide (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.occurs (Whole.Ten.TenLowMount.source m)
        (Rings.RingRows.shellLabel i) (Rings.RingRows.shellLabel j)) := fun i j => by
    have hlt : i.val * 10 + j.val < 100 := by omega
    have hdiv : (i.val * 10 + j.val) / 10 = i.val := by omega
    have hmod : (i.val * 10 + j.val) % 10 = j.val := by omega
    unfold adjTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
    have hi : (⟨(i.val * 10 + j.val) / 10, by omega⟩ : Fin 10) = i := Fin.ext hdiv
    have hj : (⟨(i.val * 10 + j.val) % 10, by omega⟩ : Fin 10) = j := Fin.ext hmod
    rw [hi, hj]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold validFast DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.valid
  simp only [hdeg, hadj, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_implies, true_and, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun i j ho h4 => ?_⟩
    rcases h3 i j with hno | hna
    · exact hno ho
    · rcases hna with hni | hnj
      · exact hni h4.1
      · exact hnj h4.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun i j => ?_⟩
    by_cases ho : DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.occurs (Whole.Ten.TenLowMount.source m)
        (Rings.RingRows.shellLabel i) (Rings.RingRows.shellLabel j)
    · right
      by_cases h4i : DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.degree m w (Rings.RingRows.shellLabel i) = 4
      · exact Or.inr fun h4j => h3 i j ho ⟨h4i, h4j⟩
      · exact Or.inl h4i
    · exact Or.inl ho

def scanFast (m : Fin 1976) : Bool:=
  let fs:=ten m
  let f:=fee m
  if 2≤(shellCaps 10 fs).card ∧ f.2<368/100 then
    let cs:=capsList 10 fs
    let inc:=incTable m
    let adj:=adjTable m
    words10Aligned.all fun wa=>
      if validFast inc adj wa.1 then
        (requests index cs wa.2).any (available ratesArr fs wa.1 f.1 f.2)
      else true
  else true

private theorem scanFast_eq_scan (m : Fin 1976) : scanFast m=scan m:=by
  simp only [scanFast,scan,requested,offer,ratesArr,words10Aligned,List.all_map,Function.comp_def,validFast_eq,decide_eq_true_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem paidFast : ∀m : Fin 1976,scanFast m=true:=by native_decide

private theorem paid : ∀m : Fin 1976,scan m=true:=fun m=>(scanFast_eq_scan m).symm.trans (paidFast m)

theorem words {k : ℕ} [NeZero k] (w : Code k) (sum : (∑i,advance w i)=17) (no : w.ear=Option.none)
    (bound : ∀i,advance w i≤2) :
    ∃ws∈digits k 17,digitCode ws=w:=by
  let ws:=List.ofFn (advance w)
  have digit : ws∈digits k 17:=by
    have small : ∀d∈ws,d≤2:=by intro d h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact bound i
    simpa only [ws,List.length_ofFn,List.sum_ofFn,sum] using digits_mem ws small
  refine ⟨ws,digit,?_⟩
  have read (i : Fin k) : ws.getD i.val 0=advance w i:=by simp [ws,List.getD_eq_getElem?_getD,i.isLt]
  cases w with
  | mk step ear=>
    change ear=Option.none at no
    subst ear
    have exactStep : (fun i : Fin k=>(ws.getD i.val 0:Fin 4))=step:=by
      funext i;apply Fin.ext;simp only [read,advance,Fin.val_natCast,Nat.mod_eq_of_lt (step i).isLt]
    simp only [digitCode,exactStep]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears D=0) {m : Fin 1976}
    {p : Whole.Ten.TenContours.Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
    (bound : ∀i,advance w i≤2) (multi : 2≤(shellCaps 10 (ten m)).card) : False:=by
  let motion:=Whole.Ten.TenLowMount.motion p
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  have atlas:=ten_atlas m
  by_cases high:368/100≤(fee m).2
  · exact DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit.excluded M P hk motion N atlas (by decide) hm hb whole S none high
  have live : (fee m).2<368/100:=lt_of_not_ge high
  have chk:=paid m
  rw [scan,ite_eq_left ⟨multi,live⟩] at chk
  have un : w.ear=Option.none:=by have h:=A.word.flag;cases e:w.ear <;> simp_all
  obtain ⟨body,mem,same⟩:=words w A.word.total un bound
  have row:=List.all_eq_true.mp chk body mem
  simp only [same,ite_eq_left (DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.physical M P hk three hm hb whole A none)] at row
  obtain ⟨axis,r,hit,fit⟩:=offer_sound rates index (ten m) w _ _ row
  have price:=List.all_eq_true.mp Certificates.Ten.Zero10MultiCapRates.verified r hit
  have legal:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapCatalog.ten_paid (List.mem_append_right Certificates.Ten.Zero10OneCapRates.catalog hit)
  exact DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.physical M P hk hb whole (Or.inl rfl) hm S none A.low motion N atlas A.word axis r fit legal.1 price

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti
