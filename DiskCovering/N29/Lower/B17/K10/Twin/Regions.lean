module

public import DiskCovering.N29.Lower.B17.K10.Twin.FacePrices
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Regions
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (step)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high holds)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
open scoped BigOperators Classical
abbrev Piece := Bool × Finset F
def core : Finset F:= Finset.univ.filter (fun j=>j.val<12)
def outside : Finset F:=Finset.univ\core
def pieces (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) : List Piece :=
  let outerCore:=core.filter (fun j=>(triple (cell t s j)).all (fun i=>decide (i.val<42)))
  let sectors:=(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.cyclePairs s.rim).flatMap fun (a,b)=>
    let h:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.step a b
    let segment:=((List.range (h+1)).map (fun j=>DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell (a+j))).toFinset
    let sub:=core.filter (fun j=>(triple (cell t s j)).all (fun i=>decide (i∈segment)))
    if h≤1 then [] else [(false,sub),(true,sub)]
  let stars:=[DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.X,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Y].map (fun d=>(false,core.filter (fun j=>(triple (cell t s j)).contains d)))
  [(true,Finset.univ),(true,core),(true,outside),(true,core),(false,outerCore),(false,core)]++sectors++stars

def sign (p : Piece) : ℚ:=if p.1 then -1 else 1
def roof (p : Piece) := if p.1 then ((22-p.2.card:Nat):ℚ)*DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi-DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget else (p.2.card:ℚ)*DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi
def terms (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (p:Piece) := (List.finRange 22).flatMap (fun i=>if i∈p.2 then faceTerms t s i else [])
def acceptable (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (fee : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Rule) (p : Piece) :=
  !fee.exactPrice && decide (roof p≤fee.cost) &&
  DiskCovering.Energy.Schur.Exact.HermitianSchur.check ((DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.times (sign p) (terms t s p))++DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.times (-1) fee.terms)
def check (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) :=
  let src:=pieces t s
  decide (s.regions.length=src.length) && (s.regions.zip src).all (fun v=>acceptable t s v.1 v.2)
def bound (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) := DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank.all (fun t=>if s.left=t.left ∧ s.right=t.right then check t s else true)

noncomputable section
theorem eval_list {ι : Type} (z:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex→Point) (v:ι→DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.QuadForm) (xs:List ι) :
    eval z (xs.flatMap v)=(xs.map (fun i=>eval z (v i))).sum:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>simp only [List.flatMap_cons,List.map_cons,List.sum_cons,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_add,ih]

theorem pay {t : Ticket} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row} {z:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex→Point}
    (fee:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Rule) (p:Piece) (ok : acceptable t s fee p=true)
    (high : ∀j,eval z (faceTerms t s j)≤(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ))
    (total : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget:ℝ)≤∑j:F,eval z (faceTerms t s j)) : fee.holds z:=by
  let cost:=fun j=>eval z (faceTerms t s j)
  obtain ⟨checks,psd⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨regular,cheap⟩:=Bool.and_eq_true_iff.mp checks
  have budget:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ psd z
  rw [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_add,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_times,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_times] at budget
  have eq : eval z (terms t s p)=∑j∈p.2,cost j:=by
    rw [terms,eval_list,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [apply_ite (eval z),eval,cost,Finset.sum_ite_mem,Finset.univ_inter]
  rw [eq] at budget
  have toll:(roof p:ℝ)≤(fee.cost:ℝ):=by exact_mod_cast of_decide_eq_true cheap
  have cap (A:Finset F) : (∑j∈A,cost j)≤(A.card:ℝ)*(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=A) (fun j _=>high j)
  have clear:fee.exactPrice=false:=by simpa using regular
  rw [Form.Rule.holds,clear,ite_eq_right (by decide : ¬false=true)]
  cases b:p.1 with
  | false=>
    have small:=cap p.2
    simp only [sign,roof,b,Bool.false_eq_true,ite_false,Rat.cast_natCast,Rat.cast_mul,Rat.cast_one,Rat.cast_neg] at toll budget
    linarith only [budget,toll,small]
  | true=>
    let rest:Finset F:=Finset.univ\p.2
    have size : rest.card=22-p.2.card:=by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)];rfl
    have other:=cap rest
    have full : (∑j∈rest,cost j)+(∑j∈p.2,cost j)=∑j:F,cost j:=Finset.sum_sdiff (Finset.subset_univ _)
    rw [size] at other
    simp only [sign,roof,b,ite_true,Rat.cast_sub,Rat.cast_natCast,Rat.cast_mul,Rat.cast_one,Rat.cast_neg] at toll budget
    linarith only [budget,toll,other,full,total]

theorem pays {t : Ticket} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row} {z : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex→Point} (yes : check t s=true)
    (high : ∀j,eval z (faceTerms t s j)≤(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ))
    (total : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget:ℝ)≤∑j:F,eval z (faceTerms t s j)) :
    ∀ fee∈s.regions,fee.holds z:=by
  obtain ⟨size,all⟩:=Bool.and_eq_true_iff.mp yes
  intro fee hit
  obtain ⟨j,h,eq⟩:=List.getElem_of_mem hit
  have k:j<(pieces t s).length:=(of_decide_eq_true size) ▸ h
  have mem : (fee,(pieces t s)[j])∈s.regions.zip (pieces t s):=by
    rw [←eq];apply List.mem_iff_getElem.mpr
    refine ⟨j,by rw [List.length_zip];omega,?_⟩;simp
  have fee_ok : acceptable t s fee (pieces t s)[j] = true :=
    List.all_eq_true.mp all (fee,(pieces t s)[j]) mem
  exact pay (t:=t) (s:=s) fee (pieces t s)[j] fee_ok high total
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Regions
