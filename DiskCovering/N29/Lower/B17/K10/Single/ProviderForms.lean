module

public import DiskCovering.N29.Lower.B17.K10.Single.PairForm
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers
open Geometry.Basic (cross)
open DiskCovering.Exact.Certificate
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped Fin.NatCast
abbrev Node:=Fin 60
abbrev Polynomial:=Terms 60
structure Rule where
  equality : Bool
  cost : ℚ
  terms : Polynomial
  deriving Inhabited
structure Book where
  key : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell
  swap : Bool
  event : Nat
  path : Nat
  lines : List (Rule×Int)
  deriving Inhabited

def times (q : ℚ) (a : Polynomial) : Polynomial:=a.map (fun (w,t)=>(q*w,t))
def Book.terms (b:Book) := b.lines.flatMap (fun (r,w)=>times (w:ℚ) r.terms)
def Book.bill (b:Book) := (b.lines.map (fun (r,w)=>r.cost*(w:ℚ))).sum
def Book.valid (b:Book) := decide (b.bill<0) && b.lines.all (fun (r,w)=>r.equality || decide (0≤w)) && check b.terms

def readLaw : CompactStream.Reader Rule:=fun p=>do
  let (e,p)←CompactStream.readNat p
  let (rhs,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (den,p)←CompactStream.readNat p
  let (m,p)←CompactStream.readList DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.readMono p
  let t:=m.map (fun (code,h)=>
    let a : Node:=((code%60 : Nat) : Node)
    let b : Node:=(((code/60)%60 : Nat) : Node)
    let atom : Atom 60:=if code<3600 then .norm a else if code<7200 then .rod a b else .cross a b
    ((h:ℚ)/den,atom))
  return (⟨decide (e=1),rhs,t⟩,p)
def readBook (laws : Array Rule) : CompactStream.Reader Book:=fun p=>do
  let (k,p)←CompactStream.readNat p
  let (s,p)←CompactStream.readNat p
  let (e,p)←CompactStream.readNat p
  let (b,p)←CompactStream.readNat p
  let (indices,p)←CompactStream.readList DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.readMono p
  if !(indices.all (fun row=>decide (row.1<laws.size))) || decide (k≥471 ∨ s>1) then failure
  return (⟨(k:Nat),decide (s=1),e,b,indices.map (fun (i,w)=>(laws[i]?.getD default,w))⟩,p)
def reader : CompactStream.Reader (List Book):=fun p=>do
  let (rows,p)←CompactStream.readList readLaw p
  CompactStream.readList (readBook rows.toArray) p
def parse (p:CompactStream.Payload) := (CompactStream.parse p reader).getD []

noncomputable section
def Rule.holds (r:Rule) (v:Node→Point) :=
  if r.equality then eval v r.terms=(r.cost:ℝ) else eval v r.terms≤(r.cost:ℝ)

theorem eval_add (v : Node→Point) (a b : Polynomial) : eval v (a++b)=eval v a+eval v b:=by
  induction a with
  | nil=>simp [eval]
  | cons x xs ih=>rcases x with ⟨w,t⟩;simp [eval,ih,add_assoc]

theorem eval_times (v : Node→Point) (w : ℚ) (a : Polynomial) : eval v (times w a)=(w:ℝ)*eval v a:=by
  induction a with
  | nil=>simp [eval,times]
  | cons x xs ih=>rcases x with ⟨c,t⟩;simp only [times,List.map_cons,eval] at ih ⊢;push_cast;rw [ih];ring

theorem ledger (v : Node→Point) (items : List (Rule×Int))
    (signs : ∀ r∈items,r.1.equality=true ∨ 0≤r.2)
    (actual : ∀ r∈items,r.1.holds v) :
    eval v (items.flatMap (fun (r,w)=>times (w:ℚ) r.terms))≤
      (((items.map (fun (r,w)=>r.cost*(w:ℚ))).sum:ℚ):ℝ):=by
  induction items with
  | nil=>simp [eval]
  | cons x xs ih=>
    rcases x with ⟨r,w⟩
    have h:=actual (r,w) List.mem_cons_self
    have paid : (w:ℝ)*eval v r.terms≤(r.cost:ℝ)*(w:ℝ):=by
      by_cases eq:r.equality=true
      · have same:eval v r.terms=(r.cost:ℝ):=by simpa [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers.Rule.holds,eq] using h
        rw [same,mul_comm]
      · have low:eval v r.terms≤(r.cost:ℝ):=by simpa [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers.Rule.holds,eq] using h
        have non:=((signs _ List.mem_cons_self).resolve_left eq)
        simpa only [mul_comm (r.cost:ℝ)] using mul_le_mul_of_nonneg_left low (show (0:ℝ)≤w by exact_mod_cast non)
    have tail:=ih (fun r hr=>signs r (List.mem_cons_of_mem _ hr)) (fun r hr=>actual r (List.mem_cons_of_mem _ hr))
    simpa only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,
      eval_add,eval_times] using add_le_add (show ((w:ℚ):ℝ)*eval v r.terms≤((r.cost*(w:ℚ):ℚ):ℝ) by exact_mod_cast paid) tail



theorem impossible (s : Book) (ok : s.valid=true) (v : Node→Point)
    (geometry : ∀ l∈s.lines,l.1.holds v) : False:=by
  obtain ⟨left,positive⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨bill,sign⟩:=Bool.and_eq_true_iff.mp left
  have non:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound s.terms positive v
  have paid:=ledger v s.lines (fun l mem=>by simpa using List.all_eq_true.mp sign l mem) geometry
  have negative : (s.bill:ℝ)<0:=by exact_mod_cast of_decide_eq_true bill
  exact (not_lt_of_ge (le_trans non paid) negative).elim

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers
