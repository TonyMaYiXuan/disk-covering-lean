module

public import DiskCovering.N29.Lower.B17.K10.OrderedSupportCertified
public import DiskCovering.N29.Lower.B17.K10.OrderedResponseCertified
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length vsub)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open scoped BigOperators Fin.NatCast
noncomputable section

abbrev Vertex := Fin 17
def H : ℚ := 71151/1000000
structure Linear where
  base : ℚ
  coeff : Vertex→ℚ

def Linear.value (f : Linear) (y : Vertex→ℝ) := (f.base:ℝ)+∑ j,(f.coeff j:ℝ)*y j

def Linear.add (a b : Linear) : Linear := ⟨a.base+b.base,fun j=>a.coeff j+b.coeff j⟩
def Linear.scale (q : ℚ) (a : Linear) : Linear := ⟨q*a.base,fun j=>q*a.coeff j⟩
def ofRat (q : ℚ) : Linear := ⟨q,fun _=>0⟩
def single (j : Vertex) : Linear := ⟨0,fun i=>if i=j then 1 else 0⟩

@[simp] theorem const_val (q : ℚ) (y : Vertex→ℝ) : (ofRat q).value y=(q:ℝ) := by simp [Linear.value,ofRat]
@[simp] theorem add_val (a b : Linear) (y : Vertex→ℝ) : (a.add b).value y=a.value y+b.value y := by
  simp only [Linear.value,Linear.add,Rat.cast_add,add_mul,Finset.sum_add_distrib];ring
@[simp] theorem scale_val (q : ℚ) (a : Linear) (y : Vertex→ℝ) : (a.scale q).value y=(q:ℝ)*a.value y := by
  simp [Linear.value,Linear.scale,Rat.cast_mul,mul_add,Finset.mul_sum,mul_assoc]
@[simp] theorem single_val (j : Vertex) (y : Vertex→ℝ) : (single j).value y=y j := by
  simp [Linear.value,single,ite_mul,apply_ite]

def tally (i : Vertex) : Nat→Linear
  | 0=>ofRat 0
  | k+1=>(tally i k).add (single (i+(k:Vertex)))

noncomputable def mass (g : Vertex→ℝ) (i : Vertex) := g i/(2*Real.pi)

theorem tally_val (g : Vertex→ℝ) (i : Vertex) (k : Nat) :
    (tally i k).value (mass g)=forward g k i := by
  induction k with
  | zero=>simp [tally,forward,arc]
  | succ k ih=>simp only [tally,add_val,ih,single_val,forward,arc,mass,add_div]

def Linear.threshold (f : Linear) : ℚ := (((List.finRange 17).map f.coeff).mergeSort (·≤·))[14]?.getD 0
def Linear.lower (f : Linear) : ℚ :=
  f.base+f.threshold+H*∑ i,min (f.coeff i-f.threshold) 0

theorem lower_le (f : Linear) {p g} (G : PhysicalGaps p g) : (f.lower:ℝ)≤f.value (mass g) := by
  let y:=mass g
  have pos:0<2*Real.pi:=by positivity
  have bounds (i : Vertex) : 0≤y i ∧ y i≤(H:ℝ) := by
    have ch:(turnCap:ℝ)≤(H:ℝ):=by norm_num [turnCap,H]
    refine ⟨div_nonneg (G.bounded i).1 pos.le,(div_le_iff₀ pos).mpr ?_⟩
    linarith only [(G.bounded i).2,mul_le_mul_of_nonneg_left ch pos.le]
  have total : ∑ i,y i=1 := by simp only [y,mass,←Finset.sum_div,G.winding,div_self pos.ne']
  let q:ℝ:=f.threshold
  have term (i : Vertex) : (H:ℝ)*min ((f.coeff i:ℝ)-q) 0≤((f.coeff i:ℝ)-q)*y i := by
    by_cases h:(f.coeff i:ℝ)-q≤0
    · rw [min_eq_left h,mul_comm]
      exact mul_le_mul_of_nonpos_left (bounds i).2 h
    · rw [min_eq_right (le_of_not_ge h),mul_zero]
      exact mul_nonneg (le_of_not_ge h) (bounds i).1
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,total,mul_one] at hs
  change (f.lower:ℝ)≤(f.base:ℝ)+∑ i,(f.coeff i:ℝ)*y i
  unfold Linear.lower
  push_cast
  linarith only [hs]

structure Term where
  i : Vertex
  k : Nat
  amount : Nat
  index : Nat
  deriving Inhabited

def Term.rod (e : Term) : Price := ⟨e.i.val,(e.i+(e.k:Vertex)).val,e.amount,1⟩
def Term.line (e : Term) : Linear :=
  let w:=catalogue e.index
  ((ofRat w.intercept).add ((tally e.i e.k).scale w.site.slope.lo)).scale e.amount

def Term.located (e : Term) (g : Vertex→ℝ) : Prop :=
  let w:=catalogue e.index
  (w.lo.t:ℝ)≤forward g e.k e.i ∧ forward g e.k e.i≤(w.hi.t:ℝ)

theorem term_bill (e : Term) {p g} (G : PhysicalGaps p g) (valid : e.index<6557) (hit : e.located g) :
    e.line.value (mass g)≤(e.amount:ℝ)*length (vsub (p e.rod.start) (p e.rod.stop))^2 := by
  simpa only [Term.line,scale_val,add_val,const_val,tally_val,Rat.cast_natCast,Term.rod] using
    mul_le_mul_of_nonneg_left (catalogue_physical G e.i e.k e.index valid hit) (Nat.cast_nonneg e.amount : (0:ℝ)≤e.amount)

structure Cut where
  i : Vertex
  k : Nat
  lo : ℚ
  hi : ℚ
  rate : ℚ
  deriving Inhabited

def Cut.line (v : Cut) := ((tally v.i v.k).add (ofRat (-(if 0≤v.rate then v.hi else v.lo)))).scale v.rate
def Cut.located (v : Cut) (g : Vertex→ℝ) := (v.lo:ℝ)≤forward g v.k v.i ∧ forward g v.k v.i≤(v.hi:ℝ)

theorem cut_paid (v : Cut) {g : Vertex→ℝ} (hit : v.located g) : v.line.value (mass g)≤0 := by
  simp only [Cut.line,scale_val,add_val,tally_val,const_val,Rat.cast_neg]
  by_cases h:0≤v.rate
  · rw [ite_eq_left h];exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h) (by linarith only [hit.2])
  · rw [ite_eq_right h];exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge h)) (by linarith only [hit.1])

def combine {α : Type*} (f : α→Linear) : List α→Linear
  | []=>ofRat 0
  | h::t=>(f h).add (combine f t)

theorem terms_paid {p g} (G : PhysicalGaps p g) (ts : List Term)
    (bounds : ∀ e∈ts,e.index<6557) (hit : ∀ e∈ts,e.located g) :
    (combine Term.line ts).value (mass g)≤energy p (ts.map Term.rod) := by
  induction ts with
  | nil=>simp [combine,energy]
  | cons t ts ih=>
    simp only [combine,add_val,List.map_cons,energy]
    exact add_le_add (term_bill t G (bounds t (List.mem_cons_self)) (hit t (List.mem_cons_self)))
      (ih (fun z h=>bounds _ (List.mem_cons_of_mem _ h)) (fun z h=>hit _ (List.mem_cons_of_mem _ h)))

theorem cuts_paid (ts : List Cut) {g : Vertex→ℝ} (hit : ∀ e∈ts,e.located g) :
    (combine Cut.line ts).value (mass g)≤0 := by
  induction ts with
  | nil=>simp [combine]
  | cons t ts ih=>
    rw [combine,add_val]
    exact add_nonpos (cut_paid t (hit t (List.mem_cons_self))) (ih (fun z h=>hit _ (List.mem_cons_of_mem _ h)))

structure Record where
  net : Nat
  terms : List Term
  cuts : List Cut
  deriving Inhabited

def gross (row : Record) := (combine Term.line row.terms).add (combine Cut.line row.cuts)
def Physical (g : Vertex→ℝ) (row : Record) := (∀ e∈row.terms,e.located g) ∧ (∀ e∈row.cuts,e.located g)
def priceCode (e : Price) := (e.start,e.stop,e.weight,e.cost)
theorem priceCode_injective : Function.Injective priceCode := by
  rintro ⟨i,j,w,k⟩ ⟨a,b,z,l⟩ h
  simp only [priceCode,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  rfl

def checkedRow (c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Row) (row : Record) :=
  decide ((row.terms.map Term.rod).map priceCode=c.response.map priceCode ∧ (∀ e∈row.terms,e.index<6557) ∧
    (pathCharge c.actual:ℚ)*Root.cap^2<(gross row).lower)

theorem exclude {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Row) (row : Record) (same : s=c.word)
    (ok : verified c=true) (checked : checkedRow c row=true) (hit : Physical P.gaps row) : False := by
  obtain ⟨sameResponse,ids,charge⟩:=of_decide_eq_true checked
  have prim:=pressure P hr c same ok
  have lower:=lower_le (gross row) P.winds
  change ((gross row).lower : ℝ) ≤
    ((combine Term.line row.terms).add (combine Cut.line row.cuts)).value (mass P.gaps) at lower
  rw [add_val] at lower
  have upper:=terms_paid P.winds row.terms ids hit.1
  rw [(List.map_injective_iff.mpr priceCode_injective) sameResponse] at upper
  have small:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2) (Nat.cast_nonneg (pathCharge c.actual) : (0:ℝ)≤pathCharge c.actual)
  have due : (pathCharge c.actual:ℝ)*(Root.cap:ℝ)^2<((gross row).lower:ℝ):=by exact_mod_cast charge
  linarith only [upper,cuts_paid row.cuts hit.2,lower,prim,due,small]
def networks := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.bank.toArray
attribute [irreducible] networks
def valid (v : Record) := match networks[v.net]? with
  | some c=>checkedRow c v
  | none=>false

def readCut : CompactStream.Reader Cut := fun p=>do
  let (i,p) ← CompactStream.readNat p
  let (k,p) ← CompactStream.readNat p
  let (l,p) ← CompactStream.readInt p
  let (h,p) ← CompactStream.readInt p
  let (w,p) ← CompactStream.readInt p
  if i<17 then return (⟨(i:Nat),k,(l:ℚ)/10^6,(h:ℚ)/10^6,w⟩,p) else none

def readRecord : CompactStream.Reader Record := fun p=>do
  let (n,p) ← CompactStream.readNat p
  let c ← networks[n]?
  let (xs,p) ← CompactStream.readMany CompactStream.readNat 136 p
  let (cuts,p) ← CompactStream.readList readCut p
  let ts:=c.response.zipWith (fun e j=> (⟨(e.start:Nat),(e.stop+17-e.start)%17,e.weight,j⟩:Term)) xs
  return (⟨n,ts,cuts⟩,p)

theorem physical {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (row : Record) (ok : valid row=true) :
    ∀ c,networks[row.net]?=some c → s=c.word → ¬Physical P.gaps row := by
  intro c found same hits
  have verifiedC:=List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.checked.2 c (by
    simpa [networks] using Array.mem_of_getElem? found)
  exact exclude P hr cap c row same verifiedC (by simpa [valid,found] using ok) hits
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf
