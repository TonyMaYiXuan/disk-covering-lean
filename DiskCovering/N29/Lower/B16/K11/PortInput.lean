module

public import Lean.Data.Json
public import DiskCovering.N29.Lower.B16.K11.PortRows
public import DiskCovering.N29.Lower.B16.K11.CellData
public import DiskCovering.N29.Lower.B16.K11.Packed
public import DiskCovering.N29.Lower.B16.K11.AnchorTopology
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.N29.Lower.B16.K11.PortRows
meta import DiskCovering.N29.Lower.B16.K11.CellData
meta import DiskCovering.N29.Lower.B16.K11.Packed
meta import DiskCovering.N29.Lower.B16.K11.AnchorTopology
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
open Lean
abbrev Shape := Fin 2574
abbrev Rod := Fin 39
abbrev Face := Fin 13

def fee (s : Shape) (p : Port) (r : Rod) :=
  let row:=source p
  (row.templates.getD (row.index.getD s.val row.templates.size) #[]).getD r.val 0
def code (s : Shape) := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[s.val]?.getD 0
def rank (s : Shape) (f : Face) := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.numberAt (code s) f.val

def triangles := ((List.finRange 13).flatMap fun a=>(List.finRange 13).flatMap fun b=>
  if a<b then ((List.finRange 13).filter fun c=>decide (b<c)).map (fun c=>(a,b,c)) else []).toArray
def faceId (r : Rod) : Face:=⟨r.val/3,by omega⟩
def faceAt (s : Shape) (f : Face) : Finset (Fin 13) := (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples[rank s f]?).getD ∅
def labelAt (s : Shape) (r : Rod) : Fin 13 :=
  let t:=triangles.getD (rank s (faceId r)) (0,0,0)
  if r.val%3=0 then t.1 else if r.val%3=1 then t.2.1 else t.2.2

theorem read_ok : book.isSome=true ∧ ∀ p : Port,0<den p :=by native_decide
theorem corners : ∀ s f,rank s f<286 ∧ ∀ e : Rod,faceId e=f → labelAt s e∈faceAt s f :=by native_decide
theorem prices : ∀ s p e,0<fee s p e:=by native_decide

theorem member (s : Shape) (f : Face) : faceAt s f∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.unpack (code s):=by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f.val,List.mem_range.mpr f.isLt,rfl⟩)
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open Geometry.Basic (length)

def selectedBranch (s : Disk.Complex) (k i : ℕ) : Bool :=
  match (branches s)[i]? with
  | none => false
  | some f => Packed.fastSearch (insert f s) k

private theorem mem_minimumBranch_mem_pool (a : List Face) (bs : List (List Face))
    (ha : ∀ x ∈ a, x ∈ pool) (hbs : ∀ b ∈ bs, ∀ x ∈ b, x ∈ pool) :
    ∀ x ∈ minimumBranch a bs, x ∈ pool := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    apply ih
    · change ∀ x ∈ (if b.length < a.length then b else a), x ∈ pool
      split
      · exact hbs b (List.mem_cons_self ..)
      · exact ha
    · exact fun r hr => hbs r (List.mem_cons_of_mem _ hr)

private theorem mem_branches_mem_pool {s : Disk.Complex} {f : Face} (hf : f ∈ branches s) :
    f ∈ pool := by
  have hch : ∀ x ∈ choices s, x ∈ pool := fun x hx => (List.mem_filter.mp hx).1
  unfold branches at hf
  dsimp only at hf
  cases hhd : (forced s).head? with
  | some t =>
    rw [hhd] at hf
    dsimp only at hf
    split at hf
    · rename_i ht
      rw [List.mem_singleton.mp hf]
      exact hch t ht
    · simp at hf
  | none =>
    rw [hhd] at hf
    dsimp only at hf
    apply mem_minimumBranch_mem_pool (choices s) _ hch _ f hf
    intro row hrow
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hrow
    intro x hx
    exact hch x (List.mem_filter.mp hx).1

theorem search_of_selected {s : Disk.Complex} {k : ℕ}
    (hsub : ∀ f ∈ s, f ∈ pool)
    (proved : ∀ i < (branches s).length, selectedBranch s k i = true) :
    search s (k + 1) = true := by
  rw [search]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr ?_))
  intro f hf
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  have hit := proved i bound
  unfold selectedBranch at hit
  rw [read] at hit
  have hsub' : ∀ g ∈ insert f s, g ∈ pool := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact mem_branches_mem_pool hf
    · exact hsub g hgs
  exact Packed.fastSearch_sound hsub' k hit

private theorem firstBranches_count : (branches (∅ : Disk.Complex)).length = 8 := by native_decide

abbrev rootCase (i : Fin 8) : Bool := selectedBranch ∅ 12 i.val

theorem whole_of_rootCases (proved : ∀ i : Fin 8, rootCase i = true) :
    search ∅ 13 = true :=
  search_of_selected (s := ∅) (k := 12) (fun _ h => by simp at h) fun i bound =>
    proved ⟨i, bound.trans_le firstBranches_count.le⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Fin.NatCast
open scoped BigOperators

namespace Direct
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price (sq xy det poly centralForm)
abbrev R := Terms 70

abbrev Ticket:=Fin 286
def unitPrice : ℤ:=10^8
def coin (i : Id) (t : Ticket) : ℤ:=((anchored i).getD #[]).getD t.val 0
inductive Item where
  | hand (j : Fin 16)
  | face (j : Fin 27)
  | area (sort : Fin 6)
  | port (k : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Port)
  | outerR (j : Fin 16)
  | innerR (s : S)
  | direction (p : Fin 16 × Fin 16)
  | equalFace (j : Fin 27) (second : Bool)
  | equalHand (j : Fin 16)
  | unit (j : Fin 16)
def item (t : Ticket) : Item:=
  let k:=t.val
  if k<16 then .hand (k:Nat) else if k<43 then .face (k-16:Nat)
  else if k<49 then .area (k-43:Nat) else if k<53 then .port (k-49:Nat)
  else if k<69 then .outerR (k-53:Nat) else if k<80 then .innerR (k-69:Nat)
  else if k<200 then .direction (pairs[k-80]?.getD (0,0))
  else if k<254 then .equalFace ((k-200)/2:Nat) (decide ((k-200)%2=1))
  else if k<270 then .equalHand (k-254:Nat) else .unit (k-270:Nat)

def equality : Item→Bool
  | .equalFace _ _ | .equalHand _ | .unit _=>true
  | _=>false
def named : Item→Prop
  | .direction p=>p.1<p.2
  | _=>True
instance (t : Item) : Decidable (named t):=by cases t <;> dsimp [named] <;> infer_instance
theorem addresses : ∀ t : Ticket,named (item t) ∧ (equality (item t)=false ↔ t.val<200):=by native_decide

def orientArea (u v x : Node) : R:=weight (1/2) (det u v++det v x++det x u)
def innerBand (w : S→Nat) : R:=poly own++weight (-1) (all fun j : Fin 16=>orientArea (own j) (own (j+1)) (apex w j))
def chargeTerm : R:=weight (1/2) (all fun j : Fin 16=>det (anchor j) (anchor (j+1))++weight (1/4) (sq (anchor j) (anchor (j+1))))
def vertex (t : Site × Site × Site) (k : Fin 3) : Site:=![t.1,t.2.1,t.2.2] k
def legTerm (w : S→Nat) (j : Fin 27) (k : Fin 3) : R:=
  sq (center (vertex (corners w j) k)) (face (atFace w j))

def areaTerm (w : S→Nat) (j : Fin 6) : R:=
  ![poly own,poly inn,poly own++weight (-1) (poly inn),weight (-1) (poly inn),innerBand w,weight (-1) (innerBand w)] j
def termWith (w : S→Nat) (coefficients : Fin 16 → Fin 16 → ℚ × ℚ) : Item→R
  | .hand j=>sq (anchor j) (own j)++sq (anchor j) (own (j+1))
  | .face j=>all (legTerm w j)
  | .area j=>areaTerm w j
  | .port p=>weight (1/(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p:ℚ)) (centralForm p)
  | .outerR j=>weight (-1) (xy (own j) (own j))
  | .innerR s=>weight (-1) (xy (inn s) (inn s))
  | .direction (i,j)=>let (c,s):=coefficients i j
    weight (-c) (xy (anchor i) (anchor j))++weight (-s) (det (anchor i) (anchor j))
  | .equalFace j last=>legTerm w j (if last then 2 else 1)++weight (-1) (legTerm w j 0)
  | .equalHand j=>sq (anchor j) (own j)++weight (-1) (sq (anchor j) (own (j+1)))
  | .unit j=>xy (anchor j) (anchor j)

def formWith (i : Id) (coefficients : Fin 16 → Fin 16 → ℚ × ℚ) : R:=
  let w:=g i;let src:=(anchored i).getD #[]
  weight (-(unitPrice:ℚ)) chargeTerm++all fun t : Ticket=>weight (src.getD t.val 0) (termWith w coefficients (item t))

theorem formWith_congr (i : Id) {c d : Fin 16 → Fin 16 → ℚ × ℚ}
    (same : ∀ u v, u < v → c u v = d u v) : formWith i c = formWith i d := by
  have termSame (t : Item) (allowed : named t) : termWith (g i) c t = termWith (g i) d t := by
    cases t <;> try rfl
    case direction p =>
      obtain ⟨u,v⟩ := p
      simp only [termWith, same u v allowed]
  have rows : (fun t : Ticket => weight (coin i t) (termWith (g i) c (item t))) =
      fun t : Ticket => weight (coin i t) (termWith (g i) d (item t)) := by
    funext t
    rw [termSame (item t) (addresses t).1]
  exact congrArg (fun f : Ticket → R => weight (-(unitPrice : ℚ)) chargeTerm ++ all f) rows

end Direct
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
