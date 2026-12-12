module

public import DiskCovering.N29.Lower.B17.K10.PairedWinding
public import DiskCovering.N29.Lower.B16.OwnerMoment
meta import DiskCovering.N29.Lower.B16.OwnerMoment
public import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
meta import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
public import DiskCovering.N29.Lower.Classification.RadialGrid
meta import DiskCovering.N29.Lower.Classification.RadialGrid
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.PairedWinding

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.OuterMoment
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length_sq sqNorm)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.EightPrice B17Unit22.SwitchMatrix
open B16.Classification.SixteenMoment (cell)
open scoped BigOperators

def fee : ℚ := 11/500
def base : ℚ := -72691799427/500000000000
def floor : ℚ := 5613113180518/447730284375

def checked (j : Fin 1024) : Bool :=
  let a:=angleRow (cell j) B16.Classification.SixteenMoment.q
  a.check (cell j) B16.Classification.SixteenMoment.q && decide (a.upper-fee*(cell j).lo^2≤base)

theorem mesh : ∀ j,checked j=true := by native_decide

theorem local_upper {v : ℝ} (lo : (B16.Classification.SixteenMoment.q:ℝ)-1≤v) (hi : v≤(B16.Classification.SixteenMoment.q:ℝ)) :
    beta (B16.Classification.SixteenMoment.q:ℝ) v≤(base:ℝ)+(fee:ℝ)*v^2 := by
  obtain ⟨k,hk,L,H⟩ := DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 1023 (z:=1024*(v-((B16.Classification.SixteenMoment.q:ℝ)-1)))
    (by linarith only [lo]) (by norm_num; linarith only [hi])
  let j : Fin 1024 := ⟨k,by omega⟩
  have inside : Contains (cell j) v := by
    constructor <;> dsimp only [cell,j] <;> push_cast <;> linarith only [L,H]
  obtain ⟨valid,bound⟩ := Bool.and_eq_true_iff.mp (mesh j)
  have h := (angleRow (cell j) B16.Classification.SixteenMoment.q).sound valid inside
  have price : ((angleRow (cell j) B16.Classification.SixteenMoment.q).upper:ℝ)-(fee:ℝ)*((cell j).lo:ℝ)^2≤base := by
    exact_mod_cast of_decide_eq_true bound
  have pos : (0:ℝ)≤(cell j).lo := by norm_num [cell,B16.Classification.SixteenMoment.q]; positivity
  have sq:=pow_le_pow_left₀ pos inside.1 2
  norm_num [fee] at price ⊢
  linarith only [h,price,sq]

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17) :
    (floor:ℝ)≤∑ v∈positiveOwners d,sqNorm (d v) := by
  have q0 : (0:ℝ)≤B16.Classification.SixteenMoment.q := by norm_num [B16.Classification.SixteenMoment.q]
  have qr : (B16.Classification.SixteenMoment.q:ℝ)*r≤1 := (mul_le_mul_of_nonneg_left cap q0).trans (by norm_num [B16.Classification.SixteenMoment.q,Root.cap])
  have pi:=target_sum_at (R:=B16.Classification.SixteenMoment.q) (by norm_num [B16.Classification.SixteenMoment.q]) M qr
  have each (i) (h : i∈positiveOwners d) : footprintAt B16.Classification.SixteenMoment.q d i≤
      (base:ℝ)+((fee:ℝ)*(B16.Classification.SixteenMoment.q:ℝ)^2)*sqNorm (d i) := by
    obtain ⟨l,u⟩:=owner_domain_at q0 M qr h
    have b:=local_upper l u
    simpa only [footprintAt,radialAt,mul_pow,length_sq,mul_assoc] using b
  have total:=Finset.sum_le_sum (s:=positiveOwners d) each
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,hb] at total
  have gap:=pi.trans total
  norm_num [base,fee,B16.Classification.SixteenMoment.q,floor] at gap ⊢
  linarith only [gap,Real.pi_gt_d6]

theorem amount {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    (floor:ℝ)≤∑ j : Fin 17,sqNorm (P.points (17+j.val)) := by
  have card : (positiveOwners d).card=17 := by
    rw [←A.order.2.1,Finset.card_image_of_injective _ A.order.1]
    simp
  have one (j : Fin 17) : P.points (17+j.val)=d (rimOrder A.label j) := by
    have hj:=P.sites (B17Unit22.SwitchMatrix.site j.val)
    simpa only [B17Unit22.SwitchMatrix.site,rimOrder,Nat.mod_eq_of_lt (show j.val<29 by have h:=j.isLt;omega)] using hj
  simp_rw [one]
  have h:=original M cap card
  rwa [←A.order.2.1,Finset.sum_image A.order.1.injOn] at h

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.OuterMoment
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (cross length sqNorm)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

structure Row where
  cuts : Array Int
  coefficient : Nat
  moment : Nat
  diagonal : List Int
  rods : List Price
  allowance : ℚ
  supports : Terms 85
  deriving Inhabited

def raw (c : Row) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm := ⟨c.rods,0,0,c.diagonal,true⟩
def momentTerms (a : Nat) : Terms 85 :=
  List.ofFn (fun j : Fin 17 => (-2*(a:ℚ),Atom.norm (node (17+j.val))))
def form (c : Row) :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.terms (raw c) ++ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.centeredTerms c.coefficient w2 ++ momentTerms c.moment ++ c.supports

theorem eval_moment (a : Nat) (p : Nat→Point) :
    eval (coord p) (momentTerms a)=(-2*(a:ℝ))*(∑ j : Fin 17,sqNorm (p (17+j.val))) := by
  rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.eval_list]
  simp only [momentTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [at_node p (by have h:=j.isLt;omega : 17+j.val<85)]
  push_cast
  rfl
def word (k : Fin 471) (a : Array Int) : Central.Classification.SeventeenCentral.SourceRods.Word := ⟨k,false,0,a⟩

def outer (s : Central.Classification.SeventeenCentral.SourceRods.Word) : Finset (Nat × Nat) :=
  Central.Classification.SeventeenCentral.SourceRods.anchors ∪ Finset.univ.biUnion (fun j : Fin 27 =>
    (Central.Classification.SeventeenCentral.SourceRods.row s (Fin.castAdd 12 j)).image (fun v=>(46+j.val,17+v.val)))

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.anchors in
theorem outer_independent (k : Fin 471) (a : Array Int) :
    outer (word k a)=outer (word 0 a) := by
  unfold outer
  apply congrArg (fun fs : Finset (Nat × Nat) => Central.Classification.SeventeenCentral.SourceRods.anchors ∪ fs)
  apply Finset.biUnion_congr rfl
  intro j _
  have equal : Central.Classification.SeventeenCentral.SourceRods.row (word k a) (Fin.castAdd 12 j) =
      Central.Classification.SeventeenCentral.SourceRods.row (word 0 a) (Fin.castAdd 12 j) := by
    by_cases h : j.val<17 <;>
      (simp only [Central.Classification.SeventeenCentral.SourceRods.row, Fin.val_castAdd, h, j.isLt, ite_true, ite_false, word,
        Central.Classification.SeventeenCentral.SourceRods.turnAt, Central.Classification.SeventeenCentral.SourceRods.read]; rfl)
  rw [equal]

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.anchors Central.Classification.SeventeenCentral.SourceRods.row in
theorem subset_all (s : Central.Classification.SeventeenCentral.SourceRods.Word) : outer s ⊆ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row s) := by
  intro e he
  unfold outer at he
  unfold Central.Classification.SeventeenCentral.SourceRods.rods
  rcases Finset.mem_union.mp he with a | b
  · exact Finset.mem_union.mpr (Or.inl a)
  · obtain ⟨j, _, inside⟩ := Finset.mem_biUnion.mp b
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Fin.castAdd 12 j, Finset.mem_univ _, inside⟩))

def verified (c : Row) : Bool :=
  decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape (raw c) ∧ (∀ e∈c.rods,e.cost=1 ∧ (e.start,e.stop)∈outer (word 0 c.cuts)) ∧
    0≤(pathCharge c.rods:ℚ)+c.allowance ∧
    ((pathCharge c.rods:ℚ)+c.allowance)*upperBound^2+c.diagonal.sum-c.moment*DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.OuterMoment.floor<0) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (form c)

def readQ : CompactStream.Reader ℚ := fun p => do
  let (a,p) ← CompactStream.readInt p
  let (b,p) ← CompactStream.readNat p
  if b=0 then none else return ((a:ℚ)/b,p)
def readPrice : CompactStream.Reader Price := fun p => do
  let (u,p) ← CompactStream.readNat p
  let (v,p) ← CompactStream.readNat p
  let (w,p) ← CompactStream.readNat p
  return (⟨u,v,w,1⟩,p)
def readAtom : CompactStream.Reader (ℚ × Atom 85) := fun p => do
  let (k,p) ← CompactStream.readNat p
  let (i,p) ← CompactStream.readNat p
  let (j,p) ← CompactStream.readNat p
  let (w,p) ← readQ p
  if 44≤ i ∨ 44≤j then none else
    match k with
    | 0 => return ((w,.norm (node i)),p)
    | 1 => return ((w,.rod (node i) (node j)),p)
    | 2 => return ((w,.cross (node i) (node j)),p)
    | _ => none
def readRow : CompactStream.Reader Row := fun p => do
  let (cuts,p) ← CompactStream.readMany CompactStream.readInt 11 p
  let (den,p) ← CompactStream.readNat p
  let (m,p) ← CompactStream.readNat p
  let (ds,p) ← CompactStream.readMany CompactStream.readInt 17 p
  let (rs,p) ← CompactStream.readList readPrice p
  let (bill,p) ← readQ p
  let (aux,p) ← CompactStream.readList readAtom p
  return (⟨cuts.toArray,den,m,ds,rs,bill,aux⟩,p)

def rows (p : CompactStream.Payload) := CompactStream.parse p (CompactStream.readList readRow)
def block (p : CompactStream.Payload) (len : Nat) :=
  match rows p with
  | none => false
  | some cs => decide (cs.length=len) && cs.all verified

theorem member_checked {p : CompactStream.Payload} {n : Nat} (ok : block p n=true)
    {cs : List Row} (read : rows p=some cs) {c : Row} (mem : c∈cs) : verified c=true := by
  rw [block,read] at ok
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem

/-- On this original annulus the sum of the area, radial, hand-over and phase
forms exceeds its quoted allowance. This uses all its actual witness rods,
its 17 unit anchors, and its physical winding bound of step two. -/
theorem physical {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (c : Row) (ok : verified c=true)
    (same : s=word s.shape c.cuts) :
    2*(c.allowance:ℝ)*r^2 < eval (coord P.points) c.supports := by
  have hr:=M.covering.1
  obtain ⟨conditions,yes⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,edges,pos,strict⟩:=of_decide_eq_true conditions
  have h := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (form c) yes (coord P.points)
  have hbase:=eval_no_cycles c.rods c.diagonal shape P.points P.winds.unit_length
  simp only [form,eval_append,raw,hbase,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.eval_center,eval_moment] at h
  have twist:=mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c.coefficient:ℝ))
    (centered_from_physical_gaps P.winds).1
  have moment:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.OuterMoment.amount P M cap)
    (show (0:ℝ)≤2*c.moment by positivity)
  have rods:=priced_energy_bound (p:=P.points) hr c.rods (by
    intro e he
    obtain ⟨cost,edge⟩:=edges e he
    have original : (e.start,e.stop)∈outer s := by
      rw [same,outer_independent]
      exact edge
    simpa only [cost,Nat.cast_one,one_mul] using P.bounds (e.start,e.stop) (subset_all s original))
  have hpos : 0≤(pathCharge c.rods:ℝ)+(c.allowance:ℝ) := by exact_mod_cast pos
  have limit : ((pathCharge c.rods:ℝ)+(c.allowance:ℝ))*(upperBound:ℝ)^2+(c.diagonal.sum:ℝ)-(c.moment:ℝ)*(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.OuterMoment.floor:ℝ)<0 := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast,
      Rat.cast_zero] using (Rat.cast_lt (K := ℝ) |>.mpr strict)
  have upper : r ≤ (upperBound : ℝ) := cap
  have hr2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr upper 2) hpos
  nlinarith only [h,twist,moment,rods,limit,hr2]

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole
