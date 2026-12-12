module

public import DiskCovering.N30.Lower.B17.Rings.RingTariff
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.SparseStars

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm)
open Rings.RingRows Rings.RingArea Classification.UnifiedKernels.SparseStars Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

def edges (p:Packet):List Edge:=
  let w:=fun i=>p.rod.getD i 0*(p.pinGrid/p.rodGrid)
  ((List.finRange 17).flatMap fun i=>[(i.val,17+i.val,w (2*i.val)),
    (i.val,17+(i+1).val,w (2*i.val+1))])++
  (List.finRange 41).flatMap fun i=>(List.finRange 3).map fun j=>
    (47+i.val,17+(p.cells i j).val,w (34+3*i.val+j.val))

def wireCost (es:List Edge):Nat:=(es.map fun v=>v.2.2).sum
def retained:List Edge→Terms 17
  | []=>[]
  | (a,b,v)::es=>if h:a<17 ∧ b<17 then ((v:ℚ),.rod ⟨a,h.1⟩ ⟨b,h.2⟩)::retained es else retained es
def diagonal (d:Array Int) (xs:List (Fin 17)):Terms 17:=xs.map (fun j=>((d.getD j.val 0:ℚ),.norm j))
def diagonalSum (d:Array Int) (xs:List (Fin 17)):Int:=(xs.map (fun j=>d.getD j.val 0)).sum
def objective:=Classification.UnifiedKernels.OriginalTerms.polygon (n:=17) (1/2) ((List.finRange 17).map (fun i=>(i,i+1)))
def pivots:List Nat:=(List.range 71).map fun i=>87-i
def target (p:Packet):Terms 17:=(retained (run pivots (edges p))++diagonal p.pin (List.finRange 17))++
  Classification.UnifiedKernels.HermitianBudget.scale (-(p.pinGrid:ℚ)) objective

def reversePin (i:Fin 17):Fin 17:=⟨16-i.val,by omega⟩
private theorem involution (i:Fin 17):reversePin (reversePin i)=i:=by
  apply Fin.ext;change 16-(16-i.val)=i.val;have h:=i.isLt;omega

/-- Reverse the pivot order. Conjugating each planar coordinate changes just the
signed cross atoms. This gives the integer rounding order of the 17-anchor certificate. -/
def reverseTerms:Terms 17→Terms 17
  | []=>[]
  | (q,.norm i)::ts=>(q,.norm (reversePin i))::reverseTerms ts
  | (q,.rod i j)::ts=>(q,.rod (reversePin i) (reversePin j))::reverseTerms ts
  | (q,.cross i j)::ts=>(-q,.cross (reversePin i) (reversePin j))::reverseTerms ts

def normalized (p:Packet):Terms 17:=Classification.UnifiedKernels.HermitianBudget.scale (2^17:ℚ) (reverseTerms (target p))

private theorem reversed (z:Fin 17→Point) (ts:Terms 17):
    eval (fun i=>Rings.RingRows.mirror true (z (reversePin i))) (reverseTerms ts)=eval z ts:=by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    obtain ⟨q,a⟩:=t
    cases a with
    | norm i => simp only [reverseTerms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,involution,Rings.RingRows.mirror_unit,ih]
    | rod i j => simp only [reverseTerms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,involution,Rings.RingRows.mirror_dist,ih]
    | cross i j =>
        rw [reverseTerms,eval,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,involution,involution,ih]
        simp only [Rat.cast_neg,Rings.RingRows.mirror,ite_true,cross]; ring

def check (p:Packet) (floor:ℚ):Bool:=
  decide (0<p.rodGrid ∧ p.rodGrid≤1024 ∧ p.pinGrid>0 ∧ p.rod.size=157 ∧ p.pin.size=17 ∧
    (wireCost (edges p):ℚ)*upperRadiusQ^2+(diagonalSum p.pin (List.finRange 17):ℚ)<p.pinGrid*floor) &&
    Energy.Schur.Exact.HermitianSchur.check (normalized p)

private theorem retain_le (z:Nat→Point) (es:List Edge):
    eval (fun i:Fin 17=>z i.val) (retained es)≤cost z es:=by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    obtain ⟨a,b,v⟩:=e
    have nonneg:0≤(v:ℝ)*sqDist (z a) (z b):=by unfold sqDist;positivity
    by_cases h:a<17 ∧ b<17
    · simpa only [retained,dite_eq_left h,cost,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_natCast] using
        add_le_add_right ih ((v:ℝ)*sqDist (z a) (z b))
    · simp only [retained,dite_eq_right h,cost];linarith only [ih,nonneg]

private theorem cost_le (z:Nat→Point) (es:List Edge) (u:ℝ) (ok:∀e∈es,sqDist (z e.1) (z e.2.1)≤u):
    cost z es≤(wireCost es:ℝ)*u:=by
  induction es with
  | nil=>simp [cost,wireCost]
  | cons e tail ih=>
    obtain ⟨a,b,v⟩:=e
    have start:=mul_le_mul_of_nonneg_left (ok (a,b,v) List.mem_cons_self) (Nat.cast_nonneg v)
    have rest:=ih (fun f m=>ok f (List.mem_cons_of_mem _ m))
    simp only [cost,wireCost,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at *
    exact add_le_add start rest

private theorem diagonal_eq (z:Fin 17→Point) (d:Array Int) (xs:List (Fin 17)) (h:∀i,sqNorm (z i)=1):
    eval z (diagonal d xs)=(diagonalSum d xs:ℝ):=by
  induction xs with
  | nil=>simp [diagonal,diagonalSum,eval]
  | cons j js ih=>
      simpa [diagonal,diagonalSum,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,h] using
        congrArg (fun v:ℝ=>(d.getD j.val 0:ℝ)+v) ih

private theorem obj_eq (z:Fin 17→Point):eval z objective=∑i:Fin 17,Rings.RingTariff.fee (z i) (z (i+1)):=by
  rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _;dsimp only [Function.comp_apply,Rings.RingTariff.fee];push_cast;ring

theorem sound {p:Packet} {floor:ℚ} (ok:check p floor=true) (z:Nat→Point)
    (bound:∀e∈edges p,sqDist (z e.1) (z e.2.1)≤(upperRadiusQ:ℝ)^2)
    (unit:∀i:Fin 17,sqNorm (z i.val)=1)
    (lower:(floor:ℝ)≤∑i:Fin 17,Rings.RingTariff.fee (z i.val) (z (i+1).val)):False:=by
  obtain ⟨price,verified⟩:=Bool.and_eq_true_iff.mp ok
  have scalar:=of_decide_eq_true price
  have strict:(wireCost (edges p):ℝ)*(upperRadiusQ:ℝ)^2+(diagonalSum p.pin (List.finRange 17):ℝ)<
      (p.pinGrid:ℝ)*(floor:ℝ):=by exact_mod_cast scalar.2.2.2.2.2
  have weighted:=(retain_le z (run pivots (edges p))).trans
    ((run_cost z pivots (edges p)).trans (cost_le z (edges p) _ bound))
  let x:=fun i:Fin 17=>z i.val
  have norm:=Energy.Schur.Exact.HermitianSchur.check_sound _ verified (fun i=>Rings.RingRows.mirror true (x (reversePin i)))
  rw [normalized,Classification.UnifiedKernels.HermitianBudget.eval_scale,reversed] at norm
  have pos:0≤eval x (target p):=by exact nonneg_of_mul_nonneg_right norm (by norm_num)
  change 0≤eval (fun i:Fin 17=>z i.val) (target p) at pos
  rw [target,Classification.UnifiedKernels.HermitianBudget.eval_append,Classification.UnifiedKernels.HermitianBudget.eval_append,Classification.UnifiedKernels.HermitianBudget.eval_scale,
    diagonal_eq _ p.pin _ unit,obj_eq] at pos
  push_cast at pos
  have need:=mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) p.pinGrid)
  linarith only [pos,weighted,strict,need]

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse
