module

public import DiskCovering.N29.Lower.B17.K10.SparseArea
public import DiskCovering.N29.Lower.B17.SparseMatrix
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
open Geometry.Basic (sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open DiskCovering.Energy.Graph.JointQuadraticForm
open scoped Classical BigOperators
noncomputable section

structure PriceForm where
  priced : List Price
  coefficient : Nat
  ownerCoefficient : Nat
  diagonal : List Int
  compact : Bool
  deriving Inhabited

def keep (f : PriceForm) (i : Nat) := !f.compact || decide (i<34) || f.priced.any (fun e=>decide (e.start=i ∨ e.stop=i))
def bare (f : PriceForm) : MatrixQ :=
  plus (plus (rodsForm f.priced) (times (-(f.coefficient:ℚ)) (areaForm 0)))
    (plus (times f.ownerCoefficient (areaForm 17)) (B17Unit22.SparseMatrix.diagonalMatrix f.diagonal))
def guardForm (f : PriceForm) : MatrixQ := fun i j=>∑ v : Fin 85,(times (if keep f v.val then 0 else 1) (normForm v.val)) i j
def matrix (f : PriceForm) := if f.compact then plus (bare f) (guardForm f) else bare f
def Shape (f : PriceForm) : Prop := (∀ e∈f.priced,e.start<85 ∧ e.stop<85) ∧
    (∑ i : Fin 17,f.diagonal.getD i.val 0)=f.diagonal.sum
instance (f : PriceForm) : Decidable (Shape f):=by unfold Shape;infer_instance
def positive (f : PriceForm) := decide (Shape f) &&
  if f.compact then Exact.Matrix.RationalLDL.check (matrix f)
  else DiskCovering.Energy.Schur.Exact.HermitianSchur.check (B17Unit22.PriceTerms.terms f.priced f.coefficient f.ownerCoefficient f.diagonal)
def keepSites (f : PriceForm) (x : Nat→Point) (i : Nat) : Point:=if keep f i then x i else (0,0)

theorem endpoints (f : PriceForm) (e : Price) (m : e∈f.priced) : keep f e.start=true ∧ keep f e.stop=true := by
  have hit (i) (eq : e.start=i ∨ e.stop=i) : f.priced.any (fun z=>decide (z.start=i ∨ z.stop=i))=true:=
    List.any_eq_true.mpr ⟨e,m,decide_eq_true eq⟩
  simp only [keep,hit _ (Or.inl rfl),hit _ (Or.inr rfl),Bool.or_true,true_and]
theorem first34 (f : PriceForm) (i : Nat) (h : i<34) : keep f i=true:=by simp [keep,h]
theorem same_price (f : PriceForm) (p : Nat→Point) : energy (keepSites f p) f.priced=energy p f.priced := by
  have identity (xs : List Price) (h : ∀ e∈xs,e∈f.priced) : energy (keepSites f p) xs=energy p xs:=by
    induction xs with
    | nil=>rfl
    | cons e es ih=>
      have ends:=endpoints f e (h _ (List.mem_cons_self))
      simp only [energy,keepSites,ends.1,ends.2,ite_true,ih (fun a m=>h a (List.mem_cons_of_mem _ m))]
  exact identity f.priced (fun _ h=>h)

theorem same_area (f : PriceForm) (p : Nat→Point) (s : Nat) (bound : s≤17) :
    cycleArea (keepSites f p) s=cycleArea p s := by
  unfold cycleArea
  have eq : (fun i : Fin 17=>keepSites f p (s+i.val))=(fun i : Fin 17=>p (s+i.val)):=by
    funext i;rw [keepSites,ite_eq_left (first34 f _ (by have z:=i.isLt;omega))]
  rw [eq]

theorem guard_zero (f : PriceForm) (p : Nat→Point) : qEval (guardForm f) (vector (keepSites f p))=0:=by
  change qEval (fun i j=>∑ v : Fin 85,(times (if keep f v.val then 0 else 1) (normForm v.val)) i j) _=_
  rw [eval_sum];apply Finset.sum_eq_zero;intro v _
  rw [eval_times,eval_norm _ v.isLt]
  cases keepEq : keep f v.val <;> simp [keepEq,keepSites,sqNorm]

private theorem lower_of_ldl {f : PriceForm} (sh : Shape f)
    (pd : Exact.Matrix.RationalLDL.check (matrix f) = true) (p : Nat → Point)
    (u : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    (f.coefficient:ℝ)*cycleArea p 0 ≤ energy p f.priced+(f.ownerCoefficient:ℝ)*cycleArea p 17+(f.diagonal.sum:ℝ) := by
  let q:=keepSites f p
  have non:=B17Unit22.SparseMatrix.nonneg_of_ldl pd (vector q)
  have value : qEval (matrix f) (vector q)=qEval (bare f) (vector q):=by
    cases c : f.compact <;> simp only [matrix,c,ite_true,ite_false,Bool.false_eq_true,eval_plus,guard_zero,add_zero,q]
  rw [value] at non
  have unit (i : Fin 17) : qEval (normForm i.val) (vector q)=1:=by
    rw [eval_norm q (by have z:=i.isLt;omega)]
    change sqNorm (keepSites f p i.val)=1
    rw [keepSites,ite_eq_left (first34 _ _ (by have z:=i.isLt;omega))];exact u i
  have diag : qEval (B17Unit22.SparseMatrix.diagonalMatrix f.diagonal) (vector q)=(f.diagonal.sum:ℝ):=by
    simp only [B17Unit22.SparseMatrix.diagonalMatrix,eval_cycle,eval_times,unit,mul_one,Rat.cast_intCast]
    exact_mod_cast sh.2
  simp only [bare,eval_plus,eval_times,eval_rods q _ sh.1,eval_area q (by decide : 0≤17),eval_area q (by decide : 17≤17),diag,q,
    same_area _ _ _ (by decide : 0≤17),same_area _ _ _ (by decide : 17≤17),same_price] at non
  push_cast at non
  rw [← Int.cast_list_sum] at non
  linarith only [non]

theorem lower {f : PriceForm} (ok : positive f=true) (p : Nat→Point) (u : ∀ i : Fin 17,sqNorm (p i.val)=1) :
    (f.coefficient:ℝ)*cycleArea p 0 ≤ energy p f.priced+(f.ownerCoefficient:ℝ)*cycleArea p 17+(f.diagonal.sum:ℝ) := by
  obtain ⟨valid, checked⟩ := Bool.and_eq_true_iff.mp ok
  have sh : Shape f := of_decide_eq_true valid
  by_cases compact : f.compact = true
  · have pd : Exact.Matrix.RationalLDL.check (matrix f) = true := by simpa only [compact, ite_true] using checked
    exact lower_of_ldl sh pd p u
  · have direct : DiskCovering.Energy.Schur.Exact.HermitianSchur.check (B17Unit22.PriceTerms.terms f.priced f.coefficient f.ownerCoefficient f.diagonal) = true := by
      simpa only [compact, Bool.false_eq_true, ite_false] using checked
    exact B17Unit22.PriceTerms.lower sh.1 sh.2 direct p u

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
