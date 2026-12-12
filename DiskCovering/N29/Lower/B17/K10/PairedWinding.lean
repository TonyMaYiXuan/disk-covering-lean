module

public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.N29.Lower.B17.K10.GeneralDual
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (cross sqNorm)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

def pairTerms (a : Nat) (w : CenteredForm) (i : Fin 17) : Terms 85 :=
  let x := node i.val
  let y := node ((i.val+w.step)%17)
  [(2*(a:ℚ)*(w.diag+w.re), .norm x),(2*(a:ℚ)*w.re, .norm y),
    (-2*(a:ℚ)*w.re, .rod x y),(-4*(a:ℚ)*w.im, .cross x y)]

def centeredTerms (a : Nat) (w : CenteredForm) : Terms 85 :=
  (List.finRange 17).flatMap (pairTerms a w)

private theorem eval_flat (z : Fin 85 → Point) (a : Nat) (w : CenteredForm) (xs : List (Fin 17)) :
    eval z (xs.flatMap (pairTerms a w))=(xs.map (fun i=>eval z (pairTerms a w i))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.flatMap_cons,eval_append,List.map_cons,List.sum_cons,ih]

theorem eval_center (p : Nat → Point) (a : Nat) (w : CenteredForm) :
    eval (coord p) (centeredTerms a w)=2*(a:ℝ)*centered w p := by
  simp only [centeredTerms,eval_flat,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    centered,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val<85 := by have t:=i.isLt; omega
  have hj : (i.val+w.step)%17<85 := by omega
  simp only [pairTerms,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,at_node p hi,at_node p hj,sqDist,sqNorm,cross]
  push_cast
  ring

structure PriceRow where
  form : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm
  step1 : Nat
  step3 : Nat
  step4 : Nat
  deriving Inhabited

def pricedTerms (c : PriceRow) :=
  terms c.form ++ centeredTerms c.step1 w1 ++ centeredTerms c.step3 w3 ++ centeredTerms c.step4 w4
def valid (c : PriceRow) := (decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Shape c.form) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget c.form) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (pricedTerms c)

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}
variable {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s}

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem exclude (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (c : PriceRow) (ok : valid c=true) (codes : List Nat)
    (routes : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.routes c.form (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges s) codes=true) : False := by
  obtain ⟨both,ck⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,budget⟩ := Bool.and_eq_true_iff.mp both
  have positive := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (pricedTerms c) ck (coord P.points)
  simp only [pricedTerms,eval_append,eval_center] at positive
  obtain ⟨_,h1,h3,h4⟩ := centered_from_physical_gaps P.winds
  have a := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c.step1:ℝ)) h1
  have b := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c.step3:ℝ)) h3
  have e := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c.step4:ℝ)) h4
  have low := lower_of_eval c.form (of_decide_eq_true shape) P.points P.winds.unit_length
    (by linarith only [positive,a,b,e])
  apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_from_lower P L cap c.form low budget
  apply priced_energy_bound L.covering.1
  intro rod mem
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  have hs := (Bool.and_eq_true_iff.mp routes).2
  have path := List.all_eq_true.mp hs (rod,i) (List.mk_mem_zipIdx_iff_getElem?.mpr index)
  apply checkPath_sound L.covering.1 _ path
  intro uv yes
  exact P.bounds uv (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.mem_rodList (sheet := s) (uv := uv) |>.mp yes)

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired
