module

public import DiskCovering.N29.Lower.B16.K11.CoreCut
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.N29.Lower.B16.K11.CoreCut
meta import DiskCovering.Energy.Schur.HermitianSchur

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
open Geometry.Basic (cross sqNorm vsub)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (polygon)
open scoped BigOperators
open Fin.NatCast

def ap := (29389:ℚ)/100000
def bp := (95111:ℚ)/200000
def rimV (j : Fin 5) : Fin 10 := ⟨j.val,by omega⟩
def wV (j : Fin 5) : Fin 10 := ⟨5+j.val,by omega⟩
def piece (j : Fin 5) : Terms 10 := [
  (-(1/2),.cross (rimV j) (rimV (j+1))), (ap,.norm (wV j)),
  (bp,.rod (wV j) (rimV j)),(bp,.rod (wV j) (rimV (j+1)))]
def all := (List.ofFn piece).flatten

theorem pentagonCheck : DiskCovering.Energy.Schur.Exact.HermitianSchur.check all=true := by native_decide

noncomputable section
private theorem add {n : Nat} (z : Fin n→Point) (l k : Terms n) : eval z (l++k)=eval z l+eval z k := by
  induction l with
  | nil => simp [eval]
  | cons t ts ih => simp [eval,ih,add_assoc]

private theorem loop (z : Fin 10→Point) (ts : List (Terms 10)) :
    eval z ts.flatten=(ts.map (eval z)).sum := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [List.flatten_cons,add,ih]

theorem pentagon (x : Fin 5→Point) (c : Point) (r : ℝ)
    (sources : ∀ j,∃ w, sqDist w c≤r^2 ∧ sqDist w (x j)≤r^2 ∧ sqDist w (x (j+1))≤r^2) :
    polygon x≤(249/40:ℝ)*r^2 := by
  choose w center left right using sources
  let z : Fin 10→Point := fun i => if h : i.val<5 then vsub (x ⟨i.val,h⟩) c else vsub (w ⟨i.val-5,by omega⟩) c
  have rim (i : Fin 5) : z (rimV i)=vsub (x i) c := by simp [z,rimV,i.isLt]
  have hubs (i : Fin 5) : z (wV i)=vsub (w i) c := by simp [z,wV,show ¬5+i.val<5 by omega]
  have rod (u v : Point) : sqDist (vsub u c) (vsub v c)=sqDist u v := by dsimp [sqDist,vsub];ring
  have pay (i : Fin 5) : eval z (piece i)≤
      (249/200:ℝ)*r^2-cross (vsub (x i) c) (vsub (x (i+1)) c)/2 := by
    simp only [piece,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,rim,hubs,rod,Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    have rep : sqNorm (vsub (w i) c)=sqDist (w i) c := rfl
    rw [rep]
    norm_num [ap,bp]
    linarith only [center i,left i,right i]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pay i)
  have pos := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound all pentagonCheck z
  rw [all,loop,List.map_ofFn,List.sum_ofFn] at pos
  change 0≤∑ i,eval z (piece i) at pos
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Finset.sum_div] at sum
  have centered : (∑ i : Fin 5,cross (vsub (x i) c) (vsub (x (i+1)) c))=∑ i : Fin 5,cross (x i) (x (i+1)) := by
    norm_num [Fin.sum_univ_succ,cross,vsub,Fin.add_def,Fin.succ_mk]; ring
  rw [centered] at sum
  unfold polygon
  linarith only [pos,sum]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear
