module

public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners switchPoint)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
namespace Price
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem polar : priceRun rate ceiling 0 1 fuel=true :=by native_decide
end Price

variable {n k : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n}
abbrev hand (D : PhysicalDiagram d mark r) (i : Index d) := switchPoint D.turns i
abbrev leg (A : Full D Q v o) (i : Index d) :=sqDist (hand D i) (d (A.third i))

theorem prices (A : Full D Q v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) (i : Index d) :
    let a:=d (D.owner i)
    let b:=d (D.owner (cycleNext i))
    (1/r)^2*leg A i+(146/5)*angle a b<8321/500 ∧
    (∀ h : ℝ,0<h → leg A i+(1+1/(2*h))*sqDist a b≤(5+2*h+2/h)*r^2) ∧
    DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (hand D i) (d (A.third i)) a b+(49/10)*sqDist (hand D i) a≤(59/10)*r^2 :=by
  let a:=d (D.owner i);let b:=d (D.owner (cycleNext i))
  let s:=d (A.third i);let w:=Y.rimWitness i
  obtain ⟨unit,tie,capH⟩:=Y.anchor i
  have l := Y.rimRods i
  have ah : sqDist a (hand D i)≤r^2:=(sqDist_swap _ _).trans_le capH
  have bh : sqDist b (hand D i)≤r^2:=(sqDist_swap _ _).trans_le (tie.symm.trans_le capH)
  have aw : sqDist a w≤r^2:=(sqDist_swap _ _).trans_le (l.2.1 _ (by simp [side]))
  have bw : sqDist b w≤r^2:=(sqDist_swap _ _).trans_le (l.2.1 _ (by simp [side]))
  have sw : sqDist s w≤r^2:=(sqDist_swap _ _).trans_le (l.2.1 _ (by simp [side]))
  have rp:=cover_radius_pos M.covering
  refine ⟨?_,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.tariff rp.le ah bh aw bw sw,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.original M coarse (by omega) A Y i⟩
  simpa only [rate,ceiling,Rat.cast_div,Rat.cast_ofNat] using
    B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.original_at rate ceiling (by decide +kernel) fuel Price.polar rp cap unit ah bh aw bw sw

theorem total (A : Full D Q v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) :
    (∑ i,leg A i)<16*(647/125)*r^2 :=by
  let a:=fun i=>d (D.owner i)
  let q:=1/r
  have each (i : Index d) : q^2*leg A i+(146/5)*angle (a i) (a (cycleNext i))<8321/500 :=
    (prices A Y M coarse cap hb i).1
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(each i).le)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Index,hb,nsmul_eq_mul,Nat.cast_ofNat] at sum
  have turns:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
  simp only [p,Geometry.Basic.OrthogonalPhase.scale_angle (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])] at turns
  change 2*Real.pi≤∑ i,angle (a i) (a (cycleNext i)) at turns
  have avg : q^2*(∑ i,leg A i)<16*(647/125):=by linarith only [turns,sum,Real.pi_gt_d6]
  have rp:=cover_radius_pos M.covering
  have unit : q^2*r^2=1:=by dsimp [q];field_simp [rp.ne']
  calc
    _=q^2*(∑ i,leg A i)*r^2:=by rw [mul_right_comm (q^2) _ (r^2),unit,one_mul]
    _<_:=mul_lt_mul_of_pos_right avg (sq_pos_of_pos rp)
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed
