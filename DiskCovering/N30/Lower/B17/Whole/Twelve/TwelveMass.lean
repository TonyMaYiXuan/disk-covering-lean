module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger
public import DiskCovering.N30.Lower.B17.OneDeep.ElevenPaid

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.OneDeep DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical

noncomputable section

def radii : Fin 6 → ℝ := ![27/10,11/4,29/10,31/10,33/10,67/20]
def weight : Fin 6 → ℝ := ![16919/1000000,11199/200000,136431/1000000,80607/1000000,8739/500000,18573/500000]
def w : ℝ := 47733/200000
def mu : ℝ := 164433/500000
def b : ℝ := -12/5
def c : ℝ := 19/20
def phi (t : ℝ) := ∑ j, weight j * OneDeep.Eleven.beta (radii j) t

private theorem massCoefficient :
    1+w+mu+(∑ j, weight j) = (1912107/1000000 : ℝ) := by
  norm_num [w,mu,weight,Fin.sum_univ_succ]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem six_circles {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z}) :
    (∑ j,weight j)*Real.pi ≤ ∑ i∈Finset.univ.erase z,phi (length (scaledSite M.diagram i)) := by
  have bounds (j : Fin 6) : 1+OneDeep.Eleven.E < radii j ∧ radii j*upperRadius ≤ 1 ∧ 0 ≤ weight j := by
    fin_cases j <;> norm_num [radii,weight,OneDeep.Eleven.E,upperRadius,upperRadiusQ]
  have one (j : Fin 6) := mul_le_mul_of_nonneg_left
    (OneDeep.Eleven.circle_payment M single (bounds j).1 (bounds j).2.1) (bounds j).2.2
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  simp only [Finset.mul_sum] at all
  rw [Finset.sum_mul]
  exact all.trans_eq Finset.sum_comm

def ownerPhi (o : Fin M.diagram.B) := phi (length (scaledSite M.diagram (M.diagram.boundary.owner o)))
def shellPhi (i : Fin P.size) := phi (length (scaledSite M.diagram (P.vertex i)))
def shellShare (o : Fin M.diagram.B) :=
  ∑ i, (OneDeep.GroupWindow.legs M.diagram P o i : ℝ)*shellPhi M P i/2

theorem shell_shares : (∑ o,shellShare M P o) = ∑ i,shellPhi M P i := by
  unfold shellShare
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_div,← Finset.sum_mul]
  have two : (∑ o, (OneDeep.GroupWindow.legs M.diagram P o i : ℝ)) = 2 := by
    exact_mod_cast OneDeep.GroupWindow.two_legs M.diagram P i
  rw [two]
  ring

def rim (theta : Fin M.diagram.B→ℝ) (o : Fin M.diagram.B) :=
  (w-theta o)*OneDeep.MixedRim.totalFee M P o+(theta o)*OneDeep.MixedRim.outerAngle M o

def source (z : Fin M.diagram.m) (q : Fin M.diagram.B→ℝ) (o : Fin M.diagram.B) :=
  let D:=M.diagram
  let X:=scaledSite D z
  q o * (∑ i,(OneDeep.GroupWindow.share D P z o i : ℝ)*capMass b c (length (scaledSite D (P.vertex i)))
    (length (vsub (scaledSite D (P.vertex i)) X)) (sqNorm X))+
  (1-q o)*(OneDeep.GroupWindow.limit D P z o : ℝ)*OneDeep.DiskMass.envelope b c 3
    (length (scaledSite D (D.boundary.owner o))) (length (vsub (scaledSite D (D.boundary.owner o)) X)) OneDeep.Eleven.E

def ownerBill (z : Fin M.diagram.m) (theta q : Fin M.diagram.B→ℝ) (o : Fin M.diagram.B) :=
  OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q (length (scaledSite M.diagram (M.diagram.boundary.owner o)))+
  ownerPhi M o + shellShare M P o + rim M P theta o + (mu/2)*source M P z q o

/-- All five charges use one original owner, one ring, the same source centre and the same density. -/
theorem lower {z : Fin M.diagram.m} (whole : originalBlock M.root = M.diagram.interiorSites)
    (shape : Classification.OriginalShape.Shape M P) (size : 0<P.size) (single : deepSites M.diagram.center={z})
    (window : OneDeep.GroupWindow.WindowBudget M P z) (theta q : Fin M.diagram.B→ℝ)
    (ht : ∀o,theta o∈Set.Icc (0:ℝ) w) (hq : ∀o,q o∈Set.Icc (0:ℝ) 1) :
    (1912107/1000000:ℝ)*Real.pi ≤ ∑ o,ownerBill M P z theta q o := by
  let D:=M.diagram
  have star := window q hq b c OneDeep.Eleven.E (by norm_num [c]) (by norm_num [OneDeep.Eleven.E])
    (by simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) (OneDeep.Eleven.z_bound M single) 2)
    (by norm_num [densityMinimum,minimumPoint,b,c,OneDeep.Eleven.E])
  change 2*Real.pi ≤ ∑o,source M P z q o at star
  have shared := mul_le_mul_of_nonneg_left star (by norm_num [mu] : 0 ≤ mu/2)
  have outer := OneDeep.MixedRim.weighted M P size shape.turn w (by norm_num [w]) theta ht
  change w*Real.pi ≤ ∑ o,rim M P theta o at outer
  have circle := six_circles M single
  rw [OneDeep.Eleven.split_sites M P single] at circle
  have empty : Classification.ShortCaps.annex M = ∅ := by simp [Classification.ShortCaps.annex,whole]
  rw [empty,Finset.sum_empty,add_zero] at circle
  change (∑ j,weight j)*Real.pi ≤ (∑ i,shellPhi M P i)+(∑ o,ownerPhi M o) at circle
  have wall := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => OneDeep.Eleven.actual_arc M o)
  rw [D.halfArc_sum] at wall
  simp only [ownerBill,Finset.sum_add_distrib,←Finset.mul_sum,shell_shares]
  rw [←massCoefficient]
  linarith only [shared,outer,circle,wall]

def price (z : Fin M.diagram.m) (o : Fin M.diagram.B) :=
  (377/2000:ℝ)*OneDeep.EdgeGroups.group M.diagram P z o .neighbors+
  (19/100:ℝ)*OneDeep.EdgeGroups.group M.diagram P z o .exterior+
  (37/200:ℝ)*OneDeep.EdgeGroups.group M.diagram P z o .mixed+(2203/10000)

theorem pooled (hb : M.diagram.B=17) (z : Fin M.diagram.m) :
    (∑o,price M P z o) = (377/2000:ℝ)*OneDeep.EdgeGroups.total M.diagram P z .neighbors+
      (19/100:ℝ)*OneDeep.EdgeGroups.total M.diagram P z .exterior+
      (37/200:ℝ)*OneDeep.EdgeGroups.total M.diagram P z .mixed+17*(2203/10000) := by
  simp only [price,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,OneDeep.EdgeGroups.pooled,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,hb,nsmul_eq_mul,Nat.cast_ofNat]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass
