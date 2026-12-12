module

public import DiskCovering.N29.Lower.B15.TwoStepEndpoint
public import DiskCovering.N29.Lower.B15.Four.CrossedPhysical
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

/-- Scalar domain of the actual pair of owners and their true rim handover.
A common radius or a presumed bound on their radial difference is unnecessary. -/
structure StripAt (ref t φ P V L : ℝ) : Prop where
  angle : 0<t ∧ t≤9/20
  phase : 0≤φ ∧ φ≤Real.pi/2
  inner : 49/4≤P
  variance : 0≤V
  chord : L=2*Real.sin φ
  gram : L^2=V+2*P*(1-Real.cos t)
  hand : (ref^2-1)*Real.sin φ≤P*Real.sin (t+φ)

abbrev Strip := StripAt ((Root.cap:ℝ)⁻¹)

theorem StripAt.weaken {q q' t φ P V L : ℝ} (H : StripAt q t φ P V L) (lo : 0≤q') (bound : q'≤q) : StripAt q' t φ P V L := by
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi H.phase.1 (by linarith only [H.phase.2,Real.pi_pos])
  exact ⟨H.angle,H.phase,H.inner,H.variance,H.chord,H.gram,
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ lo bound 2) 1) sn).trans H.hand⟩

theorem chart_at {a b h : Point} (ray : 0<cross a b) (ref q : ℝ) (origin : length h=q) (Q : 9/2≤ref) (rad : ref≤q)
    (stopA : sqDist h a≤1) (stopB : sqDist h b≤1) (tie : sqDist h a=sqDist h b) :
    StripAt ref (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)) := by
  let t:=angle a b
  let L:=length (vsub a b)
  have qp : 1<q:=by linarith only [Q,rad]
  have far {p : Point} (near : sqDist h p≤1) : 7/2≤length p:=by
    have span:=length_vsub_triangle h p (0,0)
    rw [length_vsub_zero,length_vsub_zero,origin] at span
    have one:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using near)
    linarith only [Q,rad,one,span]
  have prod := mul_le_mul (far stopA) (far stopB) (by norm_num : 0≤(7/2:ℝ)) (length_nonneg _)
  have step:=length_vsub_triangle a h b
  rw [length_vsub_swap a h] at step
  have lo:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using stopA)
  have hi:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using stopB)
  have non : 0≤L:=length_nonneg _
  have small : L/2≤1:=by linarith only [step,lo,hi]
  have sinφ : Real.sin (halfChord a b)=L/2:=Real.sin_arcsin (by linarith only [non]) small
  have φ0 : 0≤halfChord a b:=Real.arcsin_nonneg.mpr (div_nonneg non (by norm_num))
  have τ:=(angle_pos_lt_pi_of_cross_pos ray).1
  have H:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.polar (A:=a) (B:=b) (H:=h) qp origin (by simpa only [sqDist_swap a h] using stopA) (by simpa only [sqDist_swap b h] using stopB)
  have bound : q*Real.sin (t/2)≤1:=H.2.1
  have upper : Real.sin (t/2)≤2/9:=by
    have inv : q⁻¹≤(9/2:ℝ)⁻¹:=(inv_le_inv₀ (by linarith only [qp] : 0<q) (by norm_num : (0:ℝ)<9/2)).mpr (Q.trans rad)
    apply le_trans _ (show q⁻¹≤2/9 by norm_num at inv;exact inv)
    rw [inv_eq_one_div,le_div_iff₀ (by linarith only [qp] : 0<q)];linarith only [bound]
  have turn : t≤9/20:=by
    have v :=Real.sin_ge_sub_cube (by norm_num : 0≤(9/40:ℝ))
    have h : Real.sin (t/2)≤Real.sin (9/40):=upper.trans (by norm_num at v ⊢; linarith only [v])
    have lim:=(angle_mem_Icc a b).2
    have cap:=Real.arcsin_le_arcsin h
    rw [Real.arcsin_sin (by linarith only [τ,Real.pi_pos]) (by linarith only [lim]),
      Real.arcsin_sin (by linarith only [Real.pi_pos] : -(Real.pi/2)≤9/40) (by linarith only [Real.pi_gt_three])] at cap
    linarith only [cap]
  have perp:=product_ge ray.le tie stopA
  have g : sqNorm h=q^2:=by rw [←length_sq,origin]
  rw [g] at perp
  have lb :=mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ (by linarith only [Q] : 0≤ref) rad 2) 1)
    (show 0≤Real.sin (halfChord a b) by rw [sinφ];linarith only [non])
  refine ⟨⟨τ,turn⟩,⟨φ0,Real.arcsin_le_pi_div_two _⟩,by linarith only [prod],sq_nonneg _,by linarith only [sinφ],?_,lb.trans perp⟩
  have metric : L^2=sqNorm a+sqNorm b-2*dot a b:=by dsimp only [L];rw [length_sq];dsimp [sqNorm,vsub,dot];ring
  rw [←length_sq a,←length_sq b,Geometry.Basic.VectorAngle.gram] at metric
  linarith only [metric]

theorem chart {a b h : Point} (ray : 0<cross a b) (q : ℝ) (origin : length h=q) (rad : (Root.cap:ℝ)⁻¹≤q)
    (stopA : sqDist h a≤1) (stopB : sqDist h b≤1) (tie : sqDist h a=sqDist h b) :
    Strip (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)) :=
  chart_at ray _ q origin (by norm_num [Root.cap]) rad stopA stopB tie

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {m : ℕ} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def EdgeChart (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) : Prop :=
  ∀ i : O,let a:=outer D hb i;let b:=outer D hb (i+1)
    Strip (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b))

theorem physical_chart (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {hb : (positiveOwners d).card=15} {A : Full D Q v o} (paid : Measured A) : EdgeChart D hb := by
  intro i
  let a:=outer D hb i;let b:=outer D hb (i+1);let h:=switchPoint D.turns (slot hb i)
  let H:=vsmul r⁻¹ h
  have rp:=cover_radius_pos M.covering
  have orig:=paid.anchor (slot hb i)
  have tie : sqDist H a=sqDist H b := by
    simp only [H,a,b,outer,center,sqDist_vsmul]
    apply congrArg (r⁻¹^2*·)
    have same := orig.2.1
    change sqDist h (d (D.owner (slot hb i)))=sqDist h (d (D.owner (cycleNext (slot hb i)))) at same
    rw [show cycleNext (slot hb i)=slot hb (i+1) from slot_next hb i] at same
    exact same
  have reach : sqDist H a≤1 := by
    change sqDist (vsmul r⁻¹ h) (vsmul r⁻¹ _)≤1
    rw [sqDist_vsmul];exact (mul_le_mul_of_nonneg_left orig.2.2 (sq_nonneg _)).trans_eq (by field_simp [rp.ne'])
  have hand : length H=r⁻¹:=by
    change length (vsmul r⁻¹ h)=_
    rw [length_vsmul_nonneg _ _ (inv_pos.mpr rp).le]
    change r⁻¹*Real.sqrt (sqNorm h)=_;rw [show sqNorm h=1 from orig.1,Real.sqrt_one,mul_one]
  exact chart (ray_positive M rp i) _ hand ((inv_le_inv₀ (by norm_num [Root.cap]) rp).mpr cap) reach (tie ▸ reach) tie

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
