module

public import DiskCovering.N30.Lower.Classification.CriticalRim
public import DiskCovering.N30.Lower.Geometry.ShortTurnPath
public import DiskCovering.Geometry.Rod.AngularWitness
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EightRim
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

def cap : ℝ := 0.21804

theorem radius_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) : D.rho ≤ cap :=
  hU.le.trans (by norm_num [upperRadius,upperRadiusQ,cap])

theorem chord {p q : Point} (hp : 0 < length p) :
    (length p+length q)*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q/2) ≤ length (vsub p q) := by
  obtain ⟨a,_,ha⟩ := DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hp
  have hb := DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=q) hp ha
  have hd := DiskCovering.Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle ha hb
    (eta:=DiskCovering.Geometry.Basic.VectorAngle.angle p q) (by rw [show a+DiskCovering.Geometry.Basic.SignedAngle.value p q-a=DiskCovering.Geometry.Basic.SignedAngle.value p q by ring, DiskCovering.Geometry.Basic.SignedAngle.cos_value])
  have hl : length (vsub p q)^2=sqDist p q := length_sq _
  have hs := mul_nonneg (sq_nonneg (length p-length q)) (sq_nonneg (Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q/2)))
  by_contra! h
  have hprod := mul_pos (sub_pos.mpr h) (show
      0 < (length p+length q)*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q/2)+length (vsub p q)
      by linarith only [h,length_nonneg (vsub p q)])
  nlinarith only [hd,hl,hs,hprod]

theorem radian_cap {p q : Point} (hp : 1-2*cap ≤ length p) (hq : 1-2*cap ≤ length q)
    (hs : length (vsub p q) ≤ 2*cap) : |DiskCovering.Geometry.Basic.SignedAngle.value p q| ≤ 0.795 := by
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  have hd := (chord (q:=q) (show 0 < length p by unfold cap at hp; linarith)).trans hs
  by_contra! hl
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ 0.795/2 by linarith [Real.pi_pos])
    (show DiskCovering.Geometry.Basic.VectorAngle.angle p q/2 ≤ Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).2])
    (show 0.795/2 ≤ DiskCovering.Geometry.Basic.VectorAngle.angle p q/2 by linarith)
  have hc := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.795/2)
  have hlow : (2*(1-2*cap))*(0.795/2-(0.795/2)^3/6) ≤
      (length p+length q)*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q/2) :=
    mul_le_mul (by linarith) (hc.le.trans hm) (by norm_num) (add_nonneg (length_nonneg p) (length_nonneg q))
  unfold cap at hd hlow
  linarith only [hd,hlow]

/-- A linear majorant for the radial sum at one physical carrier step. -/
theorem radial_price {p q : Point} (hp : 0 < length p) (hl : 0.718 ≤ DiskCovering.Geometry.Basic.SignedAngle.value p q)
    (hu : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ 0.795) (hd : length (vsub p q) ≤ 2*cap) :
    length p+length q ≤ 2.4-1.595*DiskCovering.Geometry.Basic.SignedAngle.value p q := by
  let t := DiskCovering.Geometry.Basic.SignedAngle.value p q
  have h1 : 0.718 ≤ t := hl
  have h2 : t ≤ 0.795 := hu
  have hz : 0 ≤ t := by linarith
  have he : DiskCovering.Geometry.Basic.VectorAngle.angle p q = t := (DiskCovering.Geometry.Basic.SignedAngle.abs_value p q).symm.trans (abs_of_nonneg hz)
  have hs := Real.sin_ge_sub_cube (by linarith : 0 ≤ t/2)
  have hsq := pow_le_pow_left₀ hz h2 2
  have hlin : 0.4868*t ≤ Real.sin (t/2) := by
    nlinarith only [hs,mul_nonneg hz (sub_nonneg.mpr hsq),hz]
  have hpoly : 2*cap < (2.4-1.595*t)*(0.4868*t) := by
    unfold cap
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),h1,h2]
  have hbound := (chord (q:=q) hp).trans hd
  rw [he] at hbound
  have hp' := mul_le_mul_of_nonneg_left hlin (add_nonneg (length_nonneg p) (length_nonneg q))
  by_contra! hh
  have hh' := mul_lt_mul_of_pos_right hh (show 0<0.4868*t by linarith)
  linarith only [hh',hpoly,hp',hbound]

theorem angles {k : ℕ} (hk : k=8) (w : Fin k → Point)
    (hr : ∀ i, 1-2*cap ≤ length (w i))
    (hd : ∀ i, length (vsub (w i) (w (finRotate k i))) ≤ 2*cap)
    (hw : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (w i) (w (finRotate k i)))=1) :
    (∀ i, 0.718 ≤ DiskCovering.Geometry.Basic.SignedAngle.value (w i) (w (finRotate k i)) ∧
      DiskCovering.Geometry.Basic.SignedAngle.value (w i) (w (finRotate k i)) ≤ 0.795) ∧
    (∑ i, length (w i)) ≤ 8*(1-2*cap)+0.078 := by
  subst k
  let t := fun i : Fin 8 => DiskCovering.Geometry.Basic.SignedAngle.value (w i) (w (finRotate 8 i))
  have hsum : (∑ i, t i)=2*Real.pi := by
    change (∑ i, t i/(2*Real.pi))=1 at hw
    rw [← Finset.sum_div] at hw
    exact (div_eq_iff (by positivity)).mp hw |>.trans (one_mul _)
  have hu (i : Fin 8) : t i ≤ 0.795 :=
    (le_abs_self _).trans (radian_cap (hr i) (hr _) (hd i))
  have hl (i : Fin 8) : 0.718 ≤ t i := by
    have hrest := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => hu j)
    have he := Finset.sum_erase_add Finset.univ t (Finset.mem_univ i)
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] at hrest
    norm_num at hrest
    linarith only [hrest,he,hsum,Real.pi_gt_d4]
  refine ⟨fun i => ⟨hl i,hu i⟩,?_⟩
  have hprice := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    radial_price (show 0<length (w i) by have h:=hr i; unfold cap at h; linarith)
      (hl i) (hu i) (hd i))
  change (∑ i, (length (w i)+length (w (finRotate 8 i)))) ≤ (∑ i, (2.4-1.595*t i)) at hprice
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate 8) (fun i => length (w i)),
    Finset.sum_sub_distrib,← Finset.mul_sum,hsum] at hprice
  norm_num at hprice
  unfold cap
  linarith only [hprice,Real.pi_gt_d4]

theorem common_turn {p q o : Point} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ cap)
    (ho : 1-r ≤ length o) (hp : sqDist p o ≤ r^2) (hq : sqDist q o ≤ r^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn p q| ≤ 0.091 := by
  unfold cap at hu
  have hpos : 0 < length o := by linarith
  have h := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle hr (by linarith : r<length o) hp hq
  have hc := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.285)
  have hb : r / length o ≤ 0.28 := (div_le_iff₀ hpos).mpr (by linarith)
  have ha : Real.arcsin (r / length o) ≤ 0.285 :=
    (Real.arcsin_le_iff_le_sin' (by constructor <;> linarith [Real.pi_gt_d2])).mpr
      (hb.trans (by linarith only [hc]))
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h,ha,Real.pi_gt_d4]

theorem support_injective {k : ℕ} (hk : k=8) {α : Type*} (s : Fin k → α) (w : Fin k → Point)
    (hw : ∀ i, 0 < length (w i))
    (he : ∀ i, 0.718 ≤ DiskCovering.Geometry.Basic.SignedAngle.value (w i) (w (finRotate k i)) ∧
      DiskCovering.Geometry.Basic.SignedAngle.value (w i) (w (finRotate k i)) ≤ 0.795)
    (hs : ∀ i j, s i=s j → |DiskCovering.Geometry.Basic.SignedAngle.turn (w i) (w j)| ≤ 0.091) :
    Function.Injective s := by
  subst k
  intro i j hij
  by_contra hne
  have hpaths : ∀ a b : Fin 8, a≠b → ∃ t : Fin 8, 0<t.val ∧
      (finRotate 8)^[t.val] a=b := by decide +kernel
  obtain ⟨t,ht,hend⟩ := hpaths i j hne
  let idx := fun l : ℕ => (finRotate 8)^[l] i
  let p := fun l : ℕ => w (idx l)
  have he' (l : ℕ) : 0.11 ≤ DiskCovering.Geometry.Basic.SignedAngle.turn (p l) (p (l+1)) ∧
      DiskCovering.Geometry.Basic.SignedAngle.turn (p l) (p (l+1)) ≤ 0.127 := by
    have hstep : idx (l+1) = finRotate 8 (idx l) := Function.iterate_succ_apply' _ _ _
    dsimp only [p]
    rw [hstep]
    have h := he (idx l)
    constructor
    · apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
      linarith only [h.1,Real.pi_lt_d4]
    · apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
      linarith only [h.2,Real.pi_gt_d4]
  have hbound : |DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p t.val)| ≤ 0.091 := by
    simpa [p,idx,hend] using hs i j hij
  have htv : (t.val : ℝ) ≤ 7 := by exact_mod_cast (show t.val ≤ 7 by omega)
  have htv' : (1:ℝ) ≤ t.val := by exact_mod_cast (show 1≤t.val by omega)
  have heq := DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (p:=p) (n:=t.val) (F:=0.127)
    (fun l _ => hw (idx l)) (fun l _ => abs_le.mpr ⟨by linarith [(he' l).1],(he' l).2⟩)
    hbound (by linarith)
  have hlow := Finset.sum_le_sum (s:=Finset.range t.val) (fun l _ => (he' l).1)
  change (∑ _l ∈ Finset.range t.val, (0.11:ℝ)) ≤ DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» p t.val at hlow
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,heq] at hlow
  linarith only [hlow,htv',(abs_le.mp hbound).2]

end
end DiskCovering.N30.Lower.Classification.EightRim
