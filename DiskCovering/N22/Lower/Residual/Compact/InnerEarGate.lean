module

public import DiskCovering.N22.Lower.Residual.InnerEarEndpoint
public import DiskCovering.N22.Lower.Residual.Compact.RectangleGate

@[expose] public section

/-!
The five complete inner-ear witness bands.  Every row uses the same actual
responsibility arc at both ends of an edge.  The A/B prices add to twice
the ordinary price.  The inner angle in A is measured from the same actual
III-face witness; it is not a separately optimized scalar variable.
-/

namespace DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
open Geometry.Basic (length length_le_of_sq_le length_vsub_triangle sqNorm vsub)

open DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives DiskCovering.N22.Lower.Residual.Compact.RectangleGate DiskCovering.N22.Lower.Residual.RadialCalculus DiskCovering.N22.Lower.Residual.MarkedCalculus
open DiskCovering.N22.Lower.Residual.BallEndpoint

structure Certificate (na nd : ℕ) where
  sLo : ℚ
  sHi : ℚ
  mixing : ℚ
  price : ℚ
  transfer : ℚ
  interceptF : ℚ
  interceptA : ℚ
  interceptB : ℚ
  arcCut : Fin (na+1) → ℚ
  radial : Fin na → RadialLower
  dCut : Fin (nd+1) → ℚ
  inner : Fin nd → DiskCovering.N22.Lower.Residual.InnerEarEndpoint.Certificate
  free : Fin na → BallCap
  middle : Fin na → BallCap
  cell : Fin na → Fin nd → BallCap

def basicCheck {na nd} (c : Certificate na nd) : Bool := decide
  (0<na ∧ 0<nd ∧ 0≤c.sLo ∧ c.sLo≤c.sHi ∧
    0≤c.mixing ∧ c.mixing≤1 ∧ 0≤c.transfer ∧ c.transfer≤c.price ∧
    c.arcCut 0=0 ∧ c.arcCut (Fin.last na)=DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
    c.dCut 0=1 ∧ c.dCut (Fin.last nd)=c.sHi+1)

def rowCheck {na nd} (c : Certificate na nd) (i : Fin na) : Bool :=
  ((radialCheck (c.arcCut i.castSucc) (c.radial i) &&
    ballCheck ((c.radial i).lower-1) 1 0 (c.free i)) &&
    decide ((c.free i).useSine=true ∧
      (c.free i).upper+c.price*c.arcCut i.succ≤c.interceptF)) &&
  (if (c.radial i).lower-2≤c.sHi+1 then
    ballCheck ((c.radial i).lower-1) 1 (c.sHi+1) (c.middle i) &&
    decide (c.mixing*(c.middle i).upper+
      (c.price-c.transfer)*c.arcCut i.succ≤c.interceptB)
  else true)

def cellCheck {na nd} (c : Certificate na nd) (i : Fin na) (j : Fin nd) : Bool :=
  if (c.radial i).lower-2≤c.dCut j.succ then
    ballCheck ((c.radial i).lower-1) 1 (c.dCut j.succ) (c.cell i j) &&
    decide (c.mixing*(c.cell i j).upper+(1-c.mixing)*(c.inner j).upper+
      (c.price+c.transfer)*c.arcCut i.succ≤c.interceptA)
  else true

def check {na nd} (c : Certificate na nd) : Bool :=
  ((basicCheck c && decide (∀ i,rowCheck c i=true)) &&
    decide (∀ j,DiskCovering.N22.Lower.Residual.InnerEarEndpoint.check c.sLo c.sHi (c.dCut j.castSucc) (c.inner j)=true)) &&
    decide (∀ i j,cellCheck c i j=true)

theorem basic_of_check {na nd} (c : Certificate na nd) (hc : check c=true) :
    0<na ∧ 0<nd ∧ 0≤c.sLo ∧ c.sLo≤c.sHi ∧
    0≤c.mixing ∧ c.mixing≤1 ∧ 0≤c.transfer ∧ c.transfer≤c.price ∧
    c.arcCut 0=0 ∧ c.arcCut (Fin.last na)=DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
    c.dCut 0=1 ∧ c.dCut (Fin.last nd)=c.sHi+1 := by
  have hh := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hbasic := hh.1.1.1
  unfold basicCheck at hbasic
  exact of_decide_eq_true hbasic

theorem row_of_check {na nd} (c : Certificate na nd) (hc : check c=true) (i : Fin na) :
    rowCheck c i=true := by
  have hh := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1.1.2 i

theorem cell_of_check {na nd} (c : Certificate na nd) (hc : check c=true)
    (i : Fin na) (j : Fin nd) : cellCheck c i j=true := by
  have hh := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.2 i j

theorem inner_of_check {na nd} (c : Certificate na nd) (hc : check c=true) (j : Fin nd) :
    DiskCovering.N22.Lower.Residual.InnerEarEndpoint.check c.sLo c.sHi (c.dCut j.castSucc) (c.inner j)=true := by
  have hh := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1.2 j

theorem arc_cell {na nd} (c : Certificate na nd) (hc : check c=true)
    {a : ℝ} (ha : a∈physical U) :
    ∃ i : Fin na,(c.arcCut i.castSucc : ℝ)≤a ∧ a≤(c.arcCut i.succ : ℝ) := by
  obtain ⟨hna,_,_,_,_,_,_,_,ha0,ha1,_,_⟩ := basic_of_check c hc
  have hacap : a≤(DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap : ℝ) :=
    ha.2.trans (by simpa [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap,arcCap] using
      DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cap_bound)
  exact finite_mesh_cover hna (fun i => (c.arcCut i : ℝ))
    (by simpa only [ha0,Rat.cast_zero] using ha.1)
    (by simpa only [ha1] using hacap)

theorem row_radius {na nd} (c : Certificate na nd) (hc : check c=true)
    {a : ℝ} (ha : a∈physical U) (i : Fin na) (hi : (c.arcCut i.castSucc : ℝ)≤a) :
    ((c.radial i).lower : ℝ)≤radial U a := by
  have hr := row_of_check c hc i
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  exact radialCheck_sound_after _ _ hr.1.1.1 ha hi

theorem endpoint_lower {a d : ℝ} (g : Geometry .ordinary a d) {T : ℝ}
    (hT : T≤radial U a) : T-2≤d := by
  have hw : T-1≤length g.first := by
    have hg := g.first_lower
    simp only [offset,Rat.cast_one] at hg
    linarith
  have hh := endpoint_radius_lower (by norm_num : (0 : ℝ)≤1) hw
    (by simpa only [ballRadius,Rat.cast_one,one_pow] using g.contact)
  rw [g.second_radius] at hh
  linarith

theorem ball_bound {a d : ℝ} (g : Geometry .ordinary a d)
    (T D : ℚ) (b : BallCap) (hc : ballCheck (T-1) 1 D b=true)
    (hT : (T : ℝ)≤radial U a) (hD : b.useSine=false→d≤(D : ℝ)) :
    g.angle≤(b.upper : ℝ) := by
  have hw : ((T-1 : ℚ) : ℝ)≤length g.first := by
    have hg := g.first_lower
    simp only [offset,Rat.cast_one] at hg
    push_cast
    linarith
  exact ballCheck_sound _ _ _ _ hc hw g.second_pos
    (fun hm => by rw [g.second_radius]; exact hD hm)
    (by simpa only [ballRadius] using g.contact)

theorem free_bound {na nd} (c : Certificate na nd) (hc : check c=true)
    {a d : ℝ} (ha : a∈physical U) (g : Geometry .ordinary a d) :
    g.angle+(c.price : ℝ)*a≤(c.interceptF : ℝ) := by
  obtain ⟨_,_,_,_,_,_,ht0,htp,_,_,_,_⟩ := basic_of_check c hc
  have hp : (0 : ℝ)≤c.price := by exact_mod_cast (le_trans ht0 htp)
  obtain ⟨i,hilo,hihi⟩ := arc_cell c hc ha
  have hT := row_radius c hc ha i hilo
  have hr := row_of_check c hc i
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hang := ball_bound g _ _ _ hr.1.1.2 hT (fun hm => by
    have hf := hr.1.2.1
    simp [hm] at hf)
  have hprice := mul_le_mul_of_nonneg_left hihi hp
  have hbudget : ((c.free i).upper : ℝ)+(c.price : ℝ)*(c.arcCut i.succ : ℝ)≤
      (c.interceptF : ℝ) := by exact_mod_cast hr.1.2.2
  linarith

theorem middle_bound {na nd} (c : Certificate na nd) (hc : check c=true)
    {a d : ℝ} (ha : a∈physical U) (g : Geometry .ordinary a d)
    (hd : d≤(c.sHi : ℝ)+1) :
    (c.mixing : ℝ)*g.angle+(c.price-c.transfer : ℚ)*a≤(c.interceptB : ℝ) := by
  obtain ⟨_,_,_,_,hα0,_,_,htp,_,_,_,_⟩ := basic_of_check c hc
  have hα : (0 : ℝ)≤c.mixing := by exact_mod_cast hα0
  have hp : (0 : ℝ)≤(c.price-c.transfer : ℚ) := by exact_mod_cast sub_nonneg.mpr htp
  obtain ⟨i,hilo,hihi⟩ := arc_cell c hc ha
  have hT := row_radius c hc ha i hilo
  have hfeas : (c.radial i).lower-2≤c.sHi+1 := by
    have hh := (endpoint_lower g hT).trans hd
    exact_mod_cast hh
  have hr := row_of_check c hc i
  simp only [rowCheck,hfeas,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hr
  have he := ball_bound g _ _ _ hr.2.1 hT (fun _ => by exact_mod_cast hd)
  have he' := mul_le_mul_of_nonneg_left he hα
  have hp' := mul_le_mul_of_nonneg_left hihi hp
  have hbudget : (c.mixing : ℝ)*((c.middle i).upper : ℝ)+
      ((c.price-c.transfer : ℚ) : ℝ)*(c.arcCut i.succ : ℝ)≤(c.interceptB : ℝ) := by
    exact_mod_cast hr.2.2
  linarith

theorem endpoint_radius_upper {z y : Point} {s : ℝ}
    (hc : sqDist y z≤1) (hz : length z≤s) : length y≤s+1 := by
  have hd := length_le_of_sq_le (p := vsub y z) (by norm_num : (0 : ℝ)≤1)
    (show sqNorm (vsub y z) ≤ (1:ℝ)^2 by rw [one_pow]; exact hc)
  have ht := length_vsub_triangle y z (0,0)
  simp only [vsub,sub_zero] at ht
  change length y≤length (vsub y z)+length z at ht
  linarith

theorem outer_bound {na nd} (c : Certificate na nd) (hc : check c=true)
    {a d : ℝ} (ha : a∈physical U) (g : Geometry .ordinary a d)
    (z : Point) (hy : 1<length g.second) (hcontact : sqDist g.second z≤1)
    (hs : (c.sLo : ℝ)≤length z ∧ length z≤(c.sHi : ℝ)) :
    (c.mixing : ℝ)*g.angle+(1-(c.mixing : ℝ))*(Geometry.Basic.VectorAngle.angle z g.second/Real.pi)+
      (c.price+c.transfer : ℚ)*a≤(c.interceptA : ℝ) := by
  obtain ⟨_,hnd,_,_,hα0,hα1,ht0,htp,_,_,hd0,hd1⟩ := basic_of_check c hc
  have hα : (0 : ℝ)≤c.mixing := by exact_mod_cast hα0
  have hα' : (c.mixing : ℝ)≤1 := by exact_mod_cast hα1
  have hp : (0 : ℝ)≤(c.price+c.transfer : ℚ) := by
    exact_mod_cast (show (0 : ℚ)≤c.price+c.transfer by linarith)
  obtain ⟨i,hilo,hihi⟩ := arc_cell c hc ha
  have hT := row_radius c hc ha i hilo
  have hdlo : 1≤d := by rw [← g.second_radius]; exact hy.le
  have hdhi : d≤(c.sHi : ℝ)+1 := by
    rw [← g.second_radius]
    exact endpoint_radius_upper hcontact hs.2
  obtain ⟨j,hjlo,hjhi⟩ := finite_mesh_cover hnd (fun j => (c.dCut j : ℝ))
    (by simpa only [hd0,Rat.cast_one] using hdlo)
    (by simpa only [hd1,Rat.cast_add,Rat.cast_one] using hdhi)
  have hfeas : (c.radial i).lower-2≤c.dCut j.succ := by
    exact_mod_cast (endpoint_lower g hT).trans hjhi
  have hj := cell_of_check c hc i j
  simp only [cellCheck,hfeas,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hj
  have hE := ball_bound g _ _ _ hj.1 hT (fun _ => hjhi)
  have hL := DiskCovering.N22.Lower.Residual.InnerEarEndpoint.check_sound _ _ _ _ (inner_of_check c hc j)
    hy hcontact hs (by rw [g.second_radius]; exact hjlo)
  have hE' := mul_le_mul_of_nonneg_left hE hα
  have hL' := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hα')
  have hp' := mul_le_mul_of_nonneg_left hihi hp
  have hbudget : (c.mixing : ℝ)*((c.cell i j).upper : ℝ)+
      (1-(c.mixing : ℝ))*((c.inner j).upper : ℝ)+
      ((c.price+c.transfer : ℚ) : ℝ)*(c.arcCut i.succ : ℝ)≤(c.interceptA : ℝ) := by
    exact_mod_cast hj.2
  linarith

end DiskCovering.N22.Lower.Residual.Compact.InnerEarGate
