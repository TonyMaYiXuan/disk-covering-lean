module

public import DiskCovering.N30.Lower.B15.Endpoint.Angles
public import DiskCovering.Energy.SupportCapacity.SupportCapacityAngular

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius)
open Geometry.Radial (RadialStrictVoronoiCover)
open scoped BigOperators
open DiskCovering.N30.Lower.B15.Endpoint
noncomputable section

/-- A saturated end rod starts at (Q,0) and meets its original owner at
(Q-cos y,sin y). The other endpoint of the assigned arc is in that same disk. -/
theorem owner_half_arc {Q y a : ℝ} (hQ : 1<Q) (hy : 0≤y) (hY : y≤Real.pi)
    (ha : 0≤a) (hA : a<Real.pi/2)
    (hrod : sqDist (Q*Real.cos (2*a),Q*Real.sin (2*a)) (Q-Real.cos y,Real.sin y) ≤ 1) :
    a ≤ beta Q y := by
  by_cases hz : a=0
  · rw [hz]
    apply Real.arctan_nonneg.mpr
    exact div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hy,hY⟩) (by linarith [Real.cos_le_one y])
  have hpa : 0<Real.sin a := Real.sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne ha (Ne.symm hz)) (by linarith [Real.pi_pos])
  have hca : 0<Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hA⟩
  have hd : 0<Q-Real.cos y := by linarith [Real.cos_le_one y]
  have distance : sqDist (Q*Real.cos (2*a),Q*Real.sin (2*a)) (Q-Real.cos y,Real.sin y)-1 =
      4*Q*Real.sin a*((Q-Real.cos y)*Real.sin a-Real.sin y*Real.cos a) := by
    unfold sqDist
    dsimp
    have hcc := Real.sin_sq_add_cos_sq (2*a)
    have hyy := Real.sin_sq_add_cos_sq y
    calc
      _ = 2*Q*((Q-Real.cos y)*(1-Real.cos (2*a))-Real.sin y*Real.sin (2*a)) := by
        linear_combination Q^2*hcc+hyy
      _ = 4*Q*Real.sin a*((Q-Real.cos y)*Real.sin a-Real.sin y*Real.cos a) := by
        rw [Real.cos_two_mul', Real.sin_two_mul]
        linear_combination -(2*Q*(Q-Real.cos y))*(Real.sin_sq_add_cos_sq a)
  have hsign : (Q-Real.cos y)*Real.sin a ≤ Real.sin y*Real.cos a := by
    have hmul : 4*Q*Real.sin a*((Q-Real.cos y)*Real.sin a-Real.sin y*Real.cos a) ≤ 0 :=
      by rw [←distance]; exact sub_nonpos.mpr hrod
    have hpos : 0 < 4*Q*Real.sin a := by positivity
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hpos)
  have ht : Real.tan a ≤ Real.sin y/(Q-Real.cos y) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_div_iff₀ hca hd).mpr
    linarith
  have hh := Real.arctan_strictMono.monotone ht
  simpa only [beta,Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2)<a) hA] using hh

theorem endpoints_share_mean {Q u v : ℝ} (hQ : 2<Q) (hu : u ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hv : v ∈ Set.Icc (0:ℝ) (Real.pi/2)) :
    beta Q u+beta Q v ≤ 2*beta Q ((u+v)/2) := by
  have mem (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (Real.pi/2)) :
      p/Real.pi ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨div_nonneg hp.1 Real.pi_pos.le,(div_le_iff₀ Real.pi_pos).mpr (by linarith [hp.2])⟩
  have hc := Energy.SupportCapacity.angularCapacity_concaveOn .E (T:=Q+1) (by linarith)
  have half : 0 ≤ (1/2 : ℝ) := by norm_num
  have weights : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hh := hc.2 (mem u hu) (mem v hv) half half weights
  have hcap (z : ℝ) : Energy.SupportCapacity.angularCapacity .E (Q+1) (z/Real.pi) = beta Q z/Real.pi := by
    have hscale : Real.pi*(z/Real.pi)=z := by field_simp [Real.pi_ne_zero]
    simp only [Energy.SupportCapacity.angularCapacity,Energy.SupportCapacity.Ecore,beta,
      add_sub_cancel_right,hscale]
  simp only [smul_eq_mul] at hh
  rw [show 1/2*(u/Real.pi)+1/2*(v/Real.pi)=((u+v)/2)/Real.pi by ring,
    hcap,hcap,hcap] at hh
  have hh' := mul_le_mul_of_nonneg_right hh Real.pi_pos.le
  field_simp [Real.pi_ne_zero] at hh'
  linarith

/-- All rods share the same world frame and the same chord. The test
direction bisects the two extreme rod directions and is never chosen per rod. -/
theorem projected_window {m : ℕ} (hm : 0<m) {Q θ left right : ℝ}
    (hQ : 0≤Q) (hθ : 0≤θ) (hθ' : θ≤Real.pi/2) (hL : 0≤left) (hR : 0≤right)
    (ψ : Fin (2*m) → ℝ)
    (hwindow : ∀ e, θ+right ≤ ψ e ∧ ψ e ≤ Real.pi-θ-left)
    (hx : ∑ e,Real.cos (ψ e) = 0) (hy : ∑ e,Real.sin (ψ e) = 2*Q*Real.sin θ) :
    θ+(left+right)/2 ≤ Real.pi/2 ∧
    (m:ℝ)*Real.sin (θ+(left+right)/2) ≤ Q*Real.sin θ := by
  let w := θ+(left+right)/2
  let d := (right-left)/2
  have hw : w≤Real.pi/2 := by
    obtain ⟨h1,h2⟩ := hwindow ⟨0,by omega⟩
    dsimp [w]; linarith
  have hnon : 0≤w := by dsimp [w]; linarith
  have bound (e : Fin (2*m)) : Real.sin w ≤ Real.sin (ψ e-d) := by
    have h := hwindow e
    have lo : w≤ψ e-d := by dsimp [w,d]; linarith [h.1]
    have hi : ψ e-d≤Real.pi-w := by dsimp [w,d]; linarith [h.2]
    by_cases hm : ψ e-d ≤ Real.pi/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hm lo
    · rw [← Real.sin_pi_sub (ψ e-d)]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => bound e)
  simp only [Real.sin_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hx,hy,
    zero_mul,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at hsum
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ,by linarith [Real.pi_pos]⟩
  have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one d) (mul_nonneg (by linarith : 0≤2*Q) hsin)
  exact ⟨hw,by dsimp [w] at hsum; linarith only [hsum,hcos]⟩

/-- A single end parameter is obtained from the two actual end rods.
All the interior arcs enter only through their assigned lengths. -/
theorem common_end_from_rods {m s : ℕ} (hm : 0<m) {Q θ u v α a b : ℝ}
    (hQ : 2<Q) (hθ : 0≤θ) (hθ' : θ≤Real.pi/2)
    (hu : u ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hv : v ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (ha : 0≤a) (ha' : a<Real.pi/2) (hb : 0≤b) (hb' : b<Real.pi/2)
    (haRod : sqDist (Q*Real.cos (2*a),Q*Real.sin (2*a)) (Q-Real.cos u,Real.sin u)≤1)
    (hbRod : sqDist (Q*Real.cos (2*b),Q*Real.sin (2*b)) (Q-Real.cos v,Real.sin v)≤1)
    (w : Fin s → ℝ) (hcharge : θ = a+b+∑ i,w i) (hwi : ∀ i,w i≤α)
    (ψ : Fin (2*m) → ℝ) (hwin : ∀ e, θ+v≤ψ e ∧ ψ e≤Real.pi-θ-u)
    (hx : ∑ e,Real.cos (ψ e)=0) (hy : ∑ e,Real.sin (ψ e)=2*Q*Real.sin θ) :
    ∃ z : ℝ, 0≤z ∧ θ+z≤Real.pi/2 ∧ θ≤2*beta Q z+s*α ∧
      (m:ℝ)*Real.sin (θ+z) ≤ Q*Real.sin θ := by
  have h := projected_window hm (by linarith : 0≤Q) hθ hθ' hu.1 hv.1 ψ hwin hx hy
  have hleft := owner_half_arc (by linarith : 1<Q) hu.1 (by linarith [hu.2,Real.pi_pos]) ha ha' haRod
  have hright := owner_half_arc (by linarith : 1<Q) hv.1 (by linarith [hv.2,Real.pi_pos]) hb hb' hbRod
  have hmid := endpoints_share_mean hQ hu hv
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hwi i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact ⟨(u+v)/2, by linarith [hu.1,hv.1],h.1,by linarith only [hcharge,hleft,hright,hmid,hsum],h.2⟩

/-- End positions and assigned responsibilities suffice for the diagram
consumer. Each geometric premise is local to one of the original rods. -/
theorem physical_common_end_exit {n : ℕ} (D : RadialStrictVoronoiCover n radius)
    (hB : D.B=15) (l : Classification.OwnerWindows.LengthBand) (i j : Fin 15)
    (s m : ℕ) (hs : 0<s) (hm : 0<m) (hsize : l.steps=2*m)
    (hcount : DiskCovering.N30.Lower.B15.PhysicalLongCells.steps i j=s+2)
    (hshort : DiskCovering.N30.Lower.B15.PhysicalLongCells.delta D i j≤1/2)
    (path : DiskCovering.N30.Lower.B15.PhysicalLongCells.Joins D hB l i j)
    (θ q : ℝ) (hq : q=1/D.rho) (hθ : θ=Real.pi*DiskCovering.N30.Lower.B15.PhysicalLongCells.delta D i j)
    (hθ₀ : 0≤θ) (hθ₁ : θ≤Real.pi/2) (u v a b : ℝ)
    (hu : u∈Set.Icc (0:ℝ) (Real.pi/2)) (hv : v∈Set.Icc (0:ℝ) (Real.pi/2))
    (ha : 0≤a) (ha' : a<Real.pi/2) (hb : 0≤b) (hb' : b<Real.pi/2)
    (haRod : sqDist (q*Real.cos (2*a),q*Real.sin (2*a)) (q-Real.cos u,Real.sin u)≤1)
    (hbRod : sqDist (q*Real.cos (2*b),q*Real.sin (2*b)) (q-Real.cos v,Real.sin v)≤1)
    (w : Fin s → ℝ) (hw : θ=a+b+∑ k,w k) (hα : ∀ k,w k≤Real.arcsin D.rho)
    (ψ : Fin (2*m) → ℝ) (hwin : ∀ e, θ+v≤ψ e ∧ ψ e≤Real.pi-θ-u)
    (hx : ∑ e,Real.cos (ψ e)=0) (hy : ∑ e,Real.sin (ψ e)=2*q*Real.sin θ) : False := by
  have hqr := (DiskCovering.N30.Lower.B15.Endpoint.endpoint_radius_bounds D hB).2.1
  have hlarge : 2<q := by linarith only [hq,hqr]
  obtain ⟨z,hz,htop,hpay,hproj⟩ :=
    common_end_from_rods hm hlarge hθ₀ hθ₁ hu hv ha ha' hb hb' haRod hbRod w hw hα ψ hwin hx hy
  apply DiskCovering.N30.Lower.B15.Endpoint.common_end_exit D hB l i j s hs hcount hshort path z hz
  · simpa only [← hθ] using htop
  · simpa only [←hθ,←hq] using hpay
  · rw [←hθ,←hq,hsize]
    push_cast
    linarith only [hproj]

end
end DiskCovering.N30.Lower.B15.PositiveCells
