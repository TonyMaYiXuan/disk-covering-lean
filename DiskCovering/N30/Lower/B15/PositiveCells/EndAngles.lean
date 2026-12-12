module

public import DiskCovering.N30.Lower.B15.PositiveCells.LimitArcs

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot dot_comm sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.N30.Lower.B15.Endpoint
open scoped Classical
noncomputable section

def endFrame (Q ε : ℝ) (p x : Point) : Point := (dot p x/Q, ε*cross p x/Q)

theorem frame_distance {Q ε : ℝ} {p : Point} (hQ : 0<Q) (he : ε^2=1) (hp : sqNorm p=Q^2)
    (x y : Point) : sqDist (endFrame Q ε p x) (endFrame Q ε p y)=sqDist x y := by
  have hden : Q≠0:=hQ.ne'
  have hgram : (dot p x-dot p y)^2+(cross p x-cross p y)^2 = sqNorm p*sqDist x y := by
    dsimp [dot,cross,sqNorm,sqDist]; ring
  calc
    _ = ((dot p x-dot p y)^2+ε^2*(cross p x-cross p y)^2)/Q^2 := by
      dsimp [sqDist,endFrame]; field_simp [hden]
    _ = _ := by rw [he,one_mul,hgram,hp]; field_simp [hden]

/-- A loaded original end rod determines a direction in the inward radial
frame. Its actual assigned half-arc is paid by the same rod's angle. -/
theorem end_footprint {Q ε a : ℝ} {p z c : Point} (hQ : 1<Q) (he : ε^2=1)
    (hp : sqNorm p=Q^2) (hz : sqNorm z=Q^2) (hunit : sqDist p c=1)
    (hcover : sqDist z c≤1) (hin : 0<dot p (vsub p c))
    (hc : 0<ε*cross p c) (hside : 0<ε*cross p z)
    (ha : 0≤a) (hA : a<Real.pi/2) (harc : dot p z=Q^2*Real.cos (2*a)) :
    ∃ y, 0<y ∧ y<Real.pi/2 ∧
      endFrame Q ε p c=(Q-Real.cos y,Real.sin y) ∧ a≤beta Q y := by
  let F:=endFrame Q ε p
  have hq : 0<Q:=by linarith
  have hF (x y : Point) : sqDist (F x) (F y)=sqDist x y := frame_distance hq he hp x y
  have fp : F p=(Q,0) := by
    apply Prod.ext
    · change dot p p/Q=Q
      apply (div_eq_iff hq.ne').mpr
      simpa [sqNorm,dot,pow_two] using hp
    · simp [F,endFrame,cross]
      left; right; ring
  have fz : F (0,0)=(0,0) := by simp [F,endFrame,dot,cross]
  have zv : (F z).1=Q*Real.cos (2*a) := by
    change dot p z/Q=_
    rw [harc]
    field_simp [hq.ne']
  have zpos : 0<(F z).2 := div_pos hside hq
  have zcircle : sqNorm (F z)=Q^2 := by
    have h:=hF z (0,0)
    rw [fz] at h
    simpa [sqDist,sqNorm] using h.trans (show sqDist z (0,0)=Q^2 by simpa [sqNorm,sqDist] using hz)
  have zs : 0≤Q*Real.sin (2*a) := mul_nonneg hq.le
    (Real.sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
  have zother : (F z).2=Q*Real.sin (2*a) := by
    have zz : (F z).2^2=(Q*Real.sin (2*a))^2 := by
      dsimp [sqNorm] at zcircle
      rw [zv] at zcircle
      linear_combination zcircle - Q^2*(Real.sin_sq_add_cos_sq (2*a))
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp zz).resolve_right (by linarith)
  have zframe : F z =(Q*Real.cos (2*a),Q*Real.sin (2*a)) := Prod.ext zv zother
  let X:=Q-(F c).1
  let Y:=(F c).2
  have ypositive : 0<Y := div_pos hc hq
  have xpositive : 0<X := by
    have hd : dot p (vsub p c)=sqNorm p-dot p c := by dsimp [dot,vsub,sqNorm]; ring
    rw [hd,hp] at hin
    change 0<Q-dot p c/Q
    apply sub_pos.mpr
    apply (div_lt_iff₀ hq).mpr
    nlinarith only [hin]
  have unit : X^2+Y^2=1 := by
    have h:= (hF p c).trans hunit
    rw [fp] at h
    dsimp [sqDist] at h
    dsimp [X,Y]; linarith only [h]
  have xx : X<1 := by nlinarith only [unit,sq_pos_of_pos ypositive,xpositive]
  let y:=Real.arccos X
  have yc : Real.cos y=X := Real.cos_arccos (by linarith) xx.le
  have y0 : 0<y := Real.arccos_pos.mpr xx
  have y1 : y<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr xpositive
  have ys : Real.sin y=Y := by
    have h:=Real.sin_sq_add_cos_sq y
    rw [yc] at h
    have hh : Real.sin y^2=Y^2:=by linarith
    have hn:=Real.sin_pos_of_pos_of_lt_pi y0 (by linarith [Real.pi_pos])
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right (by linarith)
  have cframe : F c=(Q-Real.cos y,Real.sin y) := by
    apply Prod.ext
    · rw [yc]; dsimp [X]; ring
    · exact ys.symm
  refine ⟨y,y0,y1,cframe,owner_half_arc hQ y0.le (by linarith [Real.pi_pos]) ha hA ?_⟩
  rw [←cframe,←zframe,hF]
  exact hcover

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)

def previous (i : Fin (original M).val.B) : Fin (original M).val.B :=
  (finRotate (original M).val.B).symm i

theorem end_angles_of_unique {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (hw : 0<radialWeight (scaled M) w i)
    (two : 2≤(original M).val.B) (unique : ∀ j,(scaled M).q j=(scaled M).q i → j=i) :
    let s:=scaled M
    let p:=s.q i
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q (-1) p (s.c (site (.inr (i,false))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q 1 p (s.c (site (.inr (i,true))))=(s.Q-Real.cos v,Real.sin v) ∧
      assignedArc M (previous M i)≤beta s.Q u ∧ assignedArc M i≤beta s.Q v := by
  let D:=(original M).val
  let s:=scaled M
  let j:=previous M i
  let k:=D.boundary.next i
  have jnext : D.boundary.next j=i := by rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]; exact Equiv.apply_symm_apply _ _
  have hangle (t : Fin D.B) : assignedArc M t<Real.pi/2 := by
    have hR : optimalRadius M.count < 1 := by
      have hMin : optimalRadius M.count≤(original M).val.rho :=
        csInf_le (feasible_bddBelow _) ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
      linarith [(original M).val.rho_half]
    exact ((assigned_budget M).2 t).2.trans_lt (Real.arcsin_lt_pi_div_two.mpr hR)
  have prev_ne : s.q j≠s.q i:=by
    intro eq
    exact (D.boundary.next_ne_self two j) (jnext.trans (unique j eq).symm)
  have next_ne : s.q i≠s.q k:=fun eq=>(D.boundary.next_ne_self two i) (unique k eq.symm)
  have left : cross (s.q i) (s.q j)<0 := by
    have h:=positive_turn_of_ne M j (by simpa only [s, D, jnext] using prev_ne)
    rw [jnext] at h
    dsimp only [cross,s] at h ⊢
    linarith
  obtain ⟨ha,hb,hal,hbr,_,_⟩:=end_sides_of_unique M H i hw two unique
  have pa : sqDist (s.q j) (s.c (site (.inr (i,false))))≤1 := by
    have h : sqDist (s.q j) (s.c (D.boundary.owner (D.boundary.next j)))≤1 :=
      sub_nonpos.mp (rods M (.inr (j,true)))
    rwa [jnext] at h
  have pb : sqDist (s.q k) (s.c (site (.inr (i,true))))≤1 := sub_nonpos.mp (rods M (.inr (k,false)))
  have cosj : dot (s.q i) (s.q j)=s.Q^2*Real.cos (2*assignedArc M j) := by
    have h:=assigned_cosine M j
    rw [jnext] at h
    rw [dot_comm]
    exact h
  obtain ⟨u,hu,hu',eu,pu⟩:=end_footprint (admissible M).1 (by norm_num : (-1:ℝ)^2=1)
    ((admissible M).2.1 i) ((admissible M).2.1 j) ha pa (pin_inward M i false)
    (by simpa using hal) (by simpa using left) ((assigned_budget M).2 j).1 (hangle j) cosj
  obtain ⟨v,hv,hv',ev,pv⟩:=end_footprint (admissible M).1 (by norm_num : (1:ℝ)^2=1)
    ((admissible M).2.1 i) ((admissible M).2.1 k) hb pb (pin_inward M i true)
    (by simpa using hbr) (by simpa using positive_turn_of_ne M i next_ne)
    ((assigned_budget M).2 i).1 (hangle i) (assigned_cosine M i)
  exact ⟨u,v,hu,hu',hv,hv',eu,ev,pu,pv⟩

include hB in
theorem actual_end_angles {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (hw : 0<radialWeight (scaled M) w i) :
    let s:=scaled M
    let p:=s.q i
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q (-1) p (s.c (site (.inr (i,false))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q 1 p (s.c (site (.inr (i,true))))=(s.Q-Real.cos v,Real.sin v) ∧
      assignedArc M (previous M i)≤beta s.Q u ∧ assignedArc M i≤beta s.Q v := by
  have two : 2≤(original M).val.B := by rw [show (original M).val=M.diagram from M.trace_initial,hB];decide
  exact end_angles_of_unique M H i hw two (fun _ eq=>positive_switch_injective M hB eq)

end
end DiskCovering.N30.Lower.B15.PositiveCells
