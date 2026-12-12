module

public import DiskCovering.N30.Lower.B15.PositiveCells.FaceSubdivision

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

private theorem projected_work {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (s : State D) {w : Leg D → ℝ} (H : Balanced s w) (nrm : Point) (f : Point → ℝ) :
    ∑ l,w l*((f (tip s l)-f (s.c (site l)))*(dot nrm (tip s l)-dot nrm (s.c (site l)))) =
      ∑ i,f (s.q i)*dot nrm (reaction s w i) := by
  let V (x : Point):=vsmul (f x) nrm
  have eqn (x y : Point) : dot (vsub (V x) (V y)) (vsub x y) =
      (f x-f y)*(dot nrm x-dot nrm y) := by dsimp [V,dot,vsmul,vsub]; ring
  have rhs (x y : Point) : dot (V x) y=f x*dot nrm y := by dsimp [V,dot,vsmul]; ring
  simpa only [eqn,rhs] using work_formula s H V

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include H in
/-- Every supporting half-plane of the actual positive boundary pins
contains both physical ends of every positive original rod. The clipped
linear test field also covers collinear subcomponents. -/
theorem support_halfplane_any (n : Point) (c : ℝ)
    (pins : ∀ i,0<radialWeight (scaled M) w i → dot n ((scaled M).q i)≤c)
    (l : Leg (original M).val) (hl : 0<w l) :
    dot n (tip (scaled M) l)≤c ∧ dot n ((scaled M).c (site l))≤c := by
  let s:=scaled M
  let P (x : Point):=dot n x
  let f (x : Point):=max (P x-c) 0
  let E (e : Leg (original M).val) := w e*((f (tip s e)-f (s.c (site e)))*(P (tip s e)-P (s.c (site e))))
  have inc {x y : Point} (h : P x≤P y) : f x≤f y := max_le_max (by linarith only [h]) le_rfl
  have non (e : Leg (original M).val) : 0≤E e := by
    apply mul_nonneg (H.nonnegative e)
    rcases le_total (P (tip s e)) (P (s.c (site e))) with hh|hh
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (inc hh)) (sub_nonpos.mpr hh)
    · exact mul_nonneg (sub_nonneg.mpr (inc hh)) (sub_nonneg.mpr hh)
  have pin_zero (i : Fin (original M).val.B) : f (s.q i)*dot n (reaction s w i)=0 := by
    rcases (radial_mass M H i).1.eq_or_lt with hz|hp
    · rw [zero_reaction_of_unloaded M H i hz.ge]
      simp [dot]
    · have hb:=sub_nonpos.mpr (pins i hp)
      change max (dot n (s.q i)-c) 0*_ = 0
      rw [max_eq_right hb,zero_mul]
  have total : ∑ e,E e=0 := by
    change ∑ e,w e*((f (tip s e)-f (s.c (site e)))*(dot n (tip s e)-dot n (s.c (site e))))=0
    rw [projected_work s H n f]
    exact Finset.sum_eq_zero (fun i _ => pin_zero i)
  have every (e : Leg (original M).val) : E e=0 := by
    have hh:=Finset.single_le_sum (s:=Finset.univ) (f:=E) (fun j _ => non j) (Finset.mem_univ e)
    rw [total] at hh
    exact le_antisymm hh (non e)
  let A:Set Point:={x | c<P x}
  have crossing {x y : Point} (hx : x∈A) (hy : y∉A) : 0<(f x-f y)*(P x-P y) := by
    change c<P x at hx
    change ¬c<P y at hy
    have fy : f y=0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
    have fx : f x=P x-c := max_eq_left (sub_nonneg.mpr hx.le)
    rw [fx,fy,sub_zero]
    exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr ((le_of_not_gt hy).trans_lt hx))
  have cut (e : Leg (original M).val) (he : 0<w e) :
      (tip s e∈A → s.c (site e)∈A ∨ s.c (site e)=(0,0)) ∧
      (s.c (site e)∈A → tip s e∈A ∨ tip s e=(0,0)) := by
    have hzero := (mul_eq_zero.mp (every e)).resolve_left he.ne'
    constructor
    · intro ht
      left; by_contra hc
      exact (crossing ht hc).ne' hzero
    · intro hc
      left; by_contra ht
      have bad := crossing hc ht
      nlinarith only [hzero,bad]
  by_contra! h
  have pos : ∃ e,0<w e ∧ (tip s e∈A ∨ s.c (site e)∈A) := by
    by_cases ht : dot n (tip s l)≤c
    · exact ⟨l,hl,Or.inr (h ht)⟩
    · exact ⟨l,hl,Or.inl (lt_of_not_ge ht)⟩
  obtain ⟨i,hi,_,hr⟩:=branch_has_pin M H A (0,0) cut pos
  exact (not_lt.mpr (pins i hr)) hi

include H in
theorem support_halfplane (n : Point) (c : ℝ)
    (pins : ∀ i,0<radialWeight (scaled M) w i → dot n ((scaled M).q i)≤c)
    (l : Leg (original M).val) (hl : 0<w l) :
    dot n (tip (scaled M) l)≤c ∧ dot n ((scaled M).c (site l))≤c :=
  support_halfplane_any M H n c pins l hl

include H in
/-- The chord of any empty open interval of positive pins supports the
entire loaded rod graph. Its normal is the physical arc midpoint direction;
all switch labels and all ray positions come from the same minimum. -/
theorem chord_support_any (i : Fin (original M).val.B) (k : ℕ) (_hk : k≤(original M).val.B)
    (empty : ∀ t : ℕ, 0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0)
    (l : Leg (original M).val) (hl : 0<w l) :
    let s:=scaled M
    let θ:=sweep M i k
    let p:=s.q i
    let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
    dot n (tip s l)≤s.Q^2*Real.cos θ ∧ dot n (s.c (site l))≤s.Q^2*Real.cos θ := by
  let s:=scaled M
  let p:=s.q i
  let θ:=sweep M i k
  let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
  apply support_halfplane_any M H n _ _ l hl
  intro j hload
  have hθ : 0≤θ := Finset.sum_nonneg (fun t _ => ((assigned_budget M).2 _).1)
  obtain ⟨t,ht⟩:=(rotateAt_bijective i).2 j
  change afterPin M i t.val=j at ht
  let a:=sweep M i t.val
  have top : a≤Real.pi := (sweep_mono M i t.isLt.le).trans_eq (sweep_period M i)
  have co : Real.cos (2*a-θ)≤Real.cos θ := by
    by_cases hz : t.val=0
    · have z : a=0 := by simp [a,hz,sweep]
      rw [z,mul_zero,zero_sub,Real.cos_neg]
    · have late : k≤t.val := by
        by_contra! early
        have hbad:=empty t.val (by omega) early
        rw [ht] at hbad
        exact (not_lt_of_ge hbad) hload
      have lower : θ≤a:=sweep_mono M i late
      by_cases mid : 2*a-θ≤Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ mid (by linarith)
      · rw [←Real.cos_two_pi_sub (2*a-θ)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith) (by linarith)
  have hf:=sweep_frame_any M i t.val
  rw [ht] at hf
  have eqn : dot n (s.q j)=s.Q^2*Real.cos (2*a-θ) := by
    have h : dot n (s.q j) = Real.cos θ*dot p (s.q j)+Real.sin θ*cross p (s.q j) := by
      dsimp [n,dot,cross]; ring
    rw [h,hf.1,hf.2,Real.cos_sub]
    ring
  rw [eqn]
  exact mul_le_mul_of_nonneg_left co (sq_nonneg _)

include hB H in
theorem chord_support (i : Fin (original M).val.B) (k : ℕ) (hk : k≤15)
    (empty : ∀ t : ℕ, 0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0)
    (l : Leg (original M).val) (hl : 0<w l) :
    let s:=scaled M
    let θ:=sweep M i k
    let p:=s.q i
    let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
    dot n (tip s l)≤s.Q^2*Real.cos θ ∧ dot n (s.c (site l))≤s.Q^2*Real.cos θ := by
  have card : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact chord_support_any M H i k (by omega) empty l hl

end
end DiskCovering.N30.Lower.B15.PositiveCells
