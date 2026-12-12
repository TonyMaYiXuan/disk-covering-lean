module

public import DiskCovering.N30.Lower.B15.PositiveCells.HalfPlanes

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include H in
theorem turn_of_isolated_ends (i : Fin (original M).val.B) (t : ℕ) (ht : t≤(original M).val.B)
    (two : 2≤(original M).val.B)
    (uq : ∀ x,(scaled M).q x=(scaled M).q i → x=i)
    (vr : ∀ x,(scaled M).q x=(scaled M).q (afterPin M i t) → x=afterPin M i t)
    (short : sweep M i t<Real.pi/2)
    (i_load : 0<radialWeight (scaled M) w i)
    (j_load : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    let s:=scaled M
    let j:=afterPin M i t
    let p:=s.q i
    let q:=s.q j
    0≤cross (vsub q (s.c (site (.inr (j,false))))) (vsub (s.c (site (.inr (i,true)))) p) := by
  let s:=scaled M
  let θ:=sweep M i t
  let j:=afterPin M i t
  let p:=s.q i
  let q:=s.q j
  let a:=s.c (site (.inr (i,true)))
  let b:=s.c (site (.inr (j,false)))
  let U:=vsub a p
  let V:=vsub q b
  let F:=endFrame s.Q 1 p
  let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
  have qpos : 0<s.Q := zero_lt_one.trans (admissible M).1
  have punit : sqNorm p=s.Q^2 := (admissible M).2.1 _
  have cosθ := sweep_frame_any M i t
  have hθ : 0≤θ := Finset.sum_nonneg (fun k _ => ((assigned_budget M).2 _).1)
  have hθ' : θ<Real.pi/2 := short
  have fp : F p=(s.Q,0) := by
    apply Prod.ext
    · change dot p p/s.Q=s.Q
      apply (div_eq_iff qpos.ne').mpr
      simpa [sqNorm,dot,pow_two] using punit
    · simp [F,endFrame,cross]; left; ring
  have mid (x : Point) : dot n x=Real.cos θ*dot p x+Real.sin θ*cross p x := by dsimp [n,dot,cross]; ring
  have np : dot n p = s.Q^2*Real.cos θ := by
    rw [mid,show dot p p=s.Q^2 by simpa [sqNorm,dot,pow_two] using punit]
    simp [cross]; ring
  have nq : dot n q = s.Q^2*Real.cos θ := by
    have h : dot n q=s.Q^2*Real.cos (2*θ-θ) := by rw [mid,cosθ.1,cosθ.2,Real.cos_sub]; ring
    simpa only [show 2*θ-θ=θ by ring] using h
  obtain ⟨_,u,_,_,hu,hu',_,eu,_,_⟩:=end_angles_of_unique M H i i_load two uq
  obtain ⟨v,_,hv,hv',_,_,ev,_,_,_⟩:=end_angles_of_unique M H j j_load two vr
  have hU : F U=(-Real.cos u,Real.sin u) := by
    change endFrame _ _ _ (vsub a p)=_
    rw [frame_sub,eu,show endFrame s.Q 1 p p=(s.Q,0) from fp]
    apply Prod.ext <;> dsimp [vsub] <;> ring
  have hV : F V=(Real.cos (2*θ+v),Real.sin (2*θ+v)) := second_axis qpos
    ((admissible M).2.1 j) cosθ.1 cosθ.2 ev
  have hpinA:=(end_sides_of_unique M H i i_load two uq).2.2.2.2.2
  have hpinB:=(end_sides_of_unique M H j j_load two vr).2.2.2.2.1
  have hsA : dot n a≤s.Q^2*Real.cos θ := (chord_support_any M H i t ht empty _ hpinA).2
  have hsB : dot n b≤s.Q^2*Real.cos θ := (chord_support_any M H i t ht empty _ hpinB).2
  have hproj (x : Point) : dot n x=s.Q*(Real.cos θ*(F x).1+Real.sin θ*(F x).2) := by
    rw [mid]
    dsimp [F,endFrame]
    field_simp [qpos.ne']
  have lin (x y : Point) : dot n (vsub x y)=dot n x-dot n y := by dsimp [dot,vsub]; ring
  have aU : dot n U= -s.Q*Real.cos (θ+u) := by rw [hproj,hU,Real.cos_add]; dsimp; ring
  have aV : dot n V= s.Q*Real.cos (θ+v) := by
    rw [hproj,hV,show θ+v=(2*θ+v)-θ by ring,Real.cos_sub]
    dsimp; ring
  have su : 0≤Real.cos (θ+u) := by
    have hh : dot n U≤0 := by change dot n (vsub a p)≤0; rw [lin,np]; linarith only [hsA]
    rw [aU] at hh
    by_contra! hn
    nlinarith only [hh,mul_neg_of_pos_of_neg qpos hn]
  have sv : 0≤Real.cos (θ+v) := by
    have hh : 0≤dot n V := by change 0≤dot n (vsub q b); rw [lin,nq]; linarith only [hsB]
    rw [aV] at hh
    by_contra! hn
    nlinarith only [hh,mul_neg_of_pos_of_neg qpos hn]
  have small (a : ℝ) (ha : a<Real.pi/2) (h : 0≤Real.cos (θ+a)) : θ+a≤Real.pi/2 := by
    by_contra! big
    exact (not_lt_of_ge h) (Real.cos_neg_of_pi_div_two_lt_of_lt big (by linarith [Real.pi_pos]))
  have hsum : 0≤Real.sin ((2*θ+v)+u) := Real.sin_nonneg_of_mem_Icc
    ⟨by linarith,by linarith only [small _ hu' su,small _ hv' sv]⟩
  change 0≤cross V U
  dsimp only [F] at hU hV
  rw [←frame_turn qpos punit,hV,hU]
  rw [Real.sin_add] at hsum
  dsimp [cross]
  linarith only [hsum]

include hB H in
private theorem turn_of_positive_ends (i : Fin (original M).val.B) (t : ℕ) (ht : t≤15)
    (i_load : 0<radialWeight (scaled M) w i)
    (j_load : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    let s:=scaled M
    let j:=afterPin M i t
    let p:=s.q i
    let q:=s.q j
    0≤cross (vsub q (s.c (site (.inr (j,false))))) (vsub (s.c (site (.inr (i,true)))) p) := by
  have count : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact turn_of_isolated_ends M H i t (by omega) (by omega)
    (fun _ eq=>positive_switch_injective M hB eq) (fun _ eq=>positive_switch_injective M hB eq)
    (short_positive_gap M hB H i t ht empty) i_load j_load empty

include hB H in
/-- For consecutive positive switches, empty gap and shortness are related
by the original stress. Its supporting chord gives the determinant sign of
the two outwardmost facing rods. A proposed outer path hence needs only
the concrete nonnegative-cone incidence test on its own real rods. -/
theorem no_consecutive_gap_path (i : Fin (original M).val.B) (k m : ℕ) (hk : k+2≤15) (hm : 2≤m)
    (hi : 0<radialWeight (scaled M) w i) (hj : 0<radialWeight (scaled M) w (afterPin M i (k+2)))
    (empty : ∀ t : ℕ,0<t → t<k+2 → radialWeight (scaled M) w (afterPin M i t)≤0)
    (z : Fin (2*m+1) → Point)
    (ends : z 0=(scaled M).q i ∧ z (Fin.last (2*m))=(scaled M).q (afterPin M i (k+2)))
    (legs : ∀ e : Fin (2*m),LoadedStep (scaled M) w (z e.castSucc) (z e.succ))
    (rays : let s:=scaled M
      let j:=afterPin M i (k+2)
      ∀ e : Fin (2*m),InRodCone (vsub (s.c (site (.inr (i,true)))) (s.q i))
        (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (z e.succ) (z e.castSucc))) : False :=
  actual_window_absurd M hB H i k m hk hm hi hj (short_positive_gap M hB H i (k+2) hk empty).le
    z ends legs ⟨turn_of_positive_ends M hB H i _ hk hi hj empty,rays⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells
