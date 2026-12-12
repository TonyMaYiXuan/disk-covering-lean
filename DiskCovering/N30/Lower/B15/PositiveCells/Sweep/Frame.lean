module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.PhysicalForces

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance Filter
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped BigOperators Classical Topology
noncomputable section

structure FrameData {d : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover d R}
    (s : State D) (w : Leg D → ℝ) (i j : Fin D.B) (n : Point) : Prop where
  first_side : 0<(view n (s.q i)).1
  last_side : 0<(view n (s.q j)).1
  height_order : (view n (s.q i)).2<(view n (s.q j)).2
  first_up : (view n (s.q i)).2<(view n (s.c (site (.inr (i,true))))).2
  last_up : (view n (s.c (site (.inr (j,false))))).2<(view n (s.q j)).2
  side : ∀ v : Fin D.B, 0<radialWeight s w v → v≠i → v≠j →
    (view n (s.q v)).1<0 ∨ (view n (s.q v)).2<(view n (s.q i)).2 ∨
      (view n (s.q j)).2<(view n (s.q v)).2

theorem view_norm (n x : Point) : sqNorm (view n x)=sqNorm n*sqNorm x := by
  dsimp [sqNorm,view,dot,cross]; ring

theorem view_sub (n x y : Point) : view n (vsub x y)=vsub (view n x) (view n y) := by
  apply Prod.ext <;> dsimp [view,vsub,dot,cross] <;> ring

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include hB in
theorem gap_pos (i : Fin (original M).val.B) (t : ℕ) (ht : 0<t) : 0<sweep M i t := by
  have hp (j : Fin (original M).val.B) : 0<assignedArc M j := by
    apply lt_of_le_of_ne ((assigned_budget M).2 j).1
    intro hz
    have h:=assigned_sine M hB j
    dsimp only at h
    rw [←hz,mul_zero,Real.sin_zero,mul_zero] at h
    exact (positive_turn M hB j).ne' h
  exact Finset.sum_pos' (fun k _ => (hp _).le) ⟨0,Finset.mem_range.mpr ht,hp _⟩

include H in
private theorem original_frame (i : Fin (original M).val.B) (t : ℕ) (room : t≤(original M).val.B)
    (two : 2≤(original M).val.B) (positive : 0<sweep M i t) (short : sweep M i t<Real.pi/2)
    (uq : ∀ k,(scaled M).q k=(scaled M).q i → k=i)
    (vr : ∀ k,(scaled M).q k=(scaled M).q (afterPin M i t) → k=afterPin M i t)
    (hi : 0<radialWeight (scaled M) w i) (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    ∃ n,n≠(0,0) ∧ FrameData (scaled M) w i (afterPin M i t) n := by
  let s:=scaled M
  let j:=afterPin M i t
  let θ:=sweep M i t
  let p:=s.q i
  let q:=s.q j
  let a:=s.c (site (.inr (i,true)))
  let b:=s.c (site (.inr (j,false)))
  let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
  let X:=s.Q^2*Real.cos θ
  let Y:=s.Q^2*Real.sin θ
  have ht0 : 0<θ:=positive
  have hθ : θ<Real.pi/2:=short
  have hQ : 0<s.Q:=zero_lt_one.trans (admissible M).1
  have hX : 0<X:=mul_pos (sq_pos_of_pos hQ) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ⟩)
  have hY : 0<Y:=mul_pos (sq_pos_of_pos hQ) (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos]))
  have pu : sqNorm p=s.Q^2 := (admissible M).2.1 i
  have proj (x : Point) : view n x=(Real.cos θ*dot p x+Real.sin θ*cross p x,
      -Real.sin θ*dot p x+Real.cos θ*cross p x) := by
    apply Prod.ext <;> dsimp [view,n,cross,dot] <;> ring
  have m:=sweep_frame_any M i t
  have fp : view n p=(X,-Y) := by
    rw [proj,show dot p p=s.Q^2 by simpa [dot,sqNorm,pow_two] using pu]
    apply Prod.ext <;> dsimp [cross,X,Y] <;> ring
  have fq : view n q=(X,Y) := by
    rw [proj,m.1,m.2]
    have hc:=Real.cos_sub (2*θ) θ
    have hs:=Real.sin_sub (2*θ) θ
    rw [show 2*θ-θ=θ by ring] at hs hc
    apply Prod.ext
    · dsimp [X];linear_combination -s.Q^2*hc
    · dsimp [Y];linear_combination -s.Q^2*hs
  have ne : n≠(0,0) := by
    intro hz
    have ex:=congrArg Prod.fst fp
    simp [hz,view,dot] at ex
    linarith
  obtain ⟨_,u,_,_,hu,hu',_,eu,_,_⟩:=end_angles_of_unique M H i hi two uq
  obtain ⟨v,_,hv,hv',_,_,ev,_,_,_⟩:=end_angles_of_unique M H j hj two vr
  have radial : endFrame s.Q 1 p p=(s.Q,0) := by
    apply Prod.ext
    · change dot p p/s.Q=_
      apply (div_eq_iff hQ.ne').mpr
      simpa [dot,sqNorm,pow_two] using pu
    · dsimp [endFrame,cross]; rw [mul_comm p.2 p.1,sub_self,mul_zero,zero_div]
  have uv : endFrame s.Q 1 p (vsub a p)=(-Real.cos u,Real.sin u) := by
    rw [frame_sub,eu,radial]
    apply Prod.ext <;> dsimp [vsub] <;> ring
  have vv:=second_axis hQ ((admissible M).2.1 j) m.1 m.2 ev
  have ray (x : Point) (A B : ℝ) (e : endFrame s.Q 1 p x=(A,B)) :
      (view n x).2=s.Q*(-Real.sin θ*A+Real.cos θ*B) := by
    have ex : dot p x/s.Q=A := congrArg Prod.fst e
    have ey : 1*cross p x/s.Q=B := congrArg Prod.snd e
    have dx:=(div_eq_iff hQ.ne').mp ex
    have cy:=(div_eq_iff hQ.ne').mp ey
    rw [one_mul] at cy
    rw [proj,dx,cy]; ring
  have upA : (view n p).2<(view n a).2 := by
    have h:=ray _ _ _ uv
    rw [view_sub] at h
    change (view n a).2-(view n p).2=_ at h
    have hsin:=Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<θ+u) (by linarith)
    rw [Real.sin_add] at hsin
    nlinarith only [h,mul_pos hQ hsin]
  have upB : (view n b).2<(view n q).2 := by
    have h:=ray _ _ _ vv
    rw [view_sub] at h
    change (view n q).2-(view n b).2=_ at h
    have hsin:=Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<θ+v) (by linarith)
    have id : -Real.sin θ*Real.cos (2*θ+v)+Real.cos θ*Real.sin (2*θ+v)=Real.sin (θ+v) := by
      rw [show θ+v=(2*θ+v)-θ by ring,Real.sin_sub]; ring
    rw [id] at h
    linarith only [h,mul_pos hQ hsin]
  refine ⟨n,ne,⟨by change 0<(view n p).1; rw [fp]; exact hX,
             by change 0<(view n q).1; rw [fq]; exact hX,
             by change (view n p).2<(view n q).2; rw [fp,fq]; dsimp; linarith,
             upA,upB,?_⟩⟩
  intro k positive ki kj
  have bound : (view n (s.q k)).1≤X := by
    rcases (radial_mass M H k).2.mp positive with hl|hl
    · exact (chord_support_any M H i t room empty (.inr (k,false)) hl).1
    · exact (chord_support_any M H i t room empty (.inr (k,true)) hl).1
  have rad (l : Fin (original M).val.B) : sqNorm (view n (s.q l))=sqNorm n*s.Q^2 := by rw [view_norm,(admissible M).2.1 l]
  let x:=view n (s.q k)
  have circle : x.1^2+x.2^2=X^2+Y^2 := by
    have hc:=(rad k).trans (rad i).symm
    change sqNorm x=sqNorm (view n p) at hc
    simpa [fp,sqNorm] using hc
  change x.1<0 ∨ x.2<(view n p).2 ∨ (view n q).2<x.2
  rw [fp,fq]
  by_contra! bad
  obtain ⟨non,low,high⟩:=bad
  have ybound := mul_nonneg (sub_nonneg.mpr high) (by linarith : 0≤Y+x.2)
  have same : x.1=X := by
    apply le_antisymm bound
    by_contra! sm
    nlinarith only [circle,ybound,mul_pos (sub_pos.mpr sm) (by linarith : 0<X+x.1)]
  rw [same] at circle
  have hh : x.2^2=Y^2:=by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with equ|equ
  · exact kj (vr k (view_injective ne ((Prod.ext same equ).trans fq.symm)))
  · exact ki (uq k (view_injective ne ((Prod.ext same equ).trans fp.symm)))

include H in
theorem generic_frame (i : Fin (original M).val.B) (t : ℕ) (room : t≤(original M).val.B)
    (two : 2≤(original M).val.B) (positive : 0<sweep M i t) (short : sweep M i t<Real.pi/2)
    (uq : ∀ k,(scaled M).q k=(scaled M).q i → k=i)
    (vr : ∀ k,(scaled M).q k=(scaled M).q (afterPin M i t) → k=afterPin M i t)
    (hi : 0<radialWeight (scaled M) w i) (hj : 0<radialWeight (scaled M) w (afterPin M i t))
    (empty : ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) :
    ∃ n,FrameData (scaled M) w i (afterPin M i t) n ∧
      Set.InjOn (fun x => (view n x).2) (vertices (realEdges (scaled M) w) : Set Point) := by
  let s:=scaled M
  let j:=afterPin M i t
  obtain ⟨base,hbase,B⟩:=original_frame M H i t room two positive short uq vr hi hj empty
  apply pick_direction _ base hbase (fun n => FrameData s w i j n)
  have move (f g : Point → ℝ) (cf : Continuous f) (cg : Continuous g) (lt : f base<g base) :
      ∀ᶠ t in 𝓝[>] (0:ℝ),f (tilt base t)<g (tilt base t) := by
    have c : ContinuousAt (tilt base) 0 := by fun_prop [tilt]
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply (cf.continuousAt.comp c).eventually_lt (cg.continuousAt.comp c)
    simpa [tilt] using lt
  let X (p : Point) (n : Point):=(view n p).1
  let Y (p : Point) (n : Point):=(view n p).2
  have cx (p : Point) : Continuous (X p) := by dsimp [X,view,dot]; fun_prop
  have cy (p : Point) : Continuous (Y p) := by dsimp [Y,view,cross]; fun_prop
  have right (v : Fin (original M).val.B) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0<radialWeight s w v → v≠i → v≠j →
      X (s.q v) (tilt base t)<0 ∨ Y (s.q v) (tilt base t)<Y (s.q i) (tilt base t) ∨
        Y (s.q j) (tilt base t)<Y (s.q v) (tilt base t) := by
    by_cases valid : 0<radialWeight s w v ∧ v≠i ∧ v≠j
    · rcases B.side v valid.1 valid.2.1 valid.2.2 with a|a|a
      · exact (move _ (fun _ => 0) (cx _) continuous_const a).mono (fun _ h _ _ _ => Or.inl h)
      · exact (move _ _ (cy _) (cy _) a).mono (fun _ h _ _ _ => Or.inr (Or.inl h))
      · exact (move _ _ (cy _) (cy _) a).mono (fun _ h _ _ _ => Or.inr (Or.inr h))
    · exact Filter.Eventually.of_forall (fun _ a b c => (valid ⟨a,b,c⟩).elim)
  filter_upwards [move (fun _=>0) _ continuous_const (cx _) B.first_side,
    move (fun _=>0) _ continuous_const (cx _) B.last_side,
    move _ _ (cy _) (cy _) B.height_order,move _ _ (cy _) (cy _) B.first_up,
    move _ _ (cy _) (cy _) B.last_up,eventually_all.mpr right] with v h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,h3,h4,h5,h6⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
