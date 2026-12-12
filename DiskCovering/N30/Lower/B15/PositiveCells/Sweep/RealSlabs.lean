module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Frame

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot sqNorm sqNorm_nonneg)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

def edgeOf (l : Leg (original M).val) (hl : 0<w l) : realEdges (scaled M) w :=
  ⟨source (scaled M) l,(actual_edge _ _ _).mpr ⟨l,hl,rfl⟩⟩

include H in
theorem pin_mem (i : Fin (original M).val.B) (h : 0<radialWeight (scaled M) w i) :
    (scaled M).q i∈vertices (realEdges (scaled M) w) := by
  rcases (radial_mass M H i).2.mp h with a|b
  · exact second_mem _ (edgeOf M (.inr (i,false)) a)
  · exact second_mem _ (edgeOf M (.inr (i,true)) b)

include H in
theorem prepared_axis (n : Point)
    (sep : Set.InjOn (fun x=>(view n x).2) (vertices (realEdges (scaled M) w) : Set Point)) :
    GeneralAxis (realEdges (scaled M) w) n (sqNorm n*(scaled M).Q^2+1) := by
  refine ⟨?_,sep,?_⟩
  · intro p hp
    have h:=mul_le_mul_of_nonneg_left (all_in_disk M p hp) (sqNorm_nonneg n)
    rw [←view_norm] at h
    dsimp only [sqNorm] at h ⊢
    nlinarith only [h,sq_nonneg (view n p).1,sq_nonneg ((view n p).2-1/2)]
  · intro e he
    obtain ⟨l,hl,eqn⟩:=(actual_edge _ _ _).mp e.property
    rw [←eqn] at he
    exact loaded_tip_not_site M H l hl (site l) he.symm

theorem chart_bounds {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (e : realEdges (scaled M) w) :
    let D:=ranked h
    sqNorm (D.point (D.lo e))≤sqNorm n*(scaled M).Q^2 ∧
      sqNorm (D.point (D.hi e))≤sqNorm n*(scaled M).Q^2 := by
  dsimp only
  rw [ranked_lo h,ranked_hi h,view_norm,view_norm]
  exact ⟨mul_le_mul_of_nonneg_left (all_in_disk M _ (down_mem _ n e)) (sqNorm_nonneg n),
    mul_le_mul_of_nonneg_left (all_in_disk M _ (up_mem _ n e)) (sqNorm_nonneg n)⟩

theorem rightmost_at_pin {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (j : Fin (original M).val.B) (mem : (scaled M).q j∈vertices (realEdges (scaled M) w))
    (side : 0<(view n ((scaled M).q j)).1)
    (e : realEdges (scaled M) w) :
    let D:=ranked h
    let r:=rank (realEdges (scaled M) w) n ((scaled M).q j)
    D.lo e≤r → r≤D.hi e → D.atHeight e (D.y r)≤D.x r := by
  dsimp only
  let D:=ranked h
  let r:=rank (realEdges (scaled M) w) n ((scaled M).q j)
  intro a b
  have bounded:=slice_disk D e r a b _ (chart_bounds M h)
  have pnorm:=view_norm n ((scaled M).q j)
  rw [(admissible M).2.1 j] at pnorm
  have pp : D.point r=view n ((scaled M).q j) := ranked_at h mem
  have hx : 0<D.x r := by change 0<(D.point r).1;rw [pp];exact side
  rw [←pp] at pnorm
  dsimp only [sqNorm] at bounded pnorm
  by_contra! bad
  nlinarith only [bounded,pnorm,mul_pos (sub_pos.mpr bad) (by linarith : 0<D.atHeight e (D.y r)+D.x r)]

private theorem y_normal (n x : Point) : dot (-n.2,n.1) x=(view n x).2 := by dsimp [dot,view,cross];ring

include H in
theorem physical_slabs {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (i j : Fin (original M).val.B) (hi : 0<radialWeight (scaled M) w i) (hj : 0<radialWeight (scaled M) w j)
    (k : ℕ) (lb : rank (realEdges (scaled M) w) n ((scaled M).q i)≤k) (ub : k<rank (realEdges (scaled M) w) n ((scaled M).q j)) :
    ∃ e,(ranked h).spans k e := by
  let E:=realEdges (scaled M) w
  let D:=ranked h
  let mid:=(D.y k+D.y (k+1))/2
  have step:=D.heights (Nat.lt_succ_self k)
  have midrange : D.y k<mid ∧ mid<D.y (k+1) := by dsimp [mid];constructor <;> linarith
  have a:= D.heights.monotone lb
  have b:= D.heights.monotone ub
  have left : (view n ((scaled M).q i)).2<mid := by
    have hp:=congrArg Prod.snd (ranked_at h (pin_mem M H i hi))
    exact hp.symm.trans_lt (a.trans_lt midrange.1)
  have right : mid<(view n ((scaled M).q j)).2 := by
    have hp:=congrArg Prod.snd (ranked_at h (pin_mem M H j hj))
    exact (midrange.2.trans_le b).trans_eq hp
  obtain ⟨l,hl,sides⟩:=crossing_between M H (-n.2,n.1) mid i j hi hj
    (by rwa [y_normal]) (by rwa [y_normal])
  simp only [y_normal] at sides
  let e:E:=edgeOf M l hl
  have nd:=down_lt E n e (h.nonloop e) h.separate
  have hxy : (view n (down E n e)).2≤mid ∧ mid≤(view n (up E n e)).2 := by
    have he1 : (e.val).1=(scaled M).c (site l):=rfl
    have he2 : (e.val).2=tip (scaled M) l:=rfl
    rcases physical_order E n e with eqn|eqn <;> rw [eqn.1,eqn.2,he1,he2] at nd ⊢
    all_goals
      change (view n ((scaled M).c (site l))).2≤mid ∧ mid≤(view n (tip (scaled M) l)).2 ∨
        (view n (tip (scaled M) l)).2≤mid ∧ mid≤(view n ((scaled M).c (site l))).2 at sides
      rcases sides with u|u <;> have u1:=u.1 <;> have u2:=u.2 <;> constructor <;> linarith
  have loY : D.y (D.lo e)≤mid := by change (D.point (D.lo e)).2≤_;rw [ranked_lo h];exact hxy.1
  have hiY : mid≤D.y (D.hi e) := by change _≤(D.point (D.hi e)).2;rw [ranked_hi h];exact hxy.2
  refine ⟨e,?_,?_⟩
  · by_contra! gt
    exact (not_lt_of_ge (D.heights.monotone gt)) (loY.trans_lt midrange.2)
  · by_contra! le
    exact (not_lt_of_ge (D.heights.monotone le)) (midrange.1.trans_le hiY)

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
