module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.RealVertices

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot vadd vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

private theorem cone_from_slopes {a b d : Point} (ha : 0<a.2) (hb : 0<b.2) (hd : 0<d.2)
    (lo : a.1/a.2≤d.1/d.2) (hi : d.1/d.2≤b.1/b.2) : InRodCone a b d := by
  let L:=a.1/a.2
  let H:=b.1/b.2
  let x:=d.1/d.2
  have yzero (p : Point) (h : 0<p.2) : (p.1/p.2)*p.2=p.1 := div_mul_cancel₀ _ h.ne'
  have hL : L*a.2=a.1 := yzero a ha
  have hH : H*b.2=b.1 := yzero b hb
  have hx : x*d.2=d.1 := yzero d hd
  by_cases eqn : L=H
  · have eqx : x=L:=le_antisymm (hi.trans_eq eqn.symm) lo
    refine ⟨d.2/a.2,0,div_nonneg hd.le ha.le,le_rfl,?_⟩
    apply Prod.ext
    · change d.1=(d.2/a.2)*a.1+0*b.1
      rw [←hL,←hx,eqx]
      field_simp [ha.ne']; ring
    · change d.2=(d.2/a.2)*a.2+0*b.2
      rw [div_mul_cancel₀ _ ha.ne'];ring
  · have hp : 0<H-L:=sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) eqn)
    let t:=(x-L)/(H-L)
    have ht : 0≤t:=div_nonneg (sub_nonneg.mpr lo) hp.le
    have ht' : t≤1:=(div_le_one hp).mpr (by dsimp only [x,H,L];linarith only [hi])
    have avg : (1-t)*L+t*H=x := by
      have hh : t*(H-L)=x-L:=div_mul_cancel₀ _ hp.ne'
      linarith only [hh]
    refine ⟨(1-t)*d.2/a.2,t*d.2/b.2,div_nonneg (mul_nonneg (sub_nonneg.mpr ht') hd.le) ha.le,
      div_nonneg (mul_nonneg ht hd.le) hb.le,?_⟩
    apply Prod.ext
    · change d.1=((1-t)*d.2/a.2)*a.1+(t*d.2/b.2)*b.1
      rw [←hL,←hH,←hx,←avg]
      field_simp [ha.ne',hb.ne']
    · change d.2=((1-t)*d.2/a.2)*a.2+(t*d.2/b.2)*b.2
      rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne'];ring

theorem world_cone {n U V W : Point} (hn : n≠(0,0))
    (hu : 0<(view n U).2) (hv : 0<(view n V).2) (hw : 0<(view n W).2)
    (lo : (view n U).1/(view n U).2≤(view n W).1/(view n W).2)
    (hi : (view n W).1/(view n W).2≤(view n V).1/(view n V).2) : InRodCone U V W := by
  obtain ⟨a,b,ha,hb,e⟩:=cone_from_slopes hu hv hw lo hi
  refine ⟨a,b,ha,hb,view_injective hn ?_⟩
  rw [e]
  apply Prod.ext <;> dsimp [view,vadd,vsmul,dot,cross] <;> ring

theorem graph_delta {E : Finset (Point×Point)} {n : Point} {cap : ℝ} (h : GeneralAxis E n cap) (e : E) :
    let D:=ranked h
    let d:=vsub (world E n (D.hi e)) (world E n (D.lo e))
    0<(view n d).2 ∧ D.slope e=(view n d).1/(view n d).2 := by
  let D:=ranked h
  have fy : world E n (D.hi e)=up E n e := world_rank E n (up_mem E n e) h.separate
  have ly : world E n (D.lo e)=down E n e := world_rank E n (down_mem E n e) h.separate
  change 0<(view n (vsub (world E n (D.hi e)) (world E n (D.lo e)))).2 ∧ D.slope e=_
  rw [fy,ly,view_sub]
  have d:=down_lt E n e (h.nonloop e) h.separate
  refine ⟨sub_pos.mpr d,?_⟩
  change ((D.point (D.hi e)).1-(D.point (D.lo e)).1)/((D.point (D.hi e)).2-(D.point (D.lo e)).2)=_
  rw [ranked_hi h,ranked_lo h]; rfl

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
