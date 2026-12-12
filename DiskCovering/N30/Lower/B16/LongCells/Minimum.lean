module

public import DiskCovering.N30.Lower.B16.LongCells.ReactionSum
public import DiskCovering.N30.Lower.B16.LongCells.Family

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (vsub)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- A positively stressed path in a gap between two isolated original switches
of the fixed-label minimum. All vectors and incidences are in its actual plane. -/
structure MinimumCell (w : Leg (original M).val→ℝ) where
  first : Fin (original M).val.B
  inside : ℕ
  pairs : ℕ
  band : LengthBand
  steps_eq : band.steps=2*pairs
  nonempty : 0< inside
  room : inside+2≤(original M).val.B
  isolatedL : first∈LimitPins.isolated M
  isolatedR : afterPin M first (inside+2)∈LimitPins.isolated M
  loadL : 0<radialWeight (scaled M) w first
  loadR : 0<radialWeight (scaled M) w (afterPin M first (inside+2))
  gap : ∀ t : ℕ,0<t → t< inside+2 → radialWeight (scaled M) w (afterPin M first t)≤0
  points : Fin (2*pairs+1)→Point
  ends : points 0=(scaled M).q first ∧ points (Fin.last (2*pairs))=(scaled M).q (afterPin M first (inside+2))
  legs : ∀ e : Fin (2*pairs),LoadedStep (scaled M) w (points e.castSucc) (points e.succ)
  cone : let s:=scaled M
    let j:=afterPin M first (inside+2)
    ∀ e : Fin (2*pairs),InRodCone (vsub (s.c (site (.inr (first,true)))) (s.q first))
      (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (points e.succ) (points e.castSucc))

  order : SweepOrder points

theorem minimum_price (hb : M.diagram.B=16) {w : Leg (original M).val→ℝ}
    (S : ReactionSum.Gaps M w) (C : MinimumCell M w) :
    Priced C.band C.inside (sweep M C.first (C.inside+2)) := by
  let r:=optimalRadius M.count
  let q:=(scaled M).Q
  let θ:=sweep M C.first (C.inside+2)
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have room:=C.room
  have two : 2≤(original M).val.B:=by omega
  have short:=(S.gap C.first _ room C.gap).1
  have lp:=(Finset.mem_filter.mp C.isolatedL).2
  have rp:=(Finset.mem_filter.mp C.isolatedR).2
  have sign:=turn_of_isolated_ends M S.pins.balanced C.first (C.inside+2) room two lp rp short C.loadL C.loadR C.gap
  have positive : 0<θ:=LimitPins.sweep_pos M C.first _ room (by omega)
  obtain ⟨v,v0,top,pay,chord,proj,total⟩:=window_projection M S.pins.balanced C.first C.inside C.pairs
    room two C.loadL C.loadR lp rp positive short.le C.points C.ends C.legs ⟨sign,C.cone⟩
  have pos : 0<r:=by dsimp [r];linarith only [M.above_fifth]
  have low : r≤(original M).val.rho:=csInf_le (feasible_bddBelow _)
    ⟨_,Classification.LimitDiagram.sites_cover (original M)⟩
  have hU:=low.trans_lt ((original M).val.rho_lt.trans radius_lt_upperRadius)
  have inv : q*r=1:=inv_mul_cancel₀ pos.ne'
  have q9 : 9/2≤q:=by
    change 9/2≤r⁻¹
    apply (le_inv_comm₀ (by norm_num) pos).mpr
    norm_num [upperRadius,upperRadiusQ] at hU ⊢
    linarith only [hU]
  have q5 : q≤5:=by
    apply le_of_lt
    change r⁻¹<5
    apply (inv_lt_comm₀ pos (by norm_num)).mpr
    simpa only [r,one_div] using M.above_fifth
  have half : (C.band.steps:ℝ)/2=C.pairs:=by rw [C.steps_eq];push_cast;ring
  have alpha:=B15.PositiveCells.alpha_bound pos hU
  change Real.pi≤θ+(((original M).val.B-(C.inside+2):ℕ):ℝ)*Real.arcsin r at total
  rw [count,show 16-(C.inside+2)=14-C.inside by omega,Nat.cast_sub (by omega : C.inside≤14)] at total
  have rem : 0≤(14:ℝ)-C.inside:=sub_nonneg.mpr (by exact_mod_cast (show C.inside≤14 by omega))
  have circle : Real.pi≤θ+(14-(C.inside:ℝ))*(11/50):=by
    norm_num only [Nat.cast_ofNat] at total
    linarith only [total,mul_le_mul_of_nonneg_left alpha rem]
  have positiveLength (l : LengthBand) : 0<(l.steps:ℝ):=by cases l <;> norm_num [Classification.OwnerWindows.LengthBand.steps]
  have hm:=positiveLength C.band
  change q*Real.sin θ≤C.pairs at chord
  have bound : 2*Real.sin θ≤C.band.steps*r:=by
    have t:=mul_le_mul_of_nonneg_right chord pos.le
    rw [mul_right_comm,inv,one_mul] at t
    nlinarith only [t,congrArg (fun x : ℝ=>x*r) half]
  have price:=(mul_lt_mul_of_pos_left hU hm).trans (margin C.band)
  have angle : θ<Real.pi*(C.band.cap:ℝ):=by
    by_contra! big
    have cpos : (0:ℝ)<C.band.cap:=by exact_mod_cast (Classification.PinRodWindow.short_gates C.band).1
    have hsin:=Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2)≤Real.pi*(C.band.cap:ℝ) from le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg Real.pi_pos.le cpos.le)) short.le big
    linarith only [bound,price,hsin]
  exact price_of_bounds C.band C.inside r q θ v C.nonempty pos inv hU q9 q5 positive v0 top pay
    (by rw [half];exact proj) circle angle

theorem minimum_windows (hb : M.diagram.B=16) : ∃ w,ReactionSum.Gaps M w ∧
    ∀ C : MinimumCell M w,Priced C.band C.inside (sweep M C.first (C.inside+2)) := by
  obtain ⟨w,S⟩:=ReactionSum.physical M hb
  exact ⟨w,S,minimum_price M hb S⟩

def charged {w : Leg (original M).val→ℝ} (C : MinimumCell M w) :
    Finset (Fin (original M).val.B) := sweptArcs M C.first (C.inside+2)

theorem minimum_packing (hb : M.diagram.B=16) {w : Leg (original M).val→ℝ} (S : ReactionSum.Gaps M w)
    {n : ℕ} (C : Fin n→MinimumCell M w)
    (apart : ∀ t u,t≠u → Disjoint (charged M (C t)) (charged M (C u))) :
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun t=>kind (C t).band (C t).inside) := by
  let cost (i : Fin (original M).val.B):=(11/50:ℝ)-assignedArc M i
  let g:=fun t=>kind (C t).band (C t).inside
  let A:=Finset.univ.biUnion (fun t=>charged M (C t))
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have rp : 0<optimalRadius M.count:=lt_trans (by norm_num : (0:ℝ)<1/5) M.above_fifth
  have unit:=B15.PositiveCells.alpha_bound rp (radius_bound M)
  have nz (i : Fin (original M).val.B) : 0≤cost i:=sub_nonneg.mpr (((assigned_budget M).2 i).2.trans unit)
  have fee (t : Fin n) : (loss (g t):ℝ)≤1000*∑ i∈charged M (C t),cost i := by
    let F:=C t
    have inj:=sweep_inj M F.first (F.inside+2) F.room
    have len : (charged M F).card=F.inside+2:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
    have half : (∑ i∈charged M F,assignedArc M i)=sweep M F.first (F.inside+2):=Finset.sum_image inj
    change (loss (kind F.band F.inside):ℝ)≤1000*∑ i∈charged M F,cost i
    simp only [cost,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,len,half]
    exact price_loss _ _ _ (minimum_price M hb S F)
  have selected:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>fee t)
  rw [←Finset.mul_sum,←Finset.sum_biUnion (fun t _ u _ ne=>apart t u ne)] at selected
  change (∑ t,(loss (g t):ℝ))≤1000*∑ i∈A,cost i at selected
  have bud:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _=>nz i)
  have entire : (∑ i,cost i)=16*(11/50)-Real.pi := by
    simp only [cost,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,card,
      nsmul_eq_mul,(assigned_budget M).1,Nat.cast_ofNat]
  rw [entire] at bud
  exact census_of_deficit g (by linarith only [selected,bud])

theorem minimum_families (hb : M.diagram.B=16) : ∃ w,ReactionSum.Gaps M w ∧
    ∀ (n : ℕ) (C : Fin n→MinimumCell M w),
      (∀ t u,t≠u → Disjoint (charged M (C t)) (charged M (C u))) →
      DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun t=>kind (C t).band (C t).inside) := by
  obtain ⟨w,S⟩:=ReactionSum.physical M hb
  exact ⟨w,S,fun _=>minimum_packing M hb S⟩

end
end DiskCovering.N30.Lower.B16.LongCells
