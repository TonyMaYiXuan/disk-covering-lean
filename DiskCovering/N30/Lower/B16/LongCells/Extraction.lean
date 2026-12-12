module

public import DiskCovering.N30.Lower.B16.LongCells.EmptyWindow
public import DiskCovering.N30.Lower.B16.LongCells.SixPower
public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Complete

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- The data of an interval in the original cyclic order. The positive rod
path, its cone, and its length band are recovered from the minimum. -/
structure IsolatedGap (w : Leg (original M).val→ℝ) where
  first : Fin (original M).val.B
  inside : ℕ
  room : inside+2≤(original M).val.B
  left : first∈LimitPins.isolated M
  right : afterPin M first (inside+2)∈LimitPins.isolated M
  start_load : 0<radialWeight (scaled M) w first
  end_load : 0<radialWeight (scaled M) w (afterPin M first (inside+2))
  gap : ∀ t : ℕ,0<t → t< inside+2 → radialWeight (scaled M) w (afterPin M first t)≤0

theorem extract_cell (hb : M.diagram.B=16) (S : ReactionSum.Gaps M w) (G : IsolatedGap M w) :
    ∃ C : MinimumCell M w,C.first=G.first ∧ C.inside=G.inside := by
  let H:=S.pins.balanced
  let i:=G.first
  let k:=G.inside
  let θ:=sweep M i (k+2)
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have two : 2≤(original M).val.B:=by omega
  have uq:=(Finset.mem_filter.mp G.left).2
  have vr:=(Finset.mem_filter.mp G.right).2
  obtain ⟨short,cap⟩:=S.gap i (k+2) G.room G.gap
  have pos : 0<θ:=LimitPins.sweep_pos M i (k+2) G.room (by omega)
  obtain ⟨p,chainOrder⟩:=B15.PositiveCells.Sweep.ordered_isolated_route M H i (k+2) G.room two pos short uq vr G.start_load G.end_load G.gap
  obtain ⟨m,hm⟩:=even_route M H p
  obtain ⟨steps,z,first,last,legs,cone⟩:=p
  change steps=2*m at hm
  subst steps
  have lo : 2≤m:=by
    by_contra! small
    have le : m≤1:=by omega
    interval_cases m
    · have eqn : z 0=(scaled M).q (afterPin M i (k+2)):=last
      exact LimitPins.separated M i (k+2) (by omega) G.room (by omega) (first.symm.trans eqn)
    · have l : LoadedStep (scaled M) w (z 0) (z 1):=legs 0
      have r : LoadedStep (scaled M) w (z 1) (z (Fin.last 2)):=legs 1
      rw [first] at l
      rw [last] at r
      exact no_two_step_of_unique M H i (k+2) (by omega) (by omega) uq vr (z 1) l r
  have turn:=turn_of_isolated_ends M H i (k+2) G.room two uq vr short G.start_load G.end_load G.gap
  obtain ⟨v,v0,top,pay,_,proj,_⟩:=window_projection M H i k m G.room two G.start_load G.end_load
    uq vr pos short.le z ⟨first,last⟩ legs ⟨turn,cone⟩
  have insidePos : 0<k:=by
    by_contra! zero
    have kz : k=0:=by omega
    have fee : θ≤2*B15.Endpoint.beta (scaled M).Q v:=by
      change θ≤2*B15.Endpoint.beta (scaled M).Q v+(k:ℝ)*Real.arcsin (optimalRadius M.count) at pay
      simpa only [kz,Nat.cast_zero,zero_mul,add_zero] using pay
    have sine : 0≤Real.sin (θ+v):=Real.sin_nonneg_of_mem_Icc
      ⟨by linarith only [pos,v0],by linarith only [top,Real.pi_pos]⟩
    exact empty_window (admissible M).1 pos v0 top fee
      ((mul_le_mul_of_nonneg_right (show (2:ℝ)≤m by exact_mod_cast lo) sine).trans proj)
  have mono : Real.sin θ≤Real.sin (θ+v):=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [Real.pi_pos,pos]) top (by linarith only [v0])
  have sinpos : 0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi pos (by linarith only [short,Real.pi_pos])
  have bound : (m:ℝ)≤(scaled M).Q:=by
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg m)).trans proj) sinpos
  have qlt : (scaled M).Q<5:=by
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ (lt_trans (by norm_num : (0:ℝ)<1/5) M.above_fifth) (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  have hi : m<5:=by exact_mod_cast (bound.trans_lt qlt)
  obtain ⟨l,hl⟩ : ∃ l : LengthBand,l.steps=2*m:=by
    interval_cases m
    · exact ⟨.four,rfl⟩
    · exact ⟨.six,rfl⟩
    · exact ⟨.eight,rfl⟩
  exact ⟨⟨i,k,m,l,hl,insidePos,G.room,G.left,G.right,G.start_load,G.end_load,G.gap,z,
    ⟨first,last⟩,legs,cone,chainOrder⟩,rfl,rfl⟩

theorem isolated_windows (hb : M.diagram.B=16) :
    ∃ w,ReactionSum.Gaps M w ∧ ∀ G : IsolatedGap M w,∃ C : MinimumCell M w,
      C.first=G.first ∧ C.inside=G.inside ∧ Priced C.band G.inside (sweep M G.first (G.inside+2)) := by
  obtain ⟨w,S⟩:=ReactionSum.physical M hb
  refine ⟨w,S,fun G=>?_⟩
  obtain ⟨C,fi,sz⟩:=extract_cell M hb S G
  exact ⟨C,fi,sz,by simpa only [fi,sz] using minimum_price M hb S C⟩

/-- One physical minimum supplies both the ordered rods and the strictly
interior middle center of every six-rod interval in this family. -/
theorem ordered_windows (hb : M.diagram.B=16) :
    ∃ w,ReactionSum.Gaps M w ∧ ∀ G : IsolatedGap M w,∃ C : MinimumCell M w,
      C.first=G.first ∧ C.inside=G.inside ∧ Function.Injective C.points ∧
      (∀ e f : Fin (2*C.pairs),e≤f → cross (rodDelta C.points e) (rodDelta C.points f)≤0) ∧
      (∀ j : Fin (2*C.pairs+1),sqNorm (C.points j)+(j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)≤(scaled M).Q^2) ∧
      (C.band=.eight → ∀ j : Fin (2*C.pairs+1),2≤j.val → j.val≤6 → sqNorm (C.points j)<((scaled M).Q-1)^2) ∧
      (C.band=.six → ∀ j : Fin (2*C.pairs+1),j.val=3 →
        sqNorm (C.points j)+9≤(scaled M).Q^2 ∧ sqNorm (C.points j)<((scaled M).Q-1)^2) := by
  obtain ⟨w,S⟩:=ReactionSum.physical M hb
  refine ⟨w,S,fun G=>?_⟩
  obtain ⟨C,fi,sz⟩:=extract_cell M hb S G
  exact ⟨C,fi,sz,C.order.injective,C.order.clockwise,SixPower.all_sites M hb S C,
    SixPower.eight_interior M hb S C,fun six j mid=>
    ⟨SixPower.physical M hb S C six j mid,SixPower.inner M hb S C six j mid⟩⟩

def gapArcs (G : IsolatedGap M w) : Finset (Fin (original M).val.B) :=
  sweptArcs M G.first (G.inside+2)

/-- Every disjoint family of qualifying original intervals is jointly
realised and priced for one choice of the balanced minimum stress. -/
theorem extracted_packing (hb : M.diagram.B=16) :
    ∃ w,ReactionSum.Gaps M w ∧ ∀ (n : ℕ) (G : Fin n→IsolatedGap M w),
      (∀ t u,t≠u → Disjoint (gapArcs M (G t)) (gapArcs M (G u))) →
      ∃ l : Fin n→LengthBand,
        (∀ t,Priced (l t) (G t).inside (sweep M (G t).first ((G t).inside+2))) ∧
        DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun t=>kind (l t) (G t).inside) := by
  obtain ⟨w,S⟩:=ReactionSum.physical M hb
  refine ⟨w,S,?_⟩
  intro n G apart
  choose C first inside using fun t=>extract_cell M hb S (G t)
  have same (t : Fin n) : charged M (C t)=gapArcs M (G t):=by
    simp only [charged,gapArcs,first,inside]
  refine ⟨fun t=>(C t).band,fun t=>?_,?_⟩
  · simpa only [first,inside] using minimum_price M hb S (C t)
  · have bound:=minimum_packing M hb S C (fun t u ne=>by simpa only [same] using apart t u ne)
    simpa only [inside] using bound

end
end DiskCovering.N30.Lower.B16.LongCells
