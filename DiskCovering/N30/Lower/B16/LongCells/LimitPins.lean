module

public import DiskCovering.N30.Lower.B15.PositiveCells.PinSweep
public import DiskCovering.N30.Lower.B15.PositiveCells.CommonAnchors

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.LimitPins
open DiskCovering.Geometry.Basic (cross dot sqNorm vsmul)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open B15.PositiveCells DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem fourteen (A : Finset (Fin (original M).val.B)) (h : A.card≤14) :
    (∑ o∈A,assignedArc M o)≤Real.pi*(98/100) := by
  have bound (i : Fin (original M).val.B) : assignedArc M i≤Real.pi*(7/100) := by
    linarith only [(common_gap_bound M i).2,Real.pi_pos]
  have sum:=Finset.sum_le_sum (s:=A) (fun i _=>bound i)
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have hr : (A.card:ℝ)≤14:=by exact_mod_cast h
  nlinarith only [sum,mul_le_mul_of_nonneg_right hr (show 0≤Real.pi*(7/100) by positivity)]

theorem sweep_pos (i : Fin (original M).val.B) (k : ℕ)
    (room : k≤(original M).val.B) (back : (original M).val.B-k≤14) :
    0<sweep M i k := by
  let A:=sweptArcs M i k
  have inj:=sweep_inj M i k room
  have card : A.card=k:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have comp : (Finset.univ\A).card≤14:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin,card]
    exact back
  have lower:=fourteen M _ comp
  have sum:=Finset.sum_sdiff (Finset.subset_univ A) (f:=assignedArc M)
  have price : (∑ j∈A,assignedArc M j)=sweep M i k:=Finset.sum_image inj
  rw [(assigned_budget M).1,price] at sum
  linarith only [sum,lower,Real.pi_pos]

/-- Every two-sided arc whose forward and reverse index counts are at most
fourteen has different end points even in the limiting stress diagram. -/
theorem separated (i : Fin (original M).val.B) (k : ℕ) (small : k≤14)
    (room : k≤(original M).val.B) (back : (original M).val.B-k≤14) :
    (scaled M).q i≠(scaled M).q (afterPin M i k) := by
  let A:=sweptArcs M i k
  have inj:=sweep_inj M i k room
  have card : A.card=k:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have price : (∑ j∈A,assignedArc M j)=sweep M i k:=Finset.sum_image inj
  have upper:=fourteen M A (by omega)
  have comp : (Finset.univ\A).card≤14:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin,card]
    exact back
  have lower:=fourteen M _ comp
  have sum:=Finset.sum_sdiff (Finset.subset_univ A) (f:=assignedArc M)
  rw [(assigned_budget M).1,price] at sum
  rw [price] at upper
  have sin:=Real.sin_pos_of_pos_of_lt_pi (by linarith only [sum,lower,Real.pi_pos] : 0<sweep M i k)
    (by linarith only [upper,Real.pi_pos] : sweep M i k<Real.pi)
  intro equal
  have rot:=(sweep_frame_any M i k).1
  rw [←equal] at rot
  have dotSelf (p : Point) : dot p p=sqNorm p := by dsimp [dot,sqNorm];ring
  rw [dotSelf] at rot
  rw [(admissible M).2.1 i,Real.cos_two_mul',Real.cos_sq'] at rot
  have qpos : 0<(scaled M).Q := zero_lt_one.trans (admissible M).1
  nlinarith only [rot,mul_pos (sq_pos_of_pos qpos) (sq_pos_of_pos sin)]

def collapsed : Finset (Fin (original M).val.B) := Finset.univ.filter
  (fun i=>(scaled M).q i=(scaled M).q ((original M).val.boundary.next i))

theorem empty_angle (i : Fin (original M).val.B) (h : i∈collapsed M) : assignedArc M i=0 := by
  have e:=(Finset.mem_filter.mp h).2
  have rot:=assigned_sine_any M i
  dsimp only at rot
  rw [←e,show cross ((scaled M).q i) ((scaled M).q i)=0 by dsimp [cross]; ring] at rot
  have nonneg:=((assigned_budget M).2 i).1
  by_contra notZero
  have pos : 0<assignedArc M i:=lt_of_le_of_ne nonneg (Ne.symm notZero)
  have less : 2*assignedArc M i<Real.pi:=by linarith only [(common_gap_bound M i).2,Real.pi_pos]
  exact (mul_pos (sq_pos_of_pos (zero_lt_one.trans (admissible M).1))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<2*assignedArc M i) less)).ne' rot.symm

theorem collapsed_budget : (collapsed M).card+15≤(original M).val.B := by
  let A:=collapsed M
  have total:=Finset.sum_sdiff (Finset.subset_univ A) (f:=assignedArc M)
  have equal : (∑ i∈A,assignedArc M i)=0 := Finset.sum_eq_zero (fun i hi=>empty_angle M i hi)
  rw [(assigned_budget M).1,equal,add_zero] at total
  have count : (Finset.univ\A).card=(original M).val.B-A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin]
  by_contra! low
  have cap:=fourteen M (Finset.univ\A) (by dsimp only [A] at *;omega)
  linarith only [total,cap,Real.pi_pos]

theorem neighbors_only (hb : M.diagram.B=16) {i j : Fin (original M).val.B}
    (eq : (scaled M).q i=(scaled M).q j) :
    i=j ∨ ((original M).val.boundary.next i=j ∧ i∈collapsed M) ∨
      ((original M).val.boundary.next j=i ∧ j∈collapsed M) := by
  let D:=(original M).val
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  obtain ⟨t,hit⟩:=(rotateAt_bijective i).2 j
  have step : afterPin M i t.val=j:=hit
  have bound:=t.isLt
  by_cases z : t.val=0
  · rw [z] at step
    exact Or.inl step
  by_cases o : t.val=1
  · rw [o,after_step M i 0] at step
    change D.boundary.next i=j at step
    exact Or.inr (Or.inl ⟨step,Finset.mem_filter.mpr ⟨Finset.mem_univ _,step.symm ▸ eq⟩⟩)
  by_cases last : t.val=15
  · have endstep : afterPin M i (t.val+1)=i:=by
      apply Fin.ext
      change (((finRotate D.B)^[t.val+1]) i).val=i.val
      rw [finRotate_iterate_val,show t.val+1=D.B by rw [last]; exact card.symm,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    rw [after_step,step] at endstep
    exact Or.inr (Or.inr ⟨endstep,Finset.mem_filter.mpr ⟨Finset.mem_univ _,endstep.symm ▸ eq.symm⟩⟩)
  exact (separated M i t.val (by omega) (by omega) (by omega) (step.symm ▸ eq)).elim

def isolated : Finset (Fin (original M).val.B) := Finset.univ.filter
  (fun i=>∀ j,(scaled M).q j=(scaled M).q i → j=i)

theorem fourteen_isolated (hb : M.diagram.B=16) : 14≤(isolated M).card := by
  let D:=(original M).val
  let C:=collapsed M
  let bad:=C∪C.image D.boundary.next
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have one:=collapsed_budget M
  have small : C.card≤1:=by change (collapsed M).card≤1;omega
  have two : bad.card≤2 := (Finset.card_union_le _ _).trans (by
    have cap:=Finset.card_image_le (s:=C) (f:=D.boundary.next);omega)
  have good : Finset.univ\bad⊆isolated M := by
    intro i hi
    have nf : i∉bad:=(Finset.mem_sdiff.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j eq=>?_⟩
    rcases neighbors_only M hb eq with hit|⟨succ,h⟩|⟨_,h⟩
    · exact hit
    · exact (nf (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,h,succ⟩))).elim
    · exact (nf (Finset.mem_union_left _ h)).elim
  have cnt:=Finset.card_le_card good
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad),Finset.card_univ,Fintype.card_fin] at cnt
  omega

theorem shared_position (hb : M.diagram.B=16) {i : Fin (original M).val.B} (hi : i∉isolated M) :
    ∃ k∈collapsed M,(scaled M).q i=(scaled M).q k := by
  have lacks : ¬∀ j,(scaled M).q j=(scaled M).q i → j=i := by
    intro all
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,all⟩)
  push Not at lacks
  obtain ⟨j,eq,ne⟩:=lacks
  rcases neighbors_only M hb eq with same|⟨_,jc⟩|⟨_,ic⟩
  · exact (ne same).elim
  · exact ⟨j,jc,eq.symm⟩
  · exact ⟨i,ic,rfl⟩

/-- Individual tangent and rod equations hold at every uniquely labelled switch.
The cardinality and the multiplier refer to the same fixed-label minimum. -/
structure Stress (w : Leg (original M).val→ℝ) : Prop where
  balanced : Balanced (scaled M) w
  count : 14≤(isolated M).card
  radial : ∀ i∈isolated M,
    reaction (scaled M) w i=vsmul (radialWeight (scaled M) w i) ((scaled M).q i)
  anchors : ∀ i∈isolated M,0<radialWeight (scaled M) w i →
    let t:=scaled M
    let a:=t.c (site (.inr (i,false)))
    let b:=t.c (site (.inr (i,true)))
    sqDist (t.q i) a=1 ∧ sqDist (t.q i) b=1 ∧ cross (t.q i) a<0 ∧
      0<cross (t.q i) b ∧ 0<w (.inr (i,false)) ∧ 0<w (.inr (i,true))

theorem physical (hb : M.diagram.B=16) : ∃ w,Stress M w := by
  obtain ⟨w,H⟩:=minimum_balanced M
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  refine ⟨w,H,fourteen_isolated M hb,?_,?_⟩
  · intro i hi
    exact (radial_reaction_of_unique M H i (Finset.mem_filter.mp hi).2).1
  · intro i hi pos
    exact end_sides_of_unique M H i pos (by omega) (Finset.mem_filter.mp hi).2

end
end DiskCovering.N30.Lower.B16.LongCells.LimitPins
