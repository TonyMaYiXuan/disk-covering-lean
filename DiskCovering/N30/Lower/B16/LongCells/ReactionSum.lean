module

public import DiskCovering.N30.Lower.B15.PositiveCells.GroupedWork
public import DiskCovering.N30.Lower.B16.LongCells.LimitPins
public import DiskCovering.N30.Lower.B15.PositiveCells.GapWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.ReactionSum
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)

include H in
theorem force_zero (n : Point) : (∑ i,radialWeight (scaled M) w i*dot n ((scaled M).q i))=0 := by
  rw [←B15.PositiveCells.GroupedWork.radial_work M H (fun _=>n)]
  have pair (p : Point) : dot n p=n.1*part false p+n.2*part true p:=rfl
  simp only [pair,Finset.sum_add_distrib,←Finset.mul_sum,boundary_force_zero _ H,mul_zero,add_zero]

include H in
theorem energy (n : Point) : (∑ l,w l*dot n (vsub (tip (scaled M) l) ((scaled M).c (site l)))^2)=
    ∑ i,radialWeight (scaled M) w i*dot n ((scaled M).q i)^2 := by
  let s:=scaled M
  let V (x : Point):=vsmul (dot n x) n
  have e (x y : Point) : dot (vsub (V x) (V y)) (vsub x y)=dot n (vsub x y)^2 := by dsimp [V,vsmul,vsub,dot];ring
  have d (x : Point) : dot (V x) x=dot n x^2 := by dsimp [V,vsmul,dot];ring
  simpa only [e,d] using (work_formula s H V).trans (B15.PositiveCells.GroupedWork.radial_work M H V)

include H in
theorem isolated_load (hb : M.diagram.B=16) :
    ∃ i∈DiskCovering.N30.Lower.B16.LongCells.LimitPins.isolated M,0<radialWeight (scaled M) w i := by
  let s:=scaled M
  obtain ⟨⟨j,b⟩,hj⟩:=H.positive_switch
  have pos : 0<radialWeight s w j:=(radial_mass M H j).2.mpr (by cases b <;> simp_all)
  by_contra! no
  have miss (k : Fin (original M).val.B) (hk : 0<radialWeight s w k) : k∉DiskCovering.N30.Lower.B16.LongCells.LimitPins.isolated M :=
    fun mem=>(no k mem).not_gt hk
  obtain ⟨z,zc,eq⟩:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.shared_position M hb (miss j pos)
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have bound:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.collapsed_budget M
  have one : (DiskCovering.N30.Lower.B16.LongCells.LimitPins.collapsed M).card≤1:=by omega
  have same (i : Fin (original M).val.B) (hi : 0<radialWeight s w i) : s.q i=s.q j := by
    obtain ⟨k,kc,ik⟩:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.shared_position M hb (miss i hi)
    exact ik.trans ((congrArg s.q (Finset.card_le_one.mp one k kc z zc)).trans eq.symm)
  have self : 0<dot (s.q j) (s.q j) := by
    have dotSelf (x : Point) : dot x x=sqNorm x := by dsimp [dot,sqNorm];ring
    rw [dotSelf,(admissible M).2.1 j]
    exact sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have all (i : Fin (original M).val.B) : 0≤radialWeight s w i*dot (s.q j) (s.q i) := by
    rcases (radial_mass M H i).1.eq_or_lt with equ|positive
    · rw [←equ,zero_mul]
    · rw [same i positive]
      exact mul_nonneg positive.le self.le
  have total:=Finset.sum_pos' (s:=Finset.univ) (fun i _=>all i)
    ⟨j,Finset.mem_univ _,mul_pos pos self⟩
  linarith only [total,force_zero M H (s.q j)]

private theorem zero_terms {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hp : ∀ i,0≤f i) (hz : ∑ i,f i=0) (j : ι) : f j=0 := by
  have h:=Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun i _ => hp i) (Finset.mem_univ j)
  rw [hz] at h
  exact le_antisymm h (hp j)

include H in
theorem no_closed_semicircle (hb : M.diagram.B=16) (n : Point) (hn : n≠(0,0)) :
    ∃ i, 0<radialWeight (scaled M) w i ∧ dot n ((scaled M).q i)<0 := by
  let s:=scaled M
  by_contra! h
  have na (i : Fin (original M).val.B) : 0≤radialWeight s w i := (radial_mass M H i).1
  have prod (i : Fin (original M).val.B) : 0≤radialWeight s w i*dot n (s.q i) := by
    rcases (na i).eq_or_lt with hz|hp
    · rw [←hz,zero_mul]
    · exact mul_nonneg hp.le (h i hp)
  have annihilate:=zero_terms _ prod (force_zero M H n)
  have sum : ∑ l,w l*dot n (vsub (tip s l) (s.c (site l)))^2=0 := by
    rw [energy M H n]
    apply Finset.sum_eq_zero
    intro i _
    rw [pow_two,←mul_assoc,annihilate,zero_mul]
  have rods0:=zero_terms _ (fun l => mul_nonneg (H.nonnegative l) (sq_nonneg _)) sum
  obtain ⟨j,alone,hj'⟩:=isolated_load M H hb
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  obtain ⟨_,_,side,_,hw,_⟩:=end_sides_of_unique M H j hj' (by omega) (Finset.mem_filter.mp alone).2
  let p:=s.q j
  let c:=s.c (site (.inr (j,false)))
  have pin0 : dot n p=0 := (mul_eq_zero.mp (annihilate j)).resolve_left hj'.ne'
  have rod0 : dot n (vsub p c)=0 := by
    have z:=(mul_eq_zero.mp (rods0 (.inr (j,false)))).resolve_left hw.ne'
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp z
  have cc : dot n c=0 := by
    change n.1*(p.1-c.1)+n.2*(p.2-c.2)=0 at rod0
    dsimp only [dot] at pin0 ⊢
    linarith only [pin0,rod0]
  have id : sqNorm n*cross p c = dot n p*cross n c-cross n p*dot n c := by
    dsimp [sqNorm,dot,cross]; ring
  rw [pin0,cc,zero_mul,mul_zero,sub_zero] at id
  have nn : 0<sqNorm n := by simpa [sqNorm,sqDist] using sqDist_pos hn
  exact side.ne ((mul_eq_zero.mp id).resolve_left nn.ne')

include H in
/-- For every interval with no interior loaded label, its endpoint half-angle
is strictly less than a right angle, and at least eight responsibilities
lie on the complementary arc. This uses the minimum's true angular sweep. -/
theorem short_gap (hb : M.diagram.B=16) (i : Fin (original M).val.B) (k : ℕ)
    (hk : k≤(original M).val.B)
    (empty : ∀ t : ℕ,0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0) :
    sweep M i k<Real.pi/2 ∧ k≤8 := by
  have short:=gap_of_surround M (no_closed_semicircle M H hb) i k hk empty
  refine ⟨short,?_⟩
  have card : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  let A:=sweptArcs M i k
  let C:=Finset.univ\A
  have inj:=sweep_inj M i k hk
  have kc : A.card=k:=(Finset.card_image_of_injOn inj).trans (Finset.card_range _)
  have cc : C.card=16-k:=by rw [show C=Finset.univ\A from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ,Fintype.card_fin,kc,card]
  have exactArc : (∑ t∈A,assignedArc M t)=sweep M i k:=Finset.sum_image inj
  have tot:=Finset.sum_sdiff (Finset.subset_univ A) (f:=assignedArc M)
  rw [exactArc,(assigned_budget M).1] at tot
  have upper (t : Fin (original M).val.B) : assignedArc M t≤Real.pi*(7/100):=by
    linarith only [(common_gap_bound M t).2,Real.pi_pos]
  have rest:=Finset.sum_le_sum (s:=C) (fun t _=>upper t)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  by_contra! long
  have seven : (C.card:ℝ)≤7:=by exact_mod_cast (show C.card≤7 by omega)
  have cap:=mul_le_mul_of_nonneg_right seven (show 0≤Real.pi*(7/100) by positivity)
  change (∑ t∈C,assignedArc M t)+sweep M i k=Real.pi at tot
  linarith only [tot,short,rest,cap,Real.pi_pos]

/-- All conclusions use the same minimum and the same equilibrium multiplier. -/
structure Gaps (w : Leg (original M).val→ℝ) : Prop where
  pins : DiskCovering.N30.Lower.B16.LongCells.LimitPins.Stress M w
  surround : ∀ n : Point,n≠(0,0) → ∃ i,0<radialWeight (scaled M) w i ∧ dot n ((scaled M).q i)<0
  gap : ∀ (i : Fin (original M).val.B) (k : ℕ),k≤(original M).val.B →
    (∀ t : ℕ,0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0) →
    sweep M i k<Real.pi/2 ∧ k≤8
  chord : ∀ (i : Fin (original M).val.B) (k : ℕ),k≤(original M).val.B →
    (∀ t : ℕ,0<t → t<k → radialWeight (scaled M) w (afterPin M i t)≤0) →
    ∀ l : Leg (original M).val,0<w l →
    let s:=scaled M
    let θ:=sweep M i k
    let p:=s.q i
    let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
    dot n (tip s l)≤s.Q^2*Real.cos θ ∧ dot n (s.c (site l))≤s.Q^2*Real.cos θ

theorem physical (hb : M.diagram.B=16) : ∃ w,Gaps M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.physical M hb
  exact ⟨w,S,no_closed_semicircle M S.balanced hb,short_gap M S.balanced hb,chord_support_any M S.balanced⟩

end
end DiskCovering.N30.Lower.B16.LongCells.ReactionSum
