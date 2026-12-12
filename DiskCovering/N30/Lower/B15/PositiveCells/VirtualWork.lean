module

public import DiskCovering.N30.Lower.B15.PositiveCells.Embedding

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (dot vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

private theorem part_sub (b : Bool) (u v : Point) :
    part b (vsub u v)=part b u-part b v := by cases b <;> rfl

private theorem coordinate_work (s : State D) {w : Leg D → ℝ} (H : Balanced s w)
    (v : Point → ℝ) (b : Bool) :
    ∑ l,w l*((v (tip s l)-v (s.c (site l))) * part b (vsub (tip s l) (s.c (site l)))) =
      ∑ i,v (s.q i)*part b (reaction s w i) := by
  let F (l : Leg D) := w l * part b (vsub (tip s l) (s.c (site l)))
  have norm (l : Leg D) : w l*((v (tip s l)-v (s.c (site l))) *
       part b (vsub (tip s l) (s.c (site l)))) =
       v (tip s l)*F l - v (s.c (site l))*F l := by dsimp only [F]; ring
  have sc (i : Fin D.m) : ∑ l : Leg D, (if site l=i then F l else 0)=0 := by
    convert H.station i b using 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : site l=i <;> simp [F,h]
  have hsites : ∑ l : Leg D, v (s.c (site l))*F l = 0 := calc
    _ = ∑ l : Leg D, ∑ i : Fin D.m, if site l=i then v (s.c i)*F l else 0 := by simp
    _ = ∑ i : Fin D.m, ∑ l, v (s.c i)*(if site l=i then F l else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : site l=i <;> simp [h]
    _ = 0 := by simp only [← Finset.mul_sum,sc,mul_zero,Finset.sum_const_zero]
  have hf (f : D.Face) : ∑ j : Vertex f,v (tip s (.inl ⟨f,j⟩))*F (.inl ⟨f,j⟩)=0 := by
    change ∑ j : Vertex f,v (s.w f)*(faceWeight w f j*part b (vsub (s.w f) (s.c j.val)))=0
    rw [←Finset.mul_sum,H.face,mul_zero]
  have noInterior :
      (∑ f : D.Face, ∑ j : Vertex f, v (tip s (.inl ⟨f,j⟩))*F (.inl ⟨f,j⟩))=0 :=
    Finset.sum_eq_zero (fun f _ => hf f)
  rw [Finset.sum_congr rfl (fun l _ => norm l),Finset.sum_sub_distrib,hsites,sub_zero,
    Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,noInterior,zero_add]
  simp only [reaction_part,Finset.mul_sum,F,pinRay,tip]

/-- Discrete virtual work on the positive geometric graph after merging any
coincident witness positions. A single test field can be restricted to a
component or to the part of a graph behind a proposed separating vertex. -/
theorem work_formula (s : State D) {w : Leg D → ℝ} (H : Balanced s w) (V : Point → Point) :
    ∑ l,w l*dot (vsub (V (tip s l)) (V (s.c (site l)))) (vsub (tip s l) (s.c (site l))) =
      ∑ i,dot (V (s.q i)) (reaction s w i) := by
  have split_dot (p q : Point) : dot p q=part false p*part false q+part true p*part true q := rfl
  simp only [split_dot,part_sub,mul_add,Finset.sum_add_distrib]
  have first := coordinate_work s H (fun p => part false (V p)) false
  have second := coordinate_work s H (fun p => part true (V p)) true
  simp only [part_sub] at first second
  rw [first, second]

/-- A nontrivial part of the positive graph that can communicate with the
rest only through one point must carry a boundary load away from that point.
The graph includes every original label, and the cut is tested by physical
positions, allowing distinct face labels at the same point. -/
theorem branch_has_pin {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (A : Set Point) (p : Point)
    (cut : ∀ l, 0<w l →
      (tip (scaled M) l∈A → (scaled M).c (site l)∈A ∨ (scaled M).c (site l)=p) ∧
      ((scaled M).c (site l)∈A → tip (scaled M) l∈A ∨ tip (scaled M) l=p))
    (edge : ∃ l,0<w l ∧ (tip (scaled M) l∈A ∨ (scaled M).c (site l)∈A)) :
    ∃ i,(scaled M).q i∈A ∧ (scaled M).q i≠p ∧ 0<radialWeight (scaled M) w i := by
  classical
  let s:=scaled M
  let V (x : Point) := if x∈A then vsub x p else (0,0)
  let E (l : Leg (original M).val) := w l*dot (vsub (V (tip s l)) (V (s.c (site l))))
    (vsub (tip s l) (s.c (site l)))
  have vbase : V p=(0,0) := by by_cases h : p∈A <;> simp [V,h,vsub]
  have von (x : Point) (hx : x∈A ∨ x=p) : V x=vsub x p := by
    rcases hx with ha|rfl
    · simp [V,ha]
    · simp [vbase,vsub]
  have full (l : Leg (original M).val) (hl : 0<w l) (ha : tip s l∈A ∨ s.c (site l)∈A) :
      E l=w l := by
    obtain ⟨h1,h2⟩:=(cut l hl)
    have both : (tip s l∈A ∨ tip s l=p) ∧ (s.c (site l)∈A ∨ s.c (site l)=p) := by
      rcases ha with h|h
      · exact ⟨Or.inl h,h1 h⟩
      · exact ⟨h2 h,Or.inl h⟩
    have eqn : dot (vsub (vsub (tip s l) p) (vsub (s.c (site l)) p)) (vsub (tip s l) (s.c (site l))) =
        sqDist (tip s l) (s.c (site l)) := by dsimp [vsub,dot,sqDist]; ring
    dsimp only [E]
    rw [von _ both.1,von _ both.2,eqn,unit_of_positive H l hl,mul_one]
  have hn (l : Leg (original M).val) : 0≤E l := by
    rcases (H.nonnegative l).eq_or_lt with hz|hp
    · dsimp only [E]; rw [←hz,zero_mul]
    · by_cases ha : tip s l∈A ∨ s.c (site l)∈A
      · rw [full l hp ha]; exact hp.le
      · obtain ⟨a,b⟩:=not_or.mp ha
        simp [E,V,a,b,vsub,dot]
  obtain ⟨l,hl,he⟩:=edge
  have hpos:=Finset.sum_pos' (s:=Finset.univ) (fun i _ => hn i)
    ⟨l,Finset.mem_univ _,by rw [full l hl he]; exact hl⟩
  by_contra! empty
  have zero (i : Fin (original M).val.B) : dot (V (s.q i)) (reaction s w i)=0 := by
    by_cases ha : s.q i∈A
    · by_cases hp : s.q i=p
      · simp [hp,vbase,dot]
      · rw [zero_reaction_of_unloaded M H i (empty i ha hp)]
        simp [dot]
    · simp [V,ha,dot]
  have hform := work_formula s H V
  change ∑ l,E l = _ at hform
  simp only [zero,Finset.sum_const_zero] at hform
  linarith

theorem positive_branch_has_pin {ρ : ℝ} (M : StrictModel ρ) (_hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (A : Set Point) (p : Point)
    (cut : ∀ l, 0<w l →
      (tip (scaled M) l∈A → (scaled M).c (site l)∈A ∨ (scaled M).c (site l)=p) ∧
      ((scaled M).c (site l)∈A → tip (scaled M) l∈A ∨ tip (scaled M) l=p))
    (edge : ∃ l,0<w l ∧ (tip (scaled M) l∈A ∨ (scaled M).c (site l)∈A)) :
    ∃ i,(scaled M).q i∈A ∧ (scaled M).q i≠p ∧ 0<radialWeight (scaled M) w i :=
  branch_has_pin M H A p cut edge

end
end DiskCovering.N30.Lower.B15.PositiveCells
