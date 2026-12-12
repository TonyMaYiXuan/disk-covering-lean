module

public import DiskCovering.N30.Lower.B15.PositiveCells.Switches

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqNorm sqNorm_scale vadd vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

def pinRay (s : State D) (i : Fin D.B) (k : Bool) : Point :=
  vsub (s.q i) (s.c (site (.inr (i,k))))

def reaction (s : State D) (w : Leg D → ℝ) (i : Fin D.B) : Point :=
  vadd (vsmul (w (.inr (i,false))) (pinRay s i false))
    (vsmul (w (.inr (i,true))) (pinRay s i true))

def radialWeight (s : State D) (w : Leg D → ℝ) (i : Fin D.B) : ℝ :=
  dot (s.q i) (reaction s w i) / sqNorm (s.q i)

theorem reaction_part (s : State D) (w : Leg D → ℝ) (b : Bool) (i : Fin D.B) :
    part b (reaction s w i) = ∑ k : Bool,w (.inr (i,k))*part b (pinRay s i k) := by
  rw [Fintype.sum_bool]
  cases b <;> exact add_comm _ _

/-- The force balance at all free labels leaves the sum of boundary forces
zero. It uses the same leg price for its site and for its tip. -/
theorem boundary_force_zero (s : State D) {w : Leg D → ℝ} (H : Balanced s w) (b : Bool) :
    ∑ i,part b (reaction s w i)=0 := by
  let E (l : Leg D) := w l*part b (vsub (tip s l) (s.c (site l)))
  have site_sum (i : Fin D.m) : ∑ l, (if site l=i then E l else 0)=0 := by
    convert H.station i b using 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : site l=i <;> simp [E,h]
  have hz : ∑ l,E l=0 := calc
    _ = ∑ l : Leg D, ∑ i : Fin D.m, if site l=i then E l else 0 := by simp
    _ = ∑ i : Fin D.m, ∑ l, if site l=i then E l else 0 := Finset.sum_comm
    _ = 0 := by simp [site_sum]
  have hf (f : D.Face) : ∑ j : Vertex f,E (.inl ⟨f,j⟩)=0 := H.face f b
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type] at hz
  simp only [hf,Finset.sum_const_zero,zero_add] at hz
  simpa only [reaction_part,pinRay,E,tip] using hz

variable {ρ : ℝ} (M : StrictModel ρ)

theorem pin_inward (i : Fin (original M).val.B) (k : Bool) :
    0<dot ((scaled M).q i) (pinRay (scaled M) i k) := by
  let s := scaled M
  have hQ : 0<s.Q := zero_lt_one.trans (admissible M).1
  have hunit : sqNorm (s.q i) = s.Q^2 := (admissible M).2.1 i
  let c := site (D:=(original M).val) (.inr (i,k))
  have hw : sqNorm (s.c c)<s.Q^2 := by
    change sqNorm (vsmul (Q M) _) < (Q M)^2
    rw [sqNorm_scale]
    have hQ' : 0<Q M := hQ
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (Classification.LimitDiagram.minimum_wall M (Fin.cast (original M).property c)).2 (sq_pos_of_pos hQ')
  change 0<dot (s.q i) (vsub (s.q i) (s.c c))
  dsimp [dot,sqNorm,vsub] at hw hunit ⊢
  nlinarith only [hw,hunit,sq_nonneg ((s.q i).1-(s.c c).1),sq_nonneg ((s.q i).2-(s.c c).2)]

theorem radial_mass {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w) (i : Fin (original M).val.B) :
    0≤radialWeight (scaled M) w i ∧ (0<radialWeight (scaled M) w i ↔
      0<w (.inr (i,false)) ∨ 0<w (.inr (i,true))) := by
  let s:=scaled M
  let p:=s.q i
  let z:=reaction s w i
  have hn : 0<sqNorm p:=by
    rw [show sqNorm p=s.Q^2 from (admissible M).2.1 i]
    exact sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have hd : dot p z = w (.inr (i,false))*dot p (pinRay s i false) +
      w (.inr (i,true))*dot p (pinRay s i true) := by dsimp [z,reaction,dot,vadd,vsmul]; ring
  have ha := pin_inward M i false
  have hb := pin_inward M i true
  have hwa := H.nonnegative (.inr (i,false))
  have hwb := H.nonnegative (.inr (i,true))
  change 0≤dot p z/sqNorm p ∧ _
  have hdot : 0≤dot p z := by rw [hd]; exact add_nonneg (mul_nonneg hwa ha.le) (mul_nonneg hwb hb.le)
  refine ⟨div_nonneg hdot hn.le,?_⟩
  change 0<dot p z/sqNorm p ↔ _
  rw [div_pos_iff_of_pos_right hn,hd]
  constructor
  · intro hp
    by_contra! hz
    rw [le_antisymm hz.1 hwa,le_antisymm hz.2 hwb] at hp
    linarith
  · rintro (hu|hv')
    · exact add_pos_of_pos_of_nonneg (mul_pos hu ha) (mul_nonneg hwb hb.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hwa ha.le) (mul_pos hv' hb)

theorem zero_reaction_of_unloaded {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (nonpos : radialWeight (scaled M) w i≤0) : reaction (scaled M) w i=(0,0) := by
  have both : ¬(0<w (.inr (i,false)) ∨ 0<w (.inr (i,true))) :=
    fun e=>nonpos.not_gt ((radial_mass M H i).2.mpr e)
  obtain ⟨left,right⟩:=not_or.mp both
  have a:=le_antisymm (le_of_not_gt left) (H.nonnegative _)
  have b:=le_antisymm (le_of_not_gt right) (H.nonnegative _)
  simp [reaction,a,b,vsmul,vadd]

/-- The tangential equation at an individually identified switch determines
its full vector reaction. Strict interiority of both original centres then
detects exactly which switches carry a positive reaction. -/
theorem radial_reaction_of_unique {w : Leg (original M).val → ℝ}
    (H : Balanced (scaled M) w) (i : Fin (original M).val.B)
    (unique : ∀ j,(scaled M).q j=(scaled M).q i → j=i) :
    let s := scaled M
    let a := radialWeight s w i
    reaction s w i = vsmul a (s.q i) ∧ 0≤a ∧
      (0<a ↔ 0<w (.inr (i,false)) ∨ 0<w (.inr (i,true))) := by
  let s:=scaled M
  let p:=s.q i
  let z:=reaction s w i
  have hn : 0<sqNorm p := by
    change 0 < sqNorm ((scaled M).q i)
    rw [(admissible M).2.1 i]
    exact sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have ht : cross p z=0 := by
    have h:=two_switch_forces_of_unique M H i unique
    change _+_=0 at h
    dsimp only [p,z,reaction,vadd,vsmul,cross,pinRay] at ⊢
    dsimp only [s,cross] at h ⊢
    linarith only [h]
  have hv : z = vsmul (dot p z / sqNorm p) p := by
    have hne := hn.ne'
    apply Prod.ext
    · dsimp [vsmul,dot,sqNorm] at ⊢
      dsimp [cross] at ht
      dsimp [sqNorm] at hne
      field_simp [hne]
      linear_combination -p.2 * ht
    · dsimp [vsmul,dot,sqNorm] at ⊢
      dsimp [cross] at ht
      dsimp [sqNorm] at hne
      field_simp [hne]
      linear_combination p.1 * ht
  exact ⟨hv,radial_mass M H i⟩

theorem radial_reaction (hB : M.diagram.B=15) {w : Leg (original M).val → ℝ}
    (H : Balanced (scaled M) w) (i : Fin (original M).val.B) :
    let s := scaled M
    let a := radialWeight s w i
    reaction s w i = vsmul a (s.q i) ∧ 0≤a ∧
      (0<a ↔ 0<w (.inr (i,false)) ∨ 0<w (.inr (i,true))) :=
  radial_reaction_of_unique M H i (fun _ eq=>positive_switch_injective M hB eq)

theorem radial_force_zero (hB : M.diagram.B=15) {w : Leg (original M).val → ℝ}
    (H : Balanced (scaled M) w) (normal : Point) :
    ∑ i,radialWeight (scaled M) w i * dot normal ((scaled M).q i)=0 := by
  let s:=scaled M
  have term (i : Fin (original M).val.B) : radialWeight s w i*dot normal (s.q i) =
      normal.1*part false (reaction s w i) + normal.2*part true (reaction s w i) := by
    rw [(radial_reaction M hB H i).1]
    dsimp [part,vsmul,dot]
    ring
  rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,boundary_force_zero s H,boundary_force_zero s H]
  ring

theorem no_open_semicircle (hB : M.diagram.B=15) {w : Leg (original M).val → ℝ}
    (H : Balanced (scaled M) w) (normal : Point) :
    ∃ i, 0<radialWeight (scaled M) w i ∧ dot normal ((scaled M).q i)≤0 := by
  let s:=scaled M
  obtain ⟨⟨j,k⟩,hj⟩ := H.positive_switch
  have hj' : 0<radialWeight s w j := (radial_reaction M hB H j).2.2.mpr
    (by cases k with
        | false => exact Or.inl hj
        | true => exact Or.inr hj)
  by_contra! h
  have hnon (i : Fin (original M).val.B) := (radial_reaction M hB H i).2.1
  have ht := Finset.sum_pos' (s:=Finset.univ)
    (f:=fun i => radialWeight s w i*dot normal (s.q i))
    (fun i _ => by
      rcases (hnon i).eq_or_lt with hz|hp
      · rw [←hz,zero_mul]
      · exact mul_nonneg hp.le (h i hp).le)
    ⟨j,Finset.mem_univ _,mul_pos hj' (h j hj')⟩
  linarith only [ht,radial_force_zero M hB H normal]

end
end DiskCovering.N30.Lower.B15.PositiveCells
