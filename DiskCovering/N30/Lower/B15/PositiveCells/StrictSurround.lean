module

public import DiskCovering.N30.Lower.B15.PositiveCells.PhysicalWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include hB H in
/-- Second moment in a single world direction. Both endpoints of every term
in the sum use the same physical leg and the same stress. -/
theorem directional_energy (n : Point) :
    let s:=scaled M
    (∑ l,w l*dot n (vsub (tip s l) (s.c (site l)))^2) =
      ∑ i,radialWeight s w i*dot n (s.q i)^2 := by
  let s:=scaled M
  let V (x : Point):=vsmul (dot n x) n
  have eqn (x y : Point) : dot (vsub (V x) (V y)) (vsub x y) = dot n (vsub x y)^2 := by
    dsimp [V,vsmul,dot,vsub]; ring
  have rhs (i : Fin (original M).val.B) : dot (V (s.q i)) (reaction s w i) =
      radialWeight s w i*dot n (s.q i)^2 := by
    rw [(radial_reaction M hB H i).1]
    dsimp [V,vsmul,dot]; ring
  simpa only [eqn,rhs] using work_formula s H V

private theorem zero_terms {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hp : ∀ i,0≤f i) (hz : ∑ i,f i=0) (j : ι) : f j=0 := by
  have h:=Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun i _ => hp i) (Finset.mem_univ j)
  rw [hz] at h
  exact le_antisymm h (hp j)

include hB H in
/-- The boundary loads strictly surround the origin. If all loaded pins
were in one closed semicircle, the second-moment identity would put every
positive rod on a line parallel to its diameter. The two original rods of
one loaded switch lie strictly on opposite sides of its radial line. -/
theorem no_closed_semicircle (n : Point) (hn : n≠(0,0)) :
    ∃ i, 0<radialWeight (scaled M) w i ∧ dot n ((scaled M).q i)<0 := by
  let s:=scaled M
  by_contra! h
  have na (i : Fin (original M).val.B) : 0≤radialWeight s w i := (radial_reaction M hB H i).2.1
  have prod (i : Fin (original M).val.B) : 0≤radialWeight s w i*dot n (s.q i) := by
    rcases (na i).eq_or_lt with hz|hp
    · rw [←hz,zero_mul]
    · exact mul_nonneg hp.le (h i hp)
  have annihilate:=zero_terms _ prod (radial_force_zero M hB H n)
  have sum : ∑ l,w l*dot n (vsub (tip s l) (s.c (site l)))^2=0 := by
    rw [directional_energy M hB H n]
    apply Finset.sum_eq_zero
    intro i _
    rw [pow_two,←mul_assoc,annihilate,zero_mul]
  have rods0:=zero_terms _ (fun l => mul_nonneg (H.nonnegative l) (sq_nonneg _)) sum
  obtain ⟨⟨j,k⟩,hj⟩:=H.positive_switch
  have hj' : 0<radialWeight s w j := (radial_reaction M hB H j).2.2.mpr
    (by cases k with
        | false => exact Or.inl hj
        | true => exact Or.inr hj)
  obtain ⟨_,_,side,_,hw,_⟩:=positive_end_sides M hB H j hj'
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

end
end DiskCovering.N30.Lower.B15.PositiveCells
