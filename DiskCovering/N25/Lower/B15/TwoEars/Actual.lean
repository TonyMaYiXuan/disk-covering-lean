module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.TwoEars.Geometry
public import DiskCovering.N25.Lower.B15.TwoEars.Block000
public import DiskCovering.N25.Lower.B15.TwoEars.Block001
public import DiskCovering.N25.Lower.B15.TwoEars.Block002
public import DiskCovering.N25.Lower.B15.TwoEars.Block003
public import DiskCovering.N25.Lower.B15.TwoEars.Block004
public import DiskCovering.N25.Lower.B15.TwoEars.Block005
public import DiskCovering.N25.Lower.B15.K8.Annulus.Ordered

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars
open DiskCovering.Geometry.Basic (cross dot sqNorm)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.N25.Lower.B15.OwnerChord (I V O Z R2 faceCap order)
open Classification.B14OrientedForm (eval)
open scoped BigOperators
noncomputable section

private theorem gate (d : I) (lo : 2≤d.val) (hi : d.val≤7) :
    ∃ (den : Nat) (q : Array Int), check d den q=true := by
  rcases d with ⟨d,hd⟩
  change 2≤d at lo
  change d≤7 at hi
  interval_cases d
  · exact ⟨_,_,Block000.row_checked 0⟩
  · exact ⟨_,_,Block001.row_checked 0⟩
  · exact ⟨_,_,Block002.row_checked 0⟩
  · exact ⟨_,_,Block003.row_checked 0⟩
  · exact ⟨_,_,Block004.row_checked 0⟩
  · exact ⟨_,_,Block005.row_checked 0⟩

theorem first_phase (z : I → Point) (g : I → ℝ) (unit : ∀i,sqNorm (z i)=1)
    (rot : ∀i,z (i+1)=rotatePoint (g i) (z i)) (gap : ∀i,0≤g i ∧ g i≤(DiskCovering.N25.Lower.Candidate.gapCap:ℝ))
    (i : I) : (firstArc.offset:ℝ) ≤ (firstArc.normalX:ℝ)*dot (z i) (z (i+1)) +
      (firstArc.normalY:ℝ)*cross (z i) (z (i+1)) := by
  have domain : |g i-(firstArc.midpoint:ℝ)|≤(firstArc.halfwidth:ℝ) := by
    have hh := gap i
    norm_num [firstArc,DiskCovering.N25.Lower.Candidate.gapCap] at hh ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have dots : dot (z i) (z (i+1))=Real.cos (2*Real.pi*g i) := by
    rw [rot]
    calc
      _ = Real.cos (2*Real.pi*g i)*sqNorm (z i) := by dsimp [dot,rotatePoint,sqNorm]; ring
      _ = _ := by rw [unit,mul_one]
  have turns : cross (z i) (z (i+1))=Real.sin (2*Real.pi*g i) := by
    rw [rot]
    calc
      _ = Real.sin (2*Real.pi*g i)*sqNorm (z i) := by dsimp [cross,rotatePoint,sqNorm]; ring
      _ = _ := by rw [unit,mul_one]
  rw [dots,turns]
  exact DiskCovering.Geometry.Circle.RationalArcSupport.sound firstArc circle_checks.1 _ domain

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)

theorem incompatible (a : Fin C.boundary.count) (d : I) (lo : 0<d.val) (hi : d.val≤7)
    (e₀ : Skip C hB a 0) (e₁ : Skip C hB a d) : False := by
  by_cases one : d=1
  · subst d
    exact adjacent C hB a e₀ e₁
  have index : 2≤d.val := by
    by_contra h
    exact one (Fin.ext (by change d.val=1; omega))
  obtain ⟨den,q,hq⟩ := gate d index hi
  let r := order C hB a
  let z := switched C hB a
  let o := owner C hB a
  let g := weight C hB a
  let p := DiskCovering.N25.Lower.B15.OwnerChord.placement z o
  have unit (i : I) : sqNorm (z i)=1 := C.boundary.switch_unit _
  have next (i : I) : r (i+1)=C.boundary.next (r i) := DiskCovering.N25.Lower.B15.OwnerChord.successor C hB a i
  have gap (i : I) : 0≤g i ∧ g i≤(DiskCovering.N25.Lower.Candidate.gapCap:ℝ) := by
    refine ⟨((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_pos C.boundary) _).le,?_⟩
    change (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) _ ≤ _
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (C.gap_lt_cap _).le
  have total : ∑ j,g j=1 := by
    change ∑ j,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (order C hB a j)=1
    rw [DiskCovering.N25.Lower.B15.OwnerChord.reindex]
    simp_rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (Equiv.sum_comp (Equiv.ofBijective C.boundary.next ⟨C.boundary.next_injective,
      Finite.surjective_of_injective C.boundary.next_injective⟩)
      (fun i => C.boundary.turns i.succ-C.boundary.turns i.castSucc)).trans C.boundary.turn_gap_sum
  have rot (i : I) : z (i+1)=rotatePoint (g i) (z i) := by
    change C.boundary.switch (r (i+1))=rotatePoint ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) _) (C.boundary.switch (r i))
    rw [next,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary),C.boundary.switch_eq_next_start (r i),rotatePoint_boundaryPoint]
    change boundaryPoint _ = boundaryPoint _
    congr 1
    ring
  have areaEq : eval p (DiskCovering.N25.Lower.B15.OwnerChord.cycle O) =
      DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) o := by
    simp only [DiskCovering.N25.Lower.B15.OwnerChord.cycle_eval,p,DiskCovering.N25.Lower.B15.OwnerChord.atO]
  apply excludes hq p
  · constructor
    · intro i
      simpa only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ,DiskCovering.N25.Lower.B15.OwnerChord.atO,z,o,switched,owner,disk,r] using
        (((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (r i)).1.trans (square C))
    · intro i
      simpa only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ,DiskCovering.N25.Lower.B15.OwnerChord.atO,z,o,switched,owner,disk,next,r,
        DiskCovering.N25.Lower.B15.OwnerChord.successor] using
        (((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (r i)).2.trans (square C))
    · simpa only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ] using unit
    · rw [areaEq]
      dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area,o,owner,disk]
      simp_rw [DiskCovering.N25.Lower.B15.OwnerChord.successor]
      rw [DiskCovering.N25.Lower.B15.OwnerChord.reindex C hB a (fun u =>
        cross (C.center (C.boundary.owner u)) (C.center (C.boundary.owner (C.boundary.next u))))]
      exact DiskCovering.N25.Lower.B15.OwnerChord.area_bound C hB
    · simpa only [p,DiskCovering.N25.Lower.B15.OwnerChord.atO,zero_add] using skip_bound C hB a e₀
    · simpa only [p,DiskCovering.N25.Lower.B15.OwnerChord.atO] using skip_bound C hB a e₁
    · rw [clipped,Classification.B14OrientedForm.eval_append,Classification.B14OrientedForm.eval_append,
        Classification.B14OrientedForm.eval_scale,Classification.B14OrientedForm.eval_scale,areaEq,
        triangle_eval,triangle_eval]
      simp only [p,DiskCovering.N25.Lower.B15.OwnerChord.atO,Rat.cast_neg,Rat.cast_one,neg_one_mul,zero_add]
      have bound := stripped C hB a lo hi e₀ e₁
      rw [area_face,area_face] at bound
      simpa only [sub_eq_add_neg,o,zero_add] using bound
    · intro i
      rw [onePhase_eval]
      simp only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ]
      linarith only [first_phase z g unit rot gap i]
    · intro i
      rw [DiskCovering.N25.Lower.B15.OwnerChord.phase_eval]
      simp only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ]
      linarith only [DiskCovering.N25.Lower.B15.OwnerChord.four_phase z g unit rot gap total circle_checks.2 i]
  · rw [DiskCovering.N25.Lower.B15.OwnerChord.objective_eval]
    simp only [p,DiskCovering.N25.Lower.B15.OwnerChord.atZ]
    let v := fun i => 2*Real.pi*g i
    have tv : ∑ i,v i=2*Real.pi := by simp only [v,←Finset.mul_sum,total,mul_one]
    have small (i : I) : 0≤v i ∧ v i≤121/250 := by
      have h := mul_le_mul_of_nonneg_left (gap i).2 (show 0≤2*Real.pi by positivity)
      dsimp only [v]
      constructor
      · exact mul_nonneg (by positivity) (gap i).1
      · norm_num [DiskCovering.N25.Lower.Candidate.gapCap] at h
        linarith [Real.pi_lt_d20]
    have term (i : I) : cross (z i) (z (i+1))/2+sqDist (z i) (z (i+1))/5 =
        Real.sin (v i)/2 + 4/5*(Real.sin (v i/2))^2 := by
      rw [rot]
      exact DiskCovering.N25.Lower.B15.OwnerChord.step_energy _ (unit i) _
    simp_rw [term]
    exact Classification.B14Budget.ring_energy_lower_fifteen rfl v small tv

private theorem marked_skip (x : Fin C.boundary.count) (mark : K8.Annulus.EightAnnulus.Ordered.Ear C x) :
    let u := (finRotate C.boundary.count).symm x
    VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner (order C hB u 2)) := by
  dsimp only
  let u := (finRotate C.boundary.count).symm x
  have xeq : C.boundary.next u=x := by
    rw [C.boundary_next_eq_rotate,Equiv.apply_symm_apply]
  have e₀ : order C hB u 0=u := by apply Fin.ext; simp [order]
  have e₁ : order C hB u 1=x := by
    rw [show (1:I)=0+1 from rfl,DiskCovering.N25.Lower.B15.OwnerChord.successor,e₀,xeq]
  have e₂ : order C hB u 2=C.boundary.next x := by
    rw [show (2:I)=1+1 from rfl,DiskCovering.N25.Lower.B15.OwnerChord.successor,e₁]
  change VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner (order C hB u 2))
  rwa [e₂]

private theorem pair (u v : Fin C.boundary.count)
    (left : VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner (order C hB u 2)))
    (right : VoronoiAdjacent C.center (C.boundary.owner v) (C.boundary.owner (order C hB v 2)))
    (lt : 0<(Fin.cast hB v-Fin.cast hB u).val) (le : (Fin.cast hB v-Fin.cast hB u).val≤7) : False := by
  let d : I := Fin.cast hB v-Fin.cast hB u
  have e₀ : order C hB u 0=u := by apply Fin.ext; simp [order]
  have e₁ : order C hB u d=v := by
    apply Fin.ext
    change (Fin.cast hB u+(Fin.cast hB v-Fin.cast hB u)).val=v.val
    rw [show Fin.cast hB u+(Fin.cast hB v-Fin.cast hB u)=Fin.cast hB v by abel]
    rfl
  have e₂ : order C hB u (d+2)=order C hB v 2 := by
    apply Fin.ext
    change (Fin.cast hB u+((Fin.cast hB v-Fin.cast hB u)+2)).val=(Fin.cast hB v+2).val
    congr 1
    abel
  apply incompatible C hB u d lt le
  · simpa only [Skip,disk,e₀,zero_add] using left
  · simpa only [Skip,disk,e₁,e₂] using right

include hB in
theorem unique {x y : Fin C.boundary.count} (hx : K8.Annulus.EightAnnulus.Ordered.Ear C x)
    (hy : K8.Annulus.EightAnnulus.Ordered.Ear C y) : x=y := by
  let u := (finRotate C.boundary.count).symm x
  let v := (finRotate C.boundary.count).symm y
  by_contra ne
  have uv : Fin.cast hB u ≠ Fin.cast hB v := by
    intro h
    exact ne ((finRotate C.boundary.count).symm.injective
      (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h)))
  have dichotomy : ∀ i j : I, i≠j → (0<(j-i).val ∧ (j-i).val≤7) ∨
      (0<(i-j).val ∧ (i-j).val≤7) := by decide +kernel
  rcases dichotomy _ _ uv with h|h
  · exact pair C hB u v (marked_skip C hB x hx) (marked_skip C hB y hy) h.1 h.2
  · exact pair C hB v u (marked_skip C hB y hy) (marked_skip C hB x hx) h.1 h.2

end
end DiskCovering.N25.Lower.B15.TwoEars
