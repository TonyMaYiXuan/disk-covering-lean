module

public import DiskCovering.N24.Lower.B15.Circle.SixBlockData
public import DiskCovering.N24.Lower.B15.ZeroFans
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixBlock
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.N24.Lower.B15.ZeroFans DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.SignedAngle Radial.SevenGapData DiskCovering.N24.Lower.B15.Circle.SixBlockData
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

private theorem positive : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
abbrev nextSite {R : ℝ} {D : RadialStrictVoronoiCover 24 R} (C : CentralGeometry D) := finRotate C.rim.size
def edge (i : Fin C.rim.size) := turn (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (nextSite C i))

def last {R : ℝ} {D : RadialStrictVoronoiCover 24 R} (C : CentralGeometry D) (i : Fin C.rim.size) (two : Bool) := if two then nextSite C (nextSite C i) else nextSite C i
def amount (i : Fin C.rim.size) (two : Bool) := edge D C i+(if two then edge D C (nextSite C i) else 0)
def radiusFactor (two : Bool) : ℚ := if two then 2 else 1
def shortCap (two : Bool) : ℚ := if two then 557/2500 else 1721/10000

structure Anchor (i : Fin C.rim.size) (two : Bool) where
  center : Point
  radial : comparisonRadius*(radialT comparisonRadius ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i))-(2-(radiusFactor two:ℝ)))≤length center
  pin_left : sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) center≤((radiusFactor two:ℝ)*comparisonRadius)^2
  pin_right : sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two)) center≤((radiusFactor two:ℝ)*comparisonRadius)^2
  signed : amount D C i two=turn (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two))

theorem original (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) (two : Bool)
    (same : two=true → guard D C i=guard D C (nextSite C i)) : Nonempty (Anchor D C i two) := by
  let o:=D.center (D.boundary.owner (guard D C i))
  let a:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i)
  let x:=DiskCovering.N24.Lower.B15.Radial.shell D C.rim
  let w:=DiskCovering.N24.Lower.B15.Radial.witness D C.rim
  let u:=comparisonRadius
  have up : 0<u := positive
  have rods (s) := DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim s
  have sq:=pow_le_pow_left₀ D.radius_nonneg hu 2
  have oid : o=D.center (C.rim.support i) := congrArg D.center (guard_label D C i)
  have wo : sqDist (w i) o≤u^2 := by rw [oid];exact (rods i).2.2.trans sq
  obtain ⟨pl,mn⟩:=boundary_arc_endpoint_bounds D.boundary (covers_mono_radius D.covering hu) (guard D C i)
  have midpoint : sqNorm (arcMidpoint D.boundary (guard D C i))=1 := boundaryPoint_sqNorm _
  cases two with
  | false =>
    refine ⟨⟨w i,?_,?_,?_,?_⟩⟩
    · have lower := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.witness_lower midpoint up pl mn wo
      change u * (radialT u a - 1) ≤ length (w i) at lower
      simp only [radiusFactor, Bool.false_eq_true, ite_false, Rat.cast_one,
        show (2 - (1 : ℝ)) = 1 by norm_num]
      exact lower
    · simpa [radiusFactor,sqDist_swap] using (rods i).1.trans sq
    · simpa [last,radiusFactor,sqDist_swap] using (rods i).2.1.trans sq
    · simp [amount,last,edge]
  | true =>
    have sid : C.rim.support (nextSite C i)=C.rim.support i := by
      rw [←guard_label D C (nextSite C i),←guard_label D C i,same rfl]
    have ownerLower : u*radialT u a≤length o := by
      have l:=arc_center_norm midpoint pl mn
      change outerRadius u a≤length o at l
      simpa only [radialT,mul_div_cancel₀ _ up.ne'] using l
    have lens (s) (so : C.rim.support s=C.rim.support i) :
        sqDist (x s) o≤(2*u)^2 ∧ sqDist (x (nextSite C s)) o≤(2*u)^2 := by
      have wo' : sqDist (w s) o≤u^2 := by rw [oid,←so];exact (rods s).2.2.trans sq
      have bound {p : Point} (h : sqDist (w s) p≤u^2) : sqDist p o≤(2*u)^2 := by
        have h1:=edgeLength_le_of_common_disk up.le h wo'
        have h2:=pow_le_pow_left₀ (length_nonneg _) h1 2
        change length (vsub p o) ^ 2 ≤ (2*u)^2 at h2
        rw [length_sq] at h2
        change sqNorm (vsub p o) ≤ (2*u)^2
        exact h2
      exact ⟨bound ((rods s).1.trans sq),bound ((rods s).2.1.trans sq)⟩
    have l0:=lens i rfl
    have l1:=lens (nextSite C i) sid
    have far : 2*u<length o := by
      have ofar:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (C.rim.support_outer i)
      rw [oid]
      change D.rho≤u at hu
      have uq : u<1/4 := comparison_lt_quarter
      linarith only [ofar,hu,uq]
    have half {p : Point} (h : sqDist p o≤(2*u)^2) :=
      DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk (by linarith : 0≤2*u) far h
    refine ⟨⟨o,?_,?_,?_,?_⟩⟩
    · simpa only [radiusFactor,ite_true,Rat.cast_ofNat,sub_self,sub_zero] using ownerLower
    · simpa [radiusFactor] using l0.1
    · simpa [last,radiusFactor] using l1.2
    · exact turn_add_of_halfPlane (half l0.1) (half l0.2) (half l1.2)

theorem price (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) (two : Bool)
    (A : Anchor D C i two) (k : Fin 5) :
    amount D C i two+(lineF k).price*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i)≤
      (if two then ((lineG k).intercept:ℝ) else ((lineF k).intercept:ℝ)) := by
  let a:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i)
  let u:=comparisonRadius
  let t:=radialT u a
  have up : 0<u := positive
  have dom:=DiskCovering.N24.Lower.B15.Radial.arc_domain D hu (guard D C i)
  have hT : 2<t := (DiskCovering.Energy.SupportCapacity.ThirdRadius.radial_bounds up (by norm_num [u,comparisonRadius,comparisonQ] : u<1/3) dom).2.2.2.2
  obtain ⟨f,g,kf,kg,pg,_⟩:=checked k
  cases two with
  | false =>
    have turn0:=DiskCovering.N24.Lower.B15.Radial.face_turn_bound D C.rim hu i
    have pay:=DiskCovering.Energy.SupportCapacity.TangentCertificate.sound_third f (by norm_num [r]) (Or.inl kf) DiskCovering.N24.Lower.B15.Radial.arc_cap dom
    rw [show (lineF k).kind=.F from kf] at pay
    change F u a≤_ at pay
    change edge D C i≤F u a at turn0
    simp only [amount,Bool.false_eq_true,ite_false,add_zero]
    linarith
  | true =>
    have pay:=DiskCovering.Energy.SupportCapacity.TangentCertificate.sound_third g (by norm_num [r]) (Or.inr (Or.inl kg)) DiskCovering.N24.Lower.B15.Radial.arc_cap dom
    rw [kg,pg] at pay
    change G u a≤_ at pay
    have rad : u*t≤length A.center := by simpa [radiusFactor,t,a,u] using A.radial
    have hn : 2*u<length A.center := by nlinarith only [rad,mul_pos up (sub_pos.mpr hT)]
    have p : sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) A.center≤(2*u)^2 := by simpa [radiusFactor] using A.pin_left
    have q : sqDist (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i true)) A.center≤(2*u)^2 := by simpa [radiusFactor] using A.pin_right
    have v:=DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle (by linarith : 0≤2*u) hn p q
    have ratio : (2*u)/length A.center≤2/t := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith only [rad]
    have bound : amount D C i true≤G u a := by
      rw [A.signed]
      apply (le_abs_self _).trans
      rw [abs_turn]
      simp only [G, basicCapacity, profile, DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span, Nat.cast_zero,
        Nat.cast_ofNat, sub_zero]
      change _ / (2 * Real.pi) ≤ Real.arcsin (2 / t) / Real.pi
      apply (div_le_iff₀ (by positivity)).mpr
      rw [show Real.arcsin (2/t)/Real.pi*(2*Real.pi)=2*Real.arcsin (2/t) by field_simp [Real.pi_ne_zero]]
      linarith only [v,Real.arcsin_le_arcsin ratio]
    simp only [ite_true]
    linarith

theorem short_price (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) (two : Bool)
    (A : Anchor D C i two) (short : length (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i)≤(8/5)*comparisonRadius ∨
      length (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two))≤(8/5)*comparisonRadius) :
    amount D C i two+(67/100)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i)≤(shortCap two:ℝ) := by
  let a:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (guard D C i)
  have pos : 0<a := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _
  have upper : a≤(cap:ℝ) := (DiskCovering.N24.Lower.B15.Radial.arc_domain D hu _).2.trans DiskCovering.N24.Lower.B15.Radial.arc_cap
  have fetch : ∃ lo d,DiskCovering.N24.Lower.B15.Circle.SixBlockCell.check (radiusFactor two) (shortCap two) lo d=true ∧
      (lo:ℝ)≤a ∧ a≤(d.hi:ℝ) := by
    cases two
    · exact DiskCovering.N24.Lower.B15.Circle.SixBlockCell.locate domain1 (by simpa only [Rat.cast_zero] using pos) upper
    · exact DiskCovering.N24.Lower.B15.Circle.SixBlockCell.locate domain2 (by simpa only [Rat.cast_zero] using pos) upper
  obtain ⟨lo,d,ck,l,h⟩:=fetch
  have hp : 0<radiusFactor two := by cases two <;> norm_num [radiusFactor]
  have cost : viewShare (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two))+(67/100)*a≤(shortCap two:ℝ) := by
    rcases short with sh|sh
    · exact DiskCovering.N24.Lower.B15.Circle.SixBlockCell.angle_sound hp ck ⟨l,h⟩ A.radial A.pin_left A.pin_right sh
    · have t:=DiskCovering.N24.Lower.B15.Circle.SixBlockCell.angle_sound hp ck ⟨l,h⟩ A.radial A.pin_right A.pin_left sh
      simpa only [viewShare,DiskCovering.Geometry.Basic.VectorAngle.angle_symm (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two)) (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i)] using t
  have sg:=le_abs_self (amount D C i two)
  rw [A.signed, abs_turn, ←A.signed] at sg
  change amount D C i two ≤ viewShare (DiskCovering.N24.Lower.B15.Radial.shell D C.rim i)
    (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C i two)) at sg
  exact (add_le_add sg (le_rfl : (67 / 100) * a ≤ (67 / 100) * a)).trans cost

end
end DiskCovering.N24.Lower.B15.Circle.SixBlock

