module

public import DiskCovering.N26.Lower.B16.K9.Linked.Segments

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (s9 : A.rim.size=9) (hb : D.B=16) (cap : R≤workingUpper)

theorem owner_label {w : List Nat} {full} (geo : Window A s9 hb w full) (i : Shell) :
    pinMap A s9 hb (at16 (mark w (i.val+1)))=owner A s9 i := by
  have p := geo.2.2.1 (⟨i.val+1,by omega⟩:Fin 10)
  have next : at9 (i.val+1)=finRotate 9 i := Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have turn : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i
  change position A s9 hb (at9 (i.val+1))=at16 (mark w (i.val+1)) at p
  rw [←p,next,position,Equiv.apply_symm_apply]
  change A.supportOwner ((finRotate A.rim.size).symm (Fin.cast s9.symm (finRotate 9 i)))=_
  rw [turn,Equiv.symm_apply_apply]
  rfl

include cap in
private theorem witness_center (i : Shell) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.boundary.owner (owner A s9 i))) (face A s9 i).witness|≤
      Energy.SupportCapacity.D workingUpper (share A s9 i)/2 := by
  let o := owner A s9 i
  let u := workingUpper
  let t := radialT u (share A s9 i)
  have cov := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)
  have arc := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half cov o
  have ends := boundary_arc_endpoint_bounds D.boundary cov o
  have bound := arc_center_norm (boundaryPoint_sqNorm _) ends.1 ends.2
  have pos : 0<u := workingUpper_pos
  have domain := (basic_profile_domain .D pos boundU arc).2
  have one : 1<t := by simpa [t,share,o,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span] using domain
  have floor : u*t≤length (D.center (D.boundary.owner o)) := by
    rw [show u*t=Energy.SupportCapacity.outerRadius u (share A s9 i) by
      dsimp [t,radialT];field_simp [pos.ne']]
    exact bound
  have dist := D.witness_rods (face A s9 i) (owner_in A s9 i)
  have boundSq : sqDist (D.center (D.boundary.owner o)) (face A s9 i).witness≤u^2 := by
    rw [sqDist_swap]
    exact dist.trans (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.le.trans cap) 2)
  have price := disk_center_view_bound pos.le (show u<u*t by nlinarith only [mul_lt_mul_of_pos_left one pos])
    floor boundSq
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  change viewShare _ _≤_
  have ratio : u/(u*t)=1/t := by field_simp [pos.ne',show t≠0 by linarith]
  rw [ratio] at price
  simpa [basicCapacity,profile,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,t,u,div_div,mul_comm] using price

include cap in
theorem midpoint_row {w : List Nat} {full} (geo : Window A s9 hb w full) (i : Shell) :
    let e := mark w (i.val+1)
    let a := alpha A s9 hb e
    let b := alpha A s9 hb (e+1)
    |witnessPhase A s9 hb w i.val-(a+b)/2|≤
      (Classification.SupportTangents.arcCap-arc A s9 hb (at16 e))/2+
      Energy.SupportCapacity.D workingUpper (arc A s9 hb (at16 e))/2 := by
  let e := mark w (i.val+1)
  let a := alpha A s9 hb e
  let b := alpha A s9 hb (e+1)
  let x := arc A s9 hb (at16 e)
  let o := owner A s9 i
  let c := D.center (D.boundary.owner o)
  let sitePhase := localPhase c a
  let wPhase := witnessPhase A s9 hb w i.val
  have real := owner_label A s9 hb geo i
  have xs : x=share A s9 i := by simp [x,e,arc,share,real]
  have advance : b=a+x := by simp [a,b,x,alpha,Finset.sum_range_succ,add_assoc]
  have capX := (actual_arcs A s9 hb cap).1 (at16 e)
  change 0≤x ∧ x≤(Classification.SupportTangents.arcCap:ℝ) at capX
  have cell (v : Nat) (id : leftPin v=leftPin e ∨ leftPin v=at16 e) :
      length (vsub c (boundaryPoint (alpha A s9 hb v)))≤workingUpper := by
    have f := D.boundary.switch_cells (pinMap A s9 hb (leftPin v))
    have member : VoronoiCell D.center (D.boundary.owner o) (actualPin A s9 hb (leftPin v)) := by
      rcases id with l|r
      · have key : D.boundary.next (pinMap A s9 hb (leftPin v))=o := by
          rw [←pinMap_forward,l,leftPin,Equiv.apply_symm_apply,real]
        simpa only [key,actualPin] using f.2
      · have selected : pinMap A s9 hb (leftPin v)=o := (congrArg (pinMap A s9 hb) r).trans real
        simpa only [actualPin,selected] using f.1
    rw [←exact_anchors,length_vsub_swap]
    have dist : sqNorm (vsub (actualPin A s9 hb (leftPin v)) c)≤D.rho^2 :=
      cell_distance_le D.covering member
    exact (length_le_of_sq_le D.radius_nonneg dist).trans (D.rho_lt.le.trans cap)
  have d₁ := cell e (Or.inl rfl)
  have next : leftPin (e+1)=at16 e := by
    apply (finRotate 16).injective
    rw [leftPin,Equiv.apply_symm_apply]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (e+1)%16=((e%16)+1)%16
    rw [Nat.mod_add_mod]
  have d₂ := cell (e+1) (Or.inr next)
  have gen {v : ℝ} (d : length (vsub c (boundaryPoint v))≤workingUpper) :
      represents c (localPhase c v) ∧ 0<length c ∧ |localPhase c v-v|≤(Classification.SupportTangents.arcCap:ℝ)/2 := by
    have h := local_near workingUpper_pos.le (by norm_num [workingUpper]) d
    refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
    have raw := Classification.SupportTangents.max_arc_le
    change Real.arcsin workingUpper/Real.pi≤_ at raw
    rw [show Real.arcsin workingUpper/(2*Real.pi)=Real.arcsin workingUpper/Real.pi/2 by ring]
    linarith
  have l := gen d₁
  have r := gen d₂
  have cent : |sitePhase-b|≤(Classification.SupportTangents.arcCap:ℝ)/2 := by
    have near : |sitePhase-b|≤(Classification.SupportTangents.arcCap:ℝ)/2+x := by
      rw [advance]
      have ab : |a-(a+x)|=x := by rw [show a-(a+x)= -x by ring,abs_neg,abs_of_nonneg capX.1]
      exact (abs_sub_le _ a _).trans (add_le_add l.2.2 ab.le)
    apply transfer_window l.2.1 l.1 r.1 near r.2.2
    have small : 2*(Classification.SupportTangents.arcCap:ℝ)<1 := by norm_num [Classification.SupportTangents.arcCap]
    linarith only [capX.2,small]
  have wr := witness_rows A s9 hb cap geo i
  have close := witness_center A s9 cap i
  have dT := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.real_line A s9 cap i .D 0
  have max : Energy.SupportCapacity.D workingUpper (share A s9 i)≤(49609:ℝ)/500000 := by
    simpa [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.lineFor,Classification.SupportTangents.linesD] using dT
  have eq : DiskCovering.Geometry.Basic.SignedAngle.turn c (face A s9 i).witness=wPhase-sitePhase := by
    apply signed_difference l.2.1 wr.2.1 l.1 wr.1
    have hv : |a-wPhase|≤(wc:ℝ) := by simpa only [abs_sub_comm a wPhase] using wr.2.2.1
    have hh := (abs_sub_le sitePhase a wPhase).trans (add_le_add l.2.2 hv)
    norm_num [Classification.SupportTangents.arcCap,wc] at hh
    linarith
  have centerArc : |sitePhase-(a+b)/2|≤((Classification.SupportTangents.arcCap:ℝ)-x)/2 := by
    have p := abs_le.mp l.2.2
    have q := abs_le.mp cent
    apply abs_le.mpr
    change -((Classification.SupportTangents.arcCap:ℝ)/2)≤sitePhase-a ∧
      sitePhase-a≤(Classification.SupportTangents.arcCap:ℝ)/2 at p
    constructor <;> linarith only [p.1,p.2,q.1,q.2,advance]
  rw [eq,←xs] at close
  change |wPhase-(a+b)/2|≤((Classification.SupportTangents.arcCap:ℝ)-x)/2+
    Energy.SupportCapacity.D workingUpper x/2
  exact (abs_sub_le wPhase sitePhase ((a+b)/2)).trans (by linarith only [centerArc,close])

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
