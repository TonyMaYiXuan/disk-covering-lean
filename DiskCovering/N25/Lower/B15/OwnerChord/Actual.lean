module

public import DiskCovering.N25.Lower.B15.OwnerChord.Circle
public import DiskCovering.N25.Lower.Classification.B14Exclusion
public import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors

@[expose] public section

namespace DiskCovering.N25.Lower.B15.OwnerChord
open Root (radius_lt_quarter radius_lt_upper)
open DiskCovering.Geometry.Basic (cross length_nonneg length_sq sqNorm vsub)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def placement (z o : I → Point) (v : V) : Point :=
  if h : v.val<15 then z ⟨v.val,h⟩ else o ⟨v.val-15,by have := v.isLt; omega⟩

@[simp] theorem atZ (z o : I → Point) (i : I) : placement z o (Z i) = z i := by
  simp [placement,Z,i.isLt]

@[simp] theorem atO (z o : I → Point) (i : I) : placement z o (O i) = o i := by
  simp [placement,O,show ¬15+i.val<15 by omega]

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)

def order (a : Fin C.boundary.count) (j : I) : Fin C.boundary.count := Fin.cast hB.symm (Fin.cast hB a+j)

theorem successor (a : Fin C.boundary.count) (j : I) :
    order C hB a (j+1)=C.boundary.next (order C hB a j) := by
  apply Fin.ext
  have h : a.val < 15 := hB ▸ a.isLt
  have := j.isLt
  simp only [order,Fin.val_cast,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,hB,Fin.val_add]
  omega

theorem reindex (a : Fin C.boundary.count) (f : Fin C.boundary.count → ℝ) :
    ∑ j : I, f (order C hB a j) = ∑ j,f j := by
  have one : Function.Injective (order C hB a) := by
    intro i j he
    have h := congrArg Fin.val he
    exact add_left_cancel (Fin.ext h : Fin.cast hB a+i = Fin.cast hB a+j)
  have onto : Function.Surjective (order C hB a) := by
    intro x
    refine ⟨Fin.cast hB x-Fin.cast hB a,?_⟩
    apply Fin.ext
    change (Fin.cast hB a+(Fin.cast hB x-Fin.cast hB a)).val=x.val
    rw [show Fin.cast hB a+(Fin.cast hB x-Fin.cast hB a)=Fin.cast hB x by abel]
    rfl
  exact Equiv.sum_comp (Equiv.ofBijective _ ⟨one,onto⟩) f

include hB in
theorem area_bound : DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next (fun i => C.center (C.boundary.owner i)) ≤
    33*(faceCap:ℝ) := by
  have hr : ρ<1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  have count := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count C.boundary C.normalizedCover hr
  have total : 2*C.m≤50 := by have := C.within_budget; omega
  have faces : ((voronoiFaces C.center).card : ℝ)≤33 := by
    exact_mod_cast (show (voronoiFaces C.center).card≤33 by omega)
  have rr : ρ≤239147/1000000 :=
    C.radius_lt.le.trans (radius_lt_upper.le.trans (by norm_num))
  have sq : ρ^2≤(R2:ℝ) := by
    calc ρ^2≤(239147/1000000:ℝ)^2 := by simpa only [pow_two] using mul_self_le_mul_self C.cover.1 rr
         _ = _ := by norm_num [R2,Classification.B14Budget.radiusSq]
  have hs : Real.sqrt 3≤17321/10000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have cap : 3*Real.sqrt 3/4*ρ^2≤(faceCap:ℝ) := by
    calc
      _ ≤ (3*(17321/10000)/4 : ℝ)*(R2:ℝ) := by gcongr
      _ = _ := by norm_num [faceCap,Classification.B14Budget.faceCap]
  exact (Classification.B14Exclusion.owner_area_upper C).trans (mul_le_mul faces cap (by positivity) (by norm_num))

theorem cannot_three (a : Fin C.boundary.count)
    (edge : VoronoiAdjacent C.center (C.boundary.owner a) (C.boundary.owner (order C hB a 3))) : False := by
  let r := order C hB a
  let z := fun i : I => C.boundary.switch (r i)
  let o := fun i : I => C.center (C.boundary.owner (r i))
  let g := fun i : I => (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (r i)
  have unit (i : I) : sqNorm (z i)=1 := C.boundary.switch_unit _
  have next (i : I) : r (i+1)=C.boundary.next (r i) := successor C hB a i
  have gap (i : I) : 0≤g i ∧ g i≤(DiskCovering.N25.Lower.Candidate.gapCap:ℝ) := by
    refine ⟨((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_pos C.boundary) _).le,?_⟩
    change (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) _ ≤ _
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (C.gap_lt_cap _).le
  have total : ∑ j,g j=1 := by
    change ∑ j,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (order C hB a j)=1
    rw [reindex]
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
  let prices := Block000.checkedBlock.get 0
  have ok : check prices=true := Block000.row_checked 0
  have arcOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have rr : ρ≤239147/1000000 :=
    C.radius_lt.le.trans (radius_lt_upper.le.trans (by norm_num))
  have sq : ρ^2≤(R2:ℝ) := by
    calc ρ^2≤(239147/1000000:ℝ)^2 := by simpa only [pow_two] using mul_self_le_mul_self C.cover.1 rr
         _ = _ := by norm_num [R2,Classification.B14Budget.radiusSq]
  have ac : DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) o ≤ 33*(faceCap:ℝ) := by
    dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area,o]
    simp_rw [next]
    rw [reindex C hB a (fun k => cross (C.center (C.boundary.owner k)) (C.center (C.boundary.owner (C.boundary.next k))))]
    exact area_bound C hB
  have chord : sqDist (o 0) (o 3)≤4*(R2:ℝ) := by
    have first : r 0=a := by apply Fin.ext; simp [r,order]
    have dist := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover edge
    have ds := mul_self_le_mul_self (length_nonneg _) dist
    have ls := length_sq (vsub (C.center (C.boundary.owner a)) (o 3))
    change sqDist (C.center (C.boundary.owner (r 0))) (o 3)≤_
    rw [first]
    dsimp only [o] at ls ⊢
    change sqNorm (vsub (C.center (C.boundary.owner a)) (C.center (C.boundary.owner (order C hB a 3)))) ≤
      4 * (R2 : ℝ)
    nlinarith only [ds,ls,sq]
  apply excludes ok (placement z o)
  · constructor
    · intro i
      simpa only [atZ,atO] using (((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (r i)).1.trans sq)
    · intro i
      simpa only [atZ,atO,o,z,next] using (((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (r i)).2.trans sq)
    · simpa only [atZ] using unit
    · simpa only [atO] using ac
    · simpa only [atO] using chord
    · intro i
      simpa only [atZ] using four_phase z g unit rot gap total arcOK i
  · simpa only [atZ] using winding_floor z g unit rot gap total

include hB in
theorem span_two {a b : Fin C.boundary.count}
    (edge : VoronoiAdjacent C.center (C.boundary.owner a) (C.boundary.owner b)) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b ≤ 2 := by
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk (C.boundary.owner a) (C.boundary.owner b) :=
    .cons edge .nil
  have hs := Classification.BoundaryArcBounds.short_owner_span C 1 10
    (by norm_num [Classification.AngularCaps.cap,DiskCovering.N25.Lower.Candidate.gapCap]) (by omega) (by omega) p (by exact le_rfl)
  by_contra impossible
  have ha : a.val < 15 := hB ▸ a.isLt
  have hb : b.val < 15 := hB ▸ b.isLt
  simp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,hB] at hs impossible
  have order_cases : b=order C hB a 3 ∨ a=order C hB b 3 := by
    by_cases h : b.val=(a.val+3)%15
    · left; exact Fin.ext h
    · right; apply Fin.ext; change a.val=(b.val+3)%15; omega
  rcases order_cases with h | h
  · apply cannot_three C hB a
    simpa only [←h] using edge
  · apply cannot_three C hB b
    simpa only [←h] using edge.symm

end
end DiskCovering.N25.Lower.B15.OwnerChord
