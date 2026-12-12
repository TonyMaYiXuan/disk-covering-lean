module

public import DiskCovering.N24.Lower.Minimality.SupportPrices
public import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace DiskCovering.N24.Lower.B13.OuterEdges
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization Energy.Analytic.RadialStrictVoronoiCover DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Radial.BoundaryPathSpan Minimality.SupportPrices
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Original adjacency and both directed circular intervals bound the
cyclic index difference by one. The two selected arc endpoints may
straddle the seam of the actual owner labelling. -/
theorem adjacent (hR : R≤comparisonRadius) (hb : D.B=13) {i j : Fin D.B}
    (h : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    D.boundary.next i=j ∨ D.boundary.next j=i := by
  let walk : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) := .cons h .nil
  have H := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=10) (ℓ:=1) (θ:=Real.pi/3) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by positivity) (by linarith only [Real.pi_pos])
    (by rw [show Real.pi/3/2=Real.pi/6 by ring,Real.sin_pi_div_six]; norm_num [comparisonRadius,comparisonQ])
    (by norm_num [capQ]; linarith only [Real.pi_pos])
    (by change 10+2≤D.B; omega) (by change D.B≤2*10; omega) walk (by change (1 : ℕ) ≤ 1; exact le_rfl)
  have ine : i.val≠j.val := fun e=>h.1 (congrArg D.boundary.owner (Fin.ext e))
  have ih : i.val<13 := by simpa only [←hb] using i.isLt
  have jh : j.val<13 := by simpa only [←hb] using j.isLt
  change min ((i.val-j.val)+(j.val-i.val)) (D.B-((i.val-j.val)+(j.val-i.val)))≤D.B-10-2 at H
  let x := i.val
  let y := j.val
  change x ≠ y at ine
  change x < 13 at ih
  change y < 13 at jh
  change min (x - y + (y - x)) (D.B - (x - y + (y - x))) ≤ D.B - 10 - 2 at H
  rw [hb] at H
  by_cases m : (x + 1) % 13 = y
  · left
    apply Fin.ext
    change (x + 1) % D.B = y
    simpa only [hb] using m
  · have reverse : (y + 1) % 13 = x := by omega
    right
    apply Fin.ext
    change (y + 1) % D.B = x
    simpa only [hb] using reverse

/-- Two original owners adjoining a common site have distance at most two
in the original thirteen-owner cycle. Their two-edge path controls both
arcs, including paths with endpoints across the numbering seam. -/
theorem two_step_span (hR : R≤comparisonRadius) (hb : D.B=13)
    {v : Fin D.m} {i j : Fin D.B}
    (hi : VoronoiAdjacent D.center v (D.boundary.owner i))
    (hj : VoronoiAdjacent D.center v (D.boundary.owner j)) :
    cyclicSpan i j≤2 := by
  let walk : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons ((siteGraph D.center).adj_symm hi) (.cons hj .nil)
  have H := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=9) (ℓ:=2) (θ:=17/10) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by norm_num) (by linarith only [Real.pi_gt_three])
    (by
      have hsin := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤17/10/2)
      norm_num [comparisonRadius,comparisonQ] at hsin ⊢
      linarith only [hsin])
    (by norm_num [capQ]; linarith only [Real.pi_gt_three])
    (by change 9+2≤D.B; omega) (by change D.B≤2*9; omega) walk (by change (2 : ℕ) ≤ 2; exact le_rfl)
  change cyclicSpan i j≤D.B-9-2 at H
  exact H.trans (by omega)

/-- Four distinct owners cannot all be neighbors of one site, since the
square of the original thirteen-cycle has clique number three. -/
theorem owner_neighbors (hR : R≤comparisonRadius) (hb : D.B=13) (v : Fin D.m) :
    ((DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v) ∩ unitBoundaryCells D.center).card≤3 := by
  classical
  let S := Finset.univ.filter (fun i : Fin D.B => VoronoiAdjacent D.center v (D.boundary.owner i))
  have small : S.card≤3 := by
    by_contra! large
    let e := S.orderEmbOfFin (rfl : S.card=S.card)
    let t (i : Fin 4) : Fin S.card := ⟨i.val,by have := i.isLt; omega⟩
    let a (i : Fin 4) := e (t i)
    have mem (i : Fin 4) : VoronoiAdjacent D.center v (D.boundary.owner (a i)) :=
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl (t i))).2
    have order {i j : Fin 4} (h : i<j) : (a i).val<(a j).val := e.strictMono (show t i<t j from h)
    have bounds (i : Fin 4) : (a i).val<13 := lt_of_lt_of_eq (a i).isLt hb
    have near (i j : Fin 4) : min (((a i).val-(a j).val)+((a j).val-(a i).val))
        (13-(((a i).val-(a j).val)+((a j).val-(a i).val)))≤2 := by
      have H:=two_step_span D hR hb (mem i) (mem j)
      change min _ (D.B-_)≤2 at H
      simpa only [hb] using H
    have o₁:=order (by decide : (0:Fin 4)<1)
    have o₂:=order (by decide : (1:Fin 4)<2)
    have o₃:=order (by decide : (2:Fin 4)<3)
    have x₁:=near 0 1
    have x₂:=near 0 2
    have x₃:=near 0 3
    have x₄:=near 1 2
    have x₅:=near 1 3
    have x₆:=near 2 3
    have b:=bounds 3
    omega
  have sub : DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v ∩ unitBoundaryCells D.center ⊆
      S.image D.boundary.owner := by
    intro j hj
    obtain ⟨hi,ho⟩:=Finset.mem_inter.mp hj
    obtain ⟨i, rfl⟩:= (D.owner_iff j).mp ho
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hi⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans small)

private theorem face_adj (f : VoronoiFace D.center) {i j : Fin D.B} (ij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j) :=
  ⟨D.owner_injective.ne ij,D.witness f,D.witness_nearest f hi,D.witness_nearest f hj⟩

/-- Each genuine face has at least one nonowner. In particular original
outside triangles with three owners cannot appear in the B13 domain. -/
theorem face_has_nonowner (hR : R≤comparisonRadius) (hb : D.B=13) (f : VoronoiFace D.center) :
    ∃ i∈f.val, i∉unitBoundaryCells D.center := by
  classical
  by_contra! all
  obtain ⟨a,ha⟩ := (D.owner_iff (f.labels 0)).mp (all _ (f.labels_mem 0))
  obtain ⟨b,hb'⟩ := (D.owner_iff (f.labels 1)).mp (all _ (f.labels_mem 1))
  obtain ⟨c,hc⟩ := (D.owner_iff (f.labels 2)).mp (all _ (f.labels_mem 2))
  have ab : a≠b := fun z => (f.labels.injective.ne (by decide : (0:Fin 3)≠1))
    (ha.symm.trans ((congrArg D.boundary.owner z).trans hb'))
  have ac : a≠c := fun z => (f.labels.injective.ne (by decide : (0:Fin 3)≠2))
    (ha.symm.trans ((congrArg D.boundary.owner z).trans hc))
  have bc : b≠c := fun z => (f.labels.injective.ne (by decide : (1:Fin 3)≠2))
    (hb'.symm.trans ((congrArg D.boundary.owner z).trans hc))
  have ina : D.boundary.owner a∈f.val := by rw [ha]; exact f.labels_mem 0
  have inb : D.boundary.owner b∈f.val := by rw [hb']; exact f.labels_mem 1
  have inc : D.boundary.owner c∈f.val := by rw [hc]; exact f.labels_mem 2
  have step {u v : Fin D.B} (ne : u≠v) (hu : D.boundary.owner u∈f.val) (hv : D.boundary.owner v∈f.val) :
      (u.val+1)%13=v.val ∨ (v.val+1)%13=u.val := by
    rcases adjacent D hR hb (face_adj D f ne hu hv) with e|e
    · left; rw [←hb]; exact congrArg Fin.val e
    · right; rw [←hb]; exact congrArg Fin.val e
  have AB := step ab ina inb
  have AC := step ac ina inc
  have BC := step bc inb inc
  have A : a.val<13 := hb ▸ a.isLt
  have B : b.val<13 := hb ▸ b.isLt
  have C : c.val<13 := hb ▸ c.isLt
  have dAB : a.val≠b.val := fun h=>ab (Fin.ext h)
  have dAC : a.val≠c.val := fun h=>ac (Fin.ext h)
  have dBC : b.val≠c.val := fun h=>bc (Fin.ext h)
  omega

end
end DiskCovering.N24.Lower.B13.OuterEdges
