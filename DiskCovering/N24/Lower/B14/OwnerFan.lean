module

public import DiskCovering.N24.Lower.B14.M23Close
public import DiskCovering.N24.Lower.B13.OuterEdges
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
meta import DiskCovering.N24.Lower.B14.M23Close
meta import DiskCovering.N24.Lower.B13.OuterEdges
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow

@[expose] public section

namespace DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Radial.BoundaryPathSpan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open Minimality.SupportPrices Minimality.TangentData.SupportPrices DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

theorem actual_layers (hR : R≤comparisonRadius) (hb : D.B=14) :
    ∃ C : CentralGeometry D, D.m=24 ∧
      ((C.rim.size=8 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=1 ∧ (outerNonowners C).card=1) ∨
       (C.rim.size=8 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=2 ∧ (outerNonowners C).card=0) ∨
       (C.rim.size=9 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=1 ∧ (outerNonowners C).card=0)) := by
  obtain ⟨C,h⟩ := four_actual_layers D hb (D.rho_lt.le.trans hR)
  have hm := twenty_four_le D hR hb
  have maxm := D.within_budget
  dsimp only at h
  exact ⟨C,by omega⟩

private theorem possible_supports (k g : ℕ) (h : (k=8 ∧ 0<g ∧ g<7) ∨ (k=9 ∧ 0<g ∧ g<6)) :
    ∃ i : Fin 68,(capacityRow i).B=14 ∧ (capacityRow i).shells=k ∧ (capacityRow i).groups=g := by
  have table : ∀ u : Fin 10,∀ v : Fin 7,
      ((u.val=8 ∧ 0<v.val ∧ v.val<7) ∨ (u.val=9 ∧ 0<v.val ∧ v.val<6)) →
      ∃ i : Fin 68,(capacityRow i).B=14 ∧ (capacityRow i).shells=u.val ∧ (capacityRow i).groups=v.val := by
    native_decide
  exact table ⟨k,by omega⟩ ⟨g,by omega⟩ h

/-- Count distinct actual owners of the outside faces, with repetitions in
arbitrary positions of the word. -/
theorem support_count (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D) :
    (C.rim.size=8 → 7≤(DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card) ∧
    (C.rim.size=9 → 6≤(DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card) := by
  have hpos : 0<(DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card := by
    let i : Fin C.rim.size := ⟨0,by have := C.rim.size_ge_three; omega⟩
    exact Finset.card_pos.mpr ⟨DiskCovering.N24.Lower.B14.SupportCircle.owner D C.rim i,
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  constructor <;> intro hk <;> by_contra! h
  all_goals
    obtain ⟨i,ib,ik,ig⟩ := possible_supports C.rim.size (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card (by omega)
    exact Minimality.OriginalCapacity.excludes D C.rim (D.rho_lt.le.trans hR)
      (C.winding (D.rho_lt.le.trans hR)) i (ib.trans hb.symm) ik ig

theorem edge_span (hR : R≤comparisonRadius) (hb : D.B=14) {i j : Fin D.B}
    (e : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    cyclicSpan i j≤2 := by
  let w : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) := .cons e .nil
  have h := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=10) (ℓ:=1) (θ:=Real.pi/3) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by positivity) (by linarith only [Real.pi_pos])
    (by rw [show Real.pi/3/2=Real.pi/6 by ring,Real.sin_pi_div_six]; norm_num [comparisonRadius,comparisonQ])
    (by norm_num [capQ]; linarith only [Real.pi_pos])
    (by change 10+2≤D.B; omega) (by change D.B≤2*10; omega) w (show w.length ≤ 1 from Nat.le_refl 1)
  change cyclicSpan i j≤D.B-10-2 at h
  exact h.trans (by omega)

theorem two_edge_span (hR : R≤comparisonRadius) (hb : D.B=14) {v : Fin D.m} {i j : Fin D.B}
    (hi : VoronoiAdjacent D.center v (D.boundary.owner i))
    (hj : VoronoiAdjacent D.center v (D.boundary.owner j)) : cyclicSpan i j≤3 := by
  let w : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons ((siteGraph D.center).adj_symm hi) (.cons hj .nil)
  have h := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=9) (ℓ:=2) (θ:=17/10) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by norm_num) (by linarith only [Real.pi_gt_three])
    (by have hsin := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤17/10/2)
        norm_num [comparisonRadius,comparisonQ] at hsin ⊢
        linarith only [hsin])
    (by norm_num [capQ]; linarith only [Real.pi_gt_three])
    (by change 9+2≤D.B; omega) (by change D.B≤2*9; omega) w (show w.length ≤ 2 from Nat.le_refl 2)
  change cyclicSpan i j≤D.B-9-2 at h
  exact h.trans (by omega)

private theorem window_check : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check 14 3=true := by decide +kernel

/-- The entire set of owners adjacent to one original site fits in one
four-position window. The placement is simultaneous even across the seam. -/
theorem all_neighbors_window (hR : R≤comparisonRadius) (hb : D.B=14) (v : Fin D.m) :
    ∃ b : Fin D.B, ∀ i, VoronoiAdjacent D.center v (D.boundary.owner i) →
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward b i≤3 := by
  let S := Finset.univ.filter (fun i : Fin D.B => VoronoiAdjacent D.center v (D.boundary.owner i))
  have hc : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check D.B 3=true := by rw [hb]; exact window_check
  obtain ⟨b,h⟩ := DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.common_window hc D.boundary.count_pos S (by
    intro i hi j hj
    exact two_edge_span D hR hb (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  exact ⟨b,fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

def star (C : CentralGeometry D) (s : Fin C.rim.size) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner D.normalizedCover C.root C.rootDeep C.allDeep
    (by have := C.patchRange; omega) C.rim s

theorem adjacent_star (C : CentralGeometry D) (s : Fin C.rim.size)
    (j : Fin (star D C s).length) (hj : 0<j.val) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent D.center (originalBlock C.root) (C.rim.vertex s) ((star D C s).vertex j) := by
  let P := star D C s
  have jLt : j.val < P.length := j.isLt
  let i : Fin (P.length-1) := ⟨j.val-1,by omega⟩
  have he : (⟨i.val+1,by have := i.isLt; omega⟩:Fin P.length)=j := Fin.ext (by dsimp [i]; omega)
  have F := P.face_vertices i
  rw [he] at F
  change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent D.center (originalBlock C.root) (C.rim.vertex s) (P.vertex j)
  exact ⟨(P.vertex_ne j).symm,P.face i,P.face_allowed i,by rw [F]; simp,by rw [F]; simp⟩

/-- The only original nonowner outside a no-attachment star is absent.
Consequently every internal fan position has an actual boundary index.
The chosen label is unique by the boundary embedding. -/
theorem middle_owner (C : CentralGeometry D) (s : Fin C.rim.size)
    (h₀ : (outerNonowners C).card=0) (j : Fin (star D C s).length)
    (hfirst : 0<j.val) (hlast : j.val+1<(star D C s).length) :
    ∃! i : Fin D.B,D.boundary.owner i=(star D C s).vertex j := by
  let P := star D C s
  have adj := adjacent_star D C s j hfirst
  have noQ : P.vertex j∉originalBlock C.root := by
    intro inQ
    rcases DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.inner_exterior_neighbor D.normalizedCover C.root C.rootDeep C.allDeep
      (by have := C.patchRange; omega) C.rim s inQ adj with p|p
    · have eq := P.vertex.injective (p.trans P.first_eq.symm)
      have v := congrArg Fin.val eq
      change j.val=0 at v
      omega
    · have eq := P.vertex.injective (p.trans P.last_eq.symm)
      have v := congrArg Fin.val eq
      change j.val=P.length-1 at v
      change j.val+1<P.length at hlast
      omega
  have mem : P.vertex j∈unitBoundaryCells D.center := by
    by_contra nh
    have m : P.vertex j∈outerNonowners C := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr nh,noQ⟩
    rw [Finset.card_eq_zero.mp h₀] at m
    exact Finset.notMem_empty _ m
  obtain ⟨i,hi⟩ := (D.owner_iff _).mp mem
  exact ⟨i,hi,fun k hk => D.owner_injective (hk.trans hi.symm)⟩

/-- In the attachment case every exceptional position is the same actual
site. All other fan positions are original owners. -/
theorem attachment_positions (C : CentralGeometry D) (h₁ : (outerNonowners C).card=1) :
    ∃ a : Fin D.m, a∈outerNonowners C ∧ ∀ s (j : Fin (star D C s).length),
      0<j.val → j.val+1<(star D C s).length →
      (star D C s).vertex j=a ∨ ∃ i : Fin D.B,D.boundary.owner i=(star D C s).vertex j := by
  obtain ⟨a,eq⟩ := Finset.card_eq_one.mp h₁
  refine ⟨a,by rw [eq]; simp,?_⟩
  intro s j jf jl
  let P := star D C s
  by_cases own : P.vertex j∈unitBoundaryCells D.center
  · exact Or.inr ((D.owner_iff _).mp own)
  left
  have adj := adjacent_star D C s j jf
  have noQ : P.vertex j∉originalBlock C.root := by
    intro m
    rcases DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.inner_exterior_neighbor D.normalizedCover C.root C.rootDeep C.allDeep
      (by have := C.patchRange; omega) C.rim s m adj with p|p
    · have e := congrArg Fin.val (P.vertex.injective (p.trans P.first_eq.symm))
      change j.val=0 at e; omega
    · have e := congrArg Fin.val (P.vertex.injective (p.trans P.last_eq.symm))
      change j.val=P.length-1 at e
      change j.val+1<P.length at jl
      omega
  have m : P.vertex j∈outerNonowners C := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr own,noQ⟩
  simpa only [eq,Finset.mem_singleton] using m

end
end DiskCovering.N24.Lower.B14.OwnerFan
