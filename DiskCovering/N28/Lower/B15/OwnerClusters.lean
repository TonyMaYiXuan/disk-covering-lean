module

public import DiskCovering.N28.Lower.B16.OuterBand
public import DiskCovering.Geometry.Circle.UnitCircleCover

@[expose] public section

namespace DiskCovering.N28.Lower.B15.OwnerClusters
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

/-- Original boundary owners whose cells meet the cell of the given site. -/
def owners (C : BoundaryCycle d) (x : Fin 28) :=
  Finset.univ.filter (fun a => VoronoiAdjacent d x (C.owner a))

private theorem reach {p o x : Point} (u : sqDist p o≤upperRadius^2)
    (v : sqDist o x≤4*upperRadius^2) : sqDist p x≤(3*upperRadius)^2 := by
  have id : 3*sqDist p o+(3/2)*sqDist o x-sqDist p x=
      ((2*p.1-3*o.1+x.1)^2+(2*p.2-3*o.2+x.2)^2)/2 := by unfold sqDist; ring
  nlinarith only [id,u,v,sq_nonneg (2*p.1-3*o.1+x.1),sq_nonneg (2*p.2-3*o.2+x.2)]

private theorem near {x y : Fin 28} (hn : NormalizedCover d upperRadius) (h : VoronoiAdjacent d x y) :
    sqDist (d x) (d y)≤4*upperRadius^2 := by
  obtain ⟨_,q,hx,hy⟩ := h
  exact Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (by rw [sqDist_swap]; exact cell_distance_le hn.covering hx)
    (by rw [sqDist_swap]; exact cell_distance_le hn.covering hy)

private theorem inverse_bounds :
    Real.arcsin upperRadius<23/100 ∧ Real.arcsin (3*upperRadius)<3/4 := by
  constructor
  · apply (Real.arcsin_lt_iff_lt_sin (by norm_num [upperRadius,upperRadiusQ])
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩).mpr
    have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤23/100)
    norm_num [upperRadius,upperRadiusQ] at h ⊢
    linarith only [h]
  · apply (Real.arcsin_lt_iff_lt_sin (by norm_num [upperRadius,upperRadiusQ])
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩).mpr
    have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤3/4)
    norm_num [upperRadius,upperRadiusQ] at h ⊢
    linarith only [h]

/-- Replace the original owner disks meeting a selected site by a disk of
radius 3U about that site. Every original boundary point is still covered.
Overlapping selections incur just one deletion per actual owner. -/
theorem capacity (hn : NormalizedCover d upperRadius) {k : Nat} (p : Fin k → Fin 28)
    (U : Finset (Fin C.count)) (inc : ∀ a∈U,∃ i,VoronoiAdjacent d (p i) (C.owner a)) :
    Real.pi≤(k:ℝ)*Real.arcsin (3*upperRadius)+(Uᶜ.card:ℝ)*Real.arcsin upperRadius := by
  let c : (Fin k ⊕ ↥Uᶜ) → Point := Sum.elim (fun i => d (p i)) (fun a => d (C.owner a.val))
  let r : (Fin k ⊕ ↥Uᶜ) → ℝ := Sum.elim (fun _ => 3*upperRadius) (fun _ => upperRadius)
  have bound := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin c r
    (by rintro (i|a) <;> norm_num [r,upperRadius,upperRadiusQ])
    (by rintro (i|a) <;> norm_num [r,upperRadius,upperRadiusQ]) (by
      intro q hq
      obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ (fun j => sqDist q (d j)) Finset.univ_nonempty
      have cell : VoronoiCell d z q := ⟨(unitDisk_iff q).mpr hq.le,fun j => hz j (Finset.mem_univ j)⟩
      have mem : z∈unitBoundaryCells d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,hq,cell⟩
      obtain ⟨a,ha⟩ := (C.owner_range z).mp mem
      have dist : sqDist q (d (C.owner a))≤upperRadius^2 := ha.symm ▸ cell_distance_le hn.covering cell
      by_cases inU : a∈U
      · obtain ⟨i,hi⟩ := inc a inU
        exact ⟨.inl i,reach dist (near hn hi.symm)⟩
      · exact ⟨.inr ⟨a,Finset.mem_compl.mpr inU⟩,dist⟩)
  have mass : 1≤(k:ℝ)*(Real.arcsin (3*upperRadius)/Real.pi)+
      (Uᶜ.card:ℝ)*(Real.arcsin upperRadius/Real.pi) := by
    simpa [r,Fintype.sum_sum_type,Finset.sum_const,nsmul_eq_mul] using bound
  have ratio : (k:ℝ)*(Real.arcsin (3*upperRadius)/Real.pi)+
      (Uᶜ.card:ℝ)*(Real.arcsin upperRadius/Real.pi)=
      ((k:ℝ)*Real.arcsin (3*upperRadius)+(Uᶜ.card:ℝ)*Real.arcsin upperRadius)/Real.pi := by ring
  rw [ratio] at mass
  simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp mass

theorem at_most_four (hn : NormalizedCover d upperRadius) (h15 : C.count=15) (x : Fin 28) :
    (owners C x).card≤4 := by
  let U := owners C x
  have lim := capacity (C:=C) hn (fun _ : Fin 1 => x) U (fun a ha => ⟨0,(Finset.mem_filter.mp ha).2⟩)
  by_contra! more
  have split := Finset.card_compl_add_card U
  rw [Fintype.card_fin] at split
  have le : (Uᶜ.card:ℝ)≤10 := by exact_mod_cast (show Uᶜ.card≤10 by change 4<U.card at more; omega)
  have pos := Real.arcsin_nonneg.mpr hn.covering.1
  norm_num at lim
  nlinarith only [lim,mul_le_mul_of_nonneg_right le pos,inverse_bounds.1,inverse_bounds.2,Real.pi_gt_d2]

theorem shared_owner (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    (x y : Fin 28) (sx : 4≤(owners C x).card) (sy : 4≤(owners C y).card) :
    ∃ a,a∈owners C x ∧ a∈owners C y := by
  by_contra absent
  have dis : Disjoint (owners C x) (owners C y) :=
    Finset.disjoint_left.mpr fun a ax ay => absent ⟨a,ax,ay⟩
  let U := owners C x∪owners C y
  have lim := capacity (C:=C) hn ![x,y] U (by
    intro a ha
    rcases Finset.mem_union.mp ha with hx|hy
    · exact ⟨0,(Finset.mem_filter.mp hx).2⟩
    · exact ⟨1,(Finset.mem_filter.mp hy).2⟩)
  have size : U.card=(owners C x).card+(owners C y).card := Finset.card_union_of_disjoint dis
  have split := Finset.card_compl_add_card U
  rw [Fintype.card_fin] at split
  have le : (Uᶜ.card:ℝ)≤7 := by exact_mod_cast (show Uᶜ.card≤7 by omega)
  have pos := Real.arcsin_nonneg.mpr hn.covering.1
  norm_num at lim
  nlinarith only [lim,mul_le_mul_of_nonneg_right le pos,inverse_bounds.1,inverse_bounds.2,Real.pi_gt_d2]

variable (A : Frame d σ C)
/-- Every original owner in the shell fan is adjacent through an actual face. -/
private theorem slot_count_le (Q : originalBlock A.root=interiorSites d)
    (i : Fin A.rim.size) : A.advance i+1 ≤ (owners C (A.rim.vertex i)).card := by
  let slots := A.ownerAt Q i
  have hinj : Function.Injective slots := by
    intro j k he
    have h := congrArg C.owner he
    change C.owner (A.ownerAt Q i j) = C.owner (A.ownerAt Q i k) at h
    rw [A.ownerAt_eq,A.ownerAt_eq] at h
    have val := congrArg Fin.val ((A.star i).vertex.injective h)
    change j.val+1=k.val+1 at val
    exact Fin.ext (by omega)
  have inside : Finset.univ.image slots ⊆ owners C (A.rim.vertex i) := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    have member : C.owner (slots j) ∈ Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d := by
      rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) Q i]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp
      (Finset.mem_inter.mp member).1⟩
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
    using Finset.card_le_card inside

theorem advance_le_three (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) : A.advance i≤3 := by
  have upper := at_most_four hn h15 (A.rim.vertex i)
  have lower := slot_count_le A Q i
  omega

end
end DiskCovering.N28.Lower.B15.OwnerClusters
