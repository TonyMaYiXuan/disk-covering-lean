module

public import DiskCovering.N24.Lower.Minimality.B15SevenShell
public import DiskCovering.N24.Lower.Minimality.OriginalCapacity
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar

@[expose] public section

namespace DiskCovering.N24.Lower.B16
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N24.Lower.Minimality
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

structure ActualAnnulus extends Minimality.B15SevenShell.Source D where
  all_centers : D.m=24
  distinct_guards : Function.Injective (B14.SupportCircle.owner D rim)

theorem actual_annulus (hr : R≤comparisonRadius) (hb : D.B=16) : Nonempty (ActualAnnulus D) := by
  have h8 := eight_le_interior D (D.rho_lt.le.trans hr)
  have htotal := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have hbudget := D.within_budget
  have hm : D.m=24 := by omega
  have hc : D.interiorSites.card=8 := by omega
  obtain ⟨s⟩ := Minimality.B15SevenShell.source_of_eight D hr hc
  have h := Minimality.OriginalCapacity.sixteen_seven_distinct D s.rim (D.rho_lt.le.trans hr) hb s.size s.turn_sum
  have eq : (Finset.univ.image (B14.SupportCircle.owner D s.rim)).card =
      (Finset.univ : Finset (Fin s.rim.size)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact h.trans s.size.symm
  exact ⟨⟨s,hm,fun i j hij => Finset.card_image_iff.mp eq (Finset.mem_univ i) (Finset.mem_univ j) hij⟩⟩

/-- Every consecutive pair in this original fan reads an exterior face. Every
exterior face touching the chosen shell vertex occurs in the same path. -/
theorem ActualAnnulus.fan (s : ActualAnnulus D) (i : Fin s.rim.size) :
    ∃ xs : List (Neighbor D.center (originalBlock s.root) (s.rim.vertex i)),
      xs.Nodup ∧ xs.head?=some (previousNeighbor D.normalizedCover s.root s.rim i) ∧
      xs.getLast?=some (nextNeighbor D.normalizedCover s.root s.rim i) ∧
      (Finset.univ.filter (fun f : D.Face => ¬ f.val⊆originalBlock s.root ∧ s.rim.vertex i∈f.val)).image Subtype.val =
        ((xs.zip xs.tail).map (fun ab => ({s.rim.vertex i,ab.1.val,ab.2.val}:Finset (Fin D.m)))).toFinset := by
  have hz : s.root.val∈deepSites D.center := by rw [s.unique_deep]; simp
  have hroot := (Finset.mem_sdiff.mp hz).2
  have hdeep : deepSites D.center⊆originalBlock s.root := by
    rw [s.all_interior]; exact Finset.sdiff_subset
  have hcard : 3 ≤ (originalBlock s.root).card := by
    have h := s.rim.size_eq_shell_card
    have hl := Finset.card_le_card (Finset.inter_subset_left (s₁:=originalBlock s.root) (s₂:=shellSites D.center))
    rw [←h,s.size] at hl
    omega
  obtain ⟨xs,hd,_,hs,ht,_,_,hf⟩ := exists_ordered_external_link D.normalizedCover s.root hroot hdeep hcard s.rim i
  exact ⟨xs,hd,hs,ht,hf⟩

end
end DiskCovering.N24.Lower.B16
