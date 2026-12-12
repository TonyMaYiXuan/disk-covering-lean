module

public import DiskCovering.N26.Lower.Classification.ShellCounts
public import DiskCovering.N26.Lower.Classification.FaceBudgets

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section

/-- Forget just the smaller target radius. The working configuration, every
    Voronoi face, switch and incidence remain in the old labels. -/
abbrev atCap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (h : R ≤ workingUpper) :
    RadialStrictVoronoiCover n workingUpper := ⟨D.rho,D.rho_lt.trans_le h,D.rho_half,D.prepared⟩

theorem original_cycle {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (h : R ≤ workingUpper) :
    Nonempty (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D h)) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_angular_cycle_exists_of_third (atCap D h)) ((D.rho_lt.trans_le h).trans (by norm_num [workingUpper]))

/-- At B17 the winding shell is the entire eight-element shell set, and the
    unique deep site is one of the actual sites that covers the origin. -/
theorem seventeen_deep {D : RadialStrictVoronoiCover 26 workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hm : D.m=26) (hb : D.B=17) :
    ∃ z : Fin D.m, deepSites D.center = {z} ∧ VoronoiCell D.center z (0,0) ∧
      (Finset.univ.image C.cycle.vertex) = shellSites D.center := by
  obtain ⟨h8,_⟩ := (shell_cases C hm).2.2.2 hb
  let : NeZero D.m := ⟨D.positive.ne'⟩
  obtain ⟨z,hz,h0⟩ := deep_contains_origin (L := (1/2:ℝ)) D.covering
    (D.rho_lt.trans (by norm_num [workingUpper])) (by norm_num) (by norm_num)
    (by have hh := D.rho_lt; dsimp [workingUpper] at hh; linarith)
  have hi := ((exact_budgets D hm).2.2.2 hb).1
  have hc : (shellSites D.center).card+(deepSites D.center).card=D.interiorSites.card :=
    shell_card_add_deep_card D.center
  have hs : Finset.univ.image C.cycle.vertex ⊆ shellSites D.center := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact cycle_shell D C i
  have card : (Finset.univ.image C.cycle.vertex).card = 8 := by
    rw [Finset.card_image_of_injective _ C.cycle.vertex_injective,Finset.card_univ,Fintype.card_fin,h8]
  have hge := Finset.card_le_card hs
  have hd : 0 < (deepSites D.center).card := Finset.card_pos.mpr ⟨z,hz⟩
  apply Exists.intro z
  have hsub : {z} ⊆ deepSites D.center := (Finset.singleton_subset_iff.mpr hz)
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm,h0,
    Finset.eq_of_subset_of_card_le hs (by omega)⟩

/-- The special B15 eight-shell window has either a real nonconsecutive chord
or a *single physical deep site* shared by at least three distinct inner rim faces.
This disjunction precedes the 20 chord prices and 56 three-edge prices. -/
theorem fifteen_eight_chord_or_shared {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hm : D.m=26) (hb : D.B=15) {root : InteriorVertex D.center}
    (C : Data D.center (originalBlock root)) (h8 : C.size = 8) :
    (∃ i j : Fin C.size, VoronoiAdjacent D.center (C.vertex i) (C.vertex j) ∧
      j ≠ finRotate C.size i ∧ i ≠ finRotate C.size j) ∨
    ∃ z ∈ deepSites D.center, 3 ≤ (Finset.univ.filter
      (fun i : Fin C.size => z ∈ (C.insideFace i).val)).card := by
  by_cases chord : ∃ i j : Fin C.size, VoronoiAdjacent D.center (C.vertex i) (C.vertex j) ∧
      j ≠ finRotate C.size i ∧ i ≠ finRotate C.size j
  · exact Or.inl chord
  right
  have short {i j : Fin C.size} (e : VoronoiAdjacent D.center (C.vertex i) (C.vertex j)) :
      j=finRotate C.size i ∨ i=finRotate C.size j := by
    by_contra! hn
    exact chord ⟨i,j,e,hn.1,hn.2⟩
  have each (i : Fin C.size) : ∃ z ∈ deepSites D.center, z ∈ (C.insideFace i).val := by
    have h := Geometry.CentralPatch.EightShellCore.no_shell_face C D.normalizedCover short h8 (C.insideFace i) (C.inside_subset i)
    rw [Finset.not_subset] at h
    obtain ⟨z,hz,hn⟩ := h
    exact ⟨z,Finset.mem_sdiff.mpr ⟨originalBlock_subset _ (C.inside_subset i hz),hn⟩,hz⟩
  choose who hd hv using each
  have shell : 8 ≤ (shellSites D.center).card := by
    calc
      8 = (originalBlock root ∩ shellSites D.center).card := h8.symm.trans C.size_eq_shell_card
      _ ≤ _ := Finset.card_le_card Finset.inter_subset_right
  have hi := ((exact_budgets D hm).2.1 hb).1
  have hc : (shellSites D.center).card+(deepSites D.center).card=D.interiorSites.card :=
    shell_card_add_deep_card D.center
  by_contra! small
  have per (z : Fin D.m) (hz : z ∈ deepSites D.center) :
      (Finset.univ.filter (fun i => who i = z)).card ≤ 2 := by
    have sub : (Finset.univ.filter (fun i => who i=z)) ⊆
        (Finset.univ.filter fun i : Fin C.size => z ∈ (C.insideFace i).val) := by
      intro i hiw
      exact Finset.mem_filter.mpr ⟨by simp,(Finset.mem_filter.mp hiw).2 ▸ hv i⟩
    have h := Finset.card_le_card sub
    have s := small z hz
    omega
  have tot := (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin C.size)))
    (t := deepSites D.center) (f := who) (fun i _ => hd i))
  simp only [Finset.card_univ,Fintype.card_fin] at tot
  have up : (∑ z ∈ deepSites D.center, (Finset.univ.filter fun i => who i = z).card) ≤
        (deepSites D.center).card * 2 := calc
    _ ≤ ∑ _ ∈ deepSites D.center, (2 : ℕ) := Finset.sum_le_sum per
    _ = _ := by simp
  rw [←tot] at up
  omega

end
end DiskCovering.N26.Lower.Classification
