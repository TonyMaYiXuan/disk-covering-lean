module

public import DiskCovering.N27.Lower.Classification.ActualSectorChain

@[expose] public section

/-! Transport the complete original one/two-face incidence to the local
sector labels. Together with the original F₂ filling and original positive
directions this supplies every field of the bounded Catalan gate. -/
namespace DiskCovering.N27.Lower.Classification.ActualSectorIncidence

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualOuterArc
open DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.ActualSectorFaceData DiskCovering.N27.Lower.Classification.ActualSectorChain
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
variable (L : ActualSupportLift C D) (j : Fin D.size)

theorem endpoints_ne (hw : 0 < width C D L j) :
    D.support (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j) ≠ D.support j := by
  intro he
  have hi : C.supportCycleIndex D (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j) =
      C.supportCycleIndex D j := by
    apply C.ownerCycle.owner_injective
    simpa only [C.supportCycleIndex_label] using he
  rw [width_eq] at hw
  cases hr : L.reverse <;>
    simp only [start,finish,sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_false,ite_true,hi,position_self] at hw <;>
    omega

theorem pair_count_one_of_unique (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2)
    (hu : ∃! f : C.Face, label C D L j e.1 ∈ f.val ∧
      label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (triangles C D L j) e = 1 := by
  rw [all_pair_count C D L j e he]
  obtain ⟨f,hf,huniq⟩ := hu
  apply Finset.card_eq_one.mpr
  refine ⟨f,?_⟩
  ext g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨huniq g,fun he => by simpa only [he] using hf⟩

theorem boundary_has_original_carrier_face
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j))
    (he : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j)) :
    ∃ f : C.Face, label C D L j e.1 ∈ f.val ∧
      label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j := by
  have heall : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges (N C D L j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hm := of_decide_eq_true
    ((Finset.checkAll_eq_true _ _).mp (selected_fills C D L j hp ha hdeep hw) e heall)
  rw [ite_eq_left he] at hm
  have hpos : 0 < DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  let t' : ↥(triangles C D L j) := ⟨t,selected_subset C D L j (Finset.mem_filter.mp ht).1⟩
  have horder := (Finset.mem_filter.mp t'.property).2
  have hv := DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport.original_face_contains_edge C (label C D L j) t
    ⟨horder.1,horder.2.1⟩ (face C D L j t') (face_labels C D L j t') e
    (Finset.mem_filter.mp ht).2
  exact ⟨face C D L j t',hv.1,hv.2,face_subset_carrier C D L j t'⟩

theorem owner_step_face_unique (a b : Fin (width C D L j+1))
    (hb : b.val = a.val+1) (f g : C.Face)
    (hf0 : ownerPoint C (start C D L j) a.val ∈ f.val)
    (hf1 : ownerPoint C (start C D L j) b.val ∈ f.val)
    (hg0 : ownerPoint C (start C D L j) a.val ∈ g.val)
    (hg1 : ownerPoint C (start C D L j) b.val ∈ g.val) : f = g := by
  let i := DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) a.val
  have hnext : C.ownerCycle.owner (C.ownerCycle.next i) =
      ownerPoint C (start C D L j) b.val := by
    rw [owner_next_point]
    simp only [ownerPoint,hb]
  have hf : C.ownerCycle.owner i ∈ f.val ∧
      C.ownerCycle.owner (C.ownerCycle.next i) ∈ f.val := ⟨hf0,hnext.symm ▸ hf1⟩
  have hg : C.ownerCycle.owner i ∈ g.val ∧
      C.ownerCycle.owner (C.ownerCycle.next i) ∈ g.val := ⟨hg0,hnext.symm ▸ hg1⟩
  exact ((owner_face_exists_unique C i).choose_spec.2 f hf).trans
    ((owner_face_exists_unique C i).choose_spec.2 g hg).symm

theorem boundary_pair_unique
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) (a b : Fin (N C D L j)) (hab : a < b)
    (hside : a.val+1=b.val ∨ (a.val=0 ∧ b.val+1=N C D L j)) :
    ∃! f : C.Face, label C D L j a ∈ f.val ∧
      label C D L j b ∈ f.val ∧ f.val ⊆ carrier C D L j := by
  have hends := endpoints_ne C D L j hw
  revert b
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b hab _
      have ha := a.isLt
      have hb := b.isLt
      change a.val < b.val at hab
      omega
    · intro b hab hside
      simp only [DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_shell,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner]
      have ha0 : a.val = 0 := by have := a.isLt; omega
      simp only [Fin.val_castAdd,Fin.val_natAdd,ha0,N,DiskCovering.N27.Lower.Classification.ActualSectorLabels.count] at hside
      rcases hside with hfirst | hlast
      · have hb : b.val = 0 := by omega
        rw [hb]
        cases hr : L.reverse
        · simpa only [ownerPoint,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,start,sectorStart,hr,Bool.false_eq_true,ite_false,
            C.supportCycleIndex_label] using endpoint_spoke_face_unique C D L j hp ha hdeep
              hends (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j) (Or.inl rfl)
        · simpa only [ownerPoint,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero,start,sectorStart,hr,ite_true,
            C.supportCycleIndex_label] using endpoint_spoke_face_unique C D L j hp ha hdeep
              hends j (Or.inr rfl)
      · have hb : b.val = width C D L j := by omega
        rw [hb,width_eq]
        simp only [ownerPoint,owner_point_position]
        cases hr : L.reverse
        · simpa only [finish,sectorEnd,hr,Bool.false_eq_true,ite_false,C.supportCycleIndex_label] using
            endpoint_spoke_face_unique C D L j hp ha hdeep hends j (Or.inr rfl)
        · simpa only [finish,sectorEnd,hr,ite_true,C.supportCycleIndex_label] using
            endpoint_spoke_face_unique C D L j hp ha hdeep hends
              (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j) (Or.inl rfl)
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b hab _
      have hb := b.isLt
      change 1+a.val < b.val at hab
      omega
    · intro b hab hside
      have he : (Fin.natAdd 1 a,Fin.natAdd 1 b) ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,hside⟩
      obtain ⟨f,hf⟩ := boundary_has_original_carrier_face C D L j hp ha hdeep hw _ he
      refine ⟨f,hf,?_⟩
      intro g hg
      have hb : b.val = a.val+1 := by
        simp only [Fin.val_natAdd,N,DiskCovering.N27.Lower.Classification.ActualSectorLabels.count] at hside
        omega
      simp only [DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner] at hg hf
      exact owner_step_face_unique C D L j a b hb g f hg.1 hg.2.1 hf.1 hf.2.1

theorem boundary_triangle_count
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j))
    (he : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j)) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (triangles C D L j) e = 1 := by
  have hh := (Finset.mem_filter.mp he).2
  exact pair_count_one_of_unique C D L j e hh.1
    (boundary_pair_unique C D L j hp ha hdeep hw e.1 e.2 hh.1 hh.2)

theorem incidence
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Incidence (graph C D L j) := by
  intro e he
  exact ⟨triangle_pair_bound C D L j e he,boundary_triangle_count C D L j hp ha hdeep hw e⟩

theorem owner_point_nonendpoint (k : Fin (width C D L j+1))
    (hk0 : k.val ≠ 0) (hkw : k.val ≠ width C D L j) :
    DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) k.val ≠
        C.supportCycleIndex D (DiskCovering.N27.Lower.Classification.ActualShellOuterLink.previous D j) ∧
      DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) k.val ≠ C.supportCycleIndex D j := by
  have hkN : k.val < C.ownerCycle.count := by have := k.isLt; have := width_lt C D L j; omega
  have hpos := owner_position_point C (start C D L j) ⟨k.val,hkN⟩
  have hstart : DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) k.val ≠ start C D L j := by
    intro he
    rw [he,position_self] at hpos
    exact hk0 hpos.symm
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) k.val ≠ finish C D L j := by
    intro he
    rw [he,←width_eq] at hpos
    exact hkw hpos.symm
  cases hr : L.reverse
  · simpa only [start,finish,sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_false] using And.intro hstart hend
  · simpa only [start,finish,sectorStart,sectorEnd,hr,ite_true] using And.intro hend hstart

theorem shell_incidence
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) : DiskCovering.N27.Lower.Classification.OuterFanGrammar.ShellIncidence (graph C D L j) := by
  intro e he hz
  by_cases hb : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j)
  · rw [ite_eq_left hb]
    exact boundary_triangle_count C D L j hp ha hdeep hw e hb
  · rw [ite_eq_right hb]
    rcases e with ⟨a,b⟩
    have hab := ((DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j _).mp he).1
    have ha0 : a = (0 : Fin 1).castAdd (width C D L j+1) := Fin.ext hz
    subst a
    revert he hb hab
    refine Fin.addCases ?_ ?_ b
    · intro b he hb hab
      have hh := b.isLt
      change 0 < b.val at hab
      omega
    · intro k he hb hab
      have hk0 : k.val ≠ 0 := by
        intro hh
        apply hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,Or.inl (by
          simp only [Fin.val_castAdd,Fin.val_zero,Fin.val_natAdd,hh])⟩
      have hkw : k.val ≠ width C D L j := by
        intro hh
        apply hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,Or.inr ⟨rfl,by
          simp only [Fin.val_natAdd,hh,N,DiskCovering.N27.Lower.Classification.ActualSectorLabels.count]
          omega⟩⟩
      have hn := owner_point_nonendpoint C D L j k hk0 hkw
      have hadj := graph_edge_real C D L j _ he
      let edge : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j) :=
        ((0 : Fin 1).castAdd (width C D L j+1),Fin.natAdd 1 k)
      change DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (triangles C D L j) edge = 2
      rw [all_pair_count C D L j edge hab]
      simpa only [edge,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_shell,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner,ownerPoint] using
        internal_spoke_face_count C D L j hp ha hdeep
          (DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j) k.val)
          (by simpa only [DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_shell,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner,ownerPoint] using hadj)
          hn.1 hn.2

/-- The arbitrary actual cover supplies every gate field. The result is
one literal complete Catalan sector and preserves EVERY original OI edge.
All selected triangles use the same original face and its original rods. -/
theorem actual_catalan_and_all_oi
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) :
    selected C D L j ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.catalog (N C D L j) ∧
      DiskCovering.N27.Lower.Classification.OuterFanGrammar.RetainsShell (graph C D L j) (selected C D L j) := by
  have hn := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C D L j hp hw
  have hh := DiskCovering.N27.Lower.Classification.OuterFanGrammar.check_sound hn.1 hn.2 (graph C D L j)
    (DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_subset C D L j)
    (DiskCovering.N27.Lower.Classification.ActualSectorLabels.boundary_subset_actualGraph C D L j)
    (incidence C D L j hp ha hdeep hw) (selected C D L j) (selected_subset C D L j)
    (selected_fills C D L j hp ha hdeep hw) (selected_orientable C D L j)
  exact ⟨hh.1,hh.2 (shell_incidence C D L j hp ha hdeep hw)⟩

/-- The skipped zero-width sector has exactly one physical owner
neighbor, already present in the original OII base. Thus omitting its
empty Catalan face list cannot drop an OI edge from degree filters. -/
theorem zero_width_owner_neighbor
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) (hw : width C D L j = 0)
    (o : Fin C.siteCount) (ho : o ∈ C.owners)
    (hadj : VoronoiAdjacent C.centers (D.vertex j) o) : o = D.support j := by
  obtain ⟨i,hi⟩ := (C.ownerCycle_exact o).mp ho
  have hpos := owner_neighbor_in_closed_arc C D hp hdeep L j i
    (by simpa only [hi] using hadj)
  change DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) i ≤ width C D L j at hpos
  rw [hw] at hpos
  have his : start C D L j = i := (position_zero_iff _ _).mp (by omega)
  have hends : start C D L j = finish C D L j :=
    (position_zero_iff _ _).mp ((width_eq C D L j).symm.trans hw)
  have hl : C.ownerCycle.owner (start C D L j) = D.support j := by
    cases hr : L.reverse
    · rw [hends]
      simp only [finish,sectorEnd,hr,Bool.false_eq_true,ite_false,C.supportCycleIndex_label]
    · simp only [start,sectorStart,hr,ite_true,C.supportCycleIndex_label]
  exact hi.symm.trans ((congrArg C.ownerCycle.owner his).symm.trans hl)






end
end DiskCovering.N27.Lower.Classification.ActualSectorIncidence
