module

public import DiskCovering.N27.Lower.Classification.ActualSectorFilling
public import DiskCovering.N27.Lower.Classification.OuterFanGrammar

@[expose] public section

/-! One injective finite labeling of the SAME physical closed sector.
Index zero is its original shell vertex. The remaining indices are the
complete original forward owner arc, including both endpoints. -/
namespace DiskCovering.N27.Classification.ActualSectorLabels

open UnitDiskVoronoi CentralBarrier CentralPatchBoundary TwoLayerBoundaryCount
open AnnularCutFilling SupportRunOrder ActualSectorFilling ActualOuterArc
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D) (j : Fin D.size)

def count : ℕ := 1 + (width C D L j + 1)

def site : Fin (count C D L j) → Fin C.siteCount :=
  Fin.addCases (fun _ : Fin 1 => D.vertex j)
    (fun k : Fin (width C D L j+1) => ownerPoint C (start C D L j) k.val)

@[simp] theorem site_shell (i : Fin 1) :
    site C D L j (i.castAdd (width C D L j+1)) = D.vertex j := by
  simp only [site,Fin.addCases_left]

@[simp] theorem site_owner (i : Fin (width C D L j+1)) :
    site C D L j (Fin.natAdd 1 i) = ownerPoint C (start C D L j) i.val := by
  simp only [site,Fin.addCases_right]

theorem owner_point_injective : Function.Injective
    (fun k : Fin (width C D L j+1) => ownerPoint C (start C D L j) k.val) := by
  intro a b he
  have hpoint := C.ownerCycle.owner_injective he
  have ha := owner_position_point C (start C D L j)
    ⟨a.val,by have := a.isLt; have := width_lt C D L j; omega⟩
  have hb := owner_position_point C (start C D L j)
    ⟨b.val,by have := b.isLt; have := width_lt C D L j; omega⟩
  apply Fin.ext
  exact ha.symm.trans ((congrArg (ShellArcData.position (start C D L j)) hpoint).trans hb)

theorem site_injective : Function.Injective (site C D L j) := by
  have hdis (i : Fin 1) (k : Fin (width C D L j+1)) :
      D.vertex j ≠ ownerPoint C (start C D L j) k.val := by
    intro he
    have hv := mem_interiorSites.mp (C.block_subset_nonowners
      (Finset.mem_inter.mp (D.vertex_mem j)).1)
    exact hv (he.symm ▸ C.ownerCycle.owner_boundary _)
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b _
      exact congrArg (Fin.castAdd (width C D L j+1)) (Subsingleton.elim a b)
    · intro b he
      exact False.elim (hdis a b (by simpa only [site_shell,site_owner] using he))
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact False.elim (hdis b a (by simpa only [site_shell,site_owner] using he.symm))
    · intro b he
      exact congrArg (Fin.natAdd 1)
        (owner_point_injective C D L j (by simpa only [site_owner] using he))

theorem site_mem (i : Fin (count C D L j)) : site C D L j i ∈ carrier C D L j := by
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [site_shell]
    exact Finset.mem_insert_self _ _
  · intro k
    rw [site_owner]
    apply Finset.mem_insert_of_mem
    apply (mem_ownerArc C D L j _).mpr
    have hp := owner_position_point C (start C D L j)
      ⟨k.val,by have := k.isLt; have := width_lt C D L j; omega⟩
    rw [hp]
    dsimp only
    exact Nat.lt_succ_iff.mp k.isLt

theorem site_surjective (v : Fin C.siteCount) (hv : v ∈ carrier C D L j) :
    ∃ i : Fin (count C D L j), site C D L j i = v := by
  rcases Finset.mem_insert.mp hv with he | hv
  · exact ⟨(0 : Fin 1).castAdd (width C D L j+1),(site_shell C D L j 0).trans he.symm⟩
  · obtain ⟨o,ho,hv⟩ := Finset.mem_image.mp hv
    have hp := (Finset.mem_filter.mp ho).2
    let k : Fin (width C D L j+1) := ⟨ShellArcData.position (start C D L j) o,by omega⟩
    refine ⟨Fin.natAdd 1 k,?_⟩
    rw [site_owner]
    change C.ownerCycle.owner (ShellArcData.point (start C D L j)
      (ShellArcData.position (start C D L j) o)) = v
    rw [owner_point_position]
    exact hv

theorem site_image_eq : Finset.univ.image (site C D L j) = carrier C D L j := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact site_mem C D L j i
  · intro hv
    obtain ⟨i,hi⟩ := site_surjective C D L j v hv
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem carrier_card : (carrier C D L j).card = count C D L j := by
  rw [←site_image_eq,Finset.card_image_of_injective _ (site_injective C D L j)]
  simp

theorem count_bounds (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hwidth : 0 < width C D L j) : 3 ≤ count C D L j ∧ count C D L j ≤ 7 := by
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rw [C.ownerCycle_count]
    rcases hp with h|h|h|h <;> omega
  have hh := SupportWordBounds.single_step C D hB L (ActualShellOuterLink.previous D j)
  change width C D L j ≤ C.ownerCycle.count-12 at hh
  unfold count
  rcases hB with hB | hB <;> omega

/-- All original edges on these labels, before any necessary-subgraph
reduction. The finite gate sees this graph and its full spoke incidences. -/
def actualGraph : OuterFanGrammar.Graph (count C D L j) :=
  (OuterFanGrammar.allEdges (count C D L j)).filter (fun e =>
    VoronoiAdjacent C.centers (site C D L j e.1) (site C D L j e.2))

theorem actualGraph_subset : actualGraph C D L j ⊆
    OuterFanGrammar.allEdges (count C D L j) := Finset.filter_subset _ _

theorem actualGraph_edge (e : OuterFanGrammar.Edge (count C D L j)) :
    e ∈ actualGraph C D L j ↔ e.1 < e.2 ∧
      VoronoiAdjacent C.centers (site C D L j e.1) (site C D L j e.2) := by
  simp only [actualGraph,OuterFanGrammar.allEdges,Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem boundary_adjacent (a b : Fin (count C D L j))
    (hab : a < b)
    (hside : a.val+1=b.val ∨ (a.val=0 ∧ b.val+1=count C D L j)) :
    VoronoiAdjacent C.centers (site C D L j a) (site C D L j b) := by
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
      rw [site_shell,site_owner]
      have ha : a.val = 0 := by have := a.isLt; omega
      simp only [Fin.val_castAdd,Fin.val_natAdd,ha,count] at hside
      rcases hside with hfirst | hlast
      · have hb : b.val = 0 := by omega
        rw [hb]
        exact left_adjacent C D L j
      · have hb : b.val = width C D L j := by omega
        rw [hb]
        exact right_adjacent C D L j
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b hab _
      have hb := b.isLt
      change 1+a.val < b.val at hab
      omega
    · intro b hab hside
      rw [site_owner,site_owner]
      simp only [Fin.val_natAdd,count] at hside
      have hb : b.val = a.val+1 := by omega
      rw [hb]
      exact owner_step C (start C D L j) a.val

/-- The original support spokes, every owner gap, and the last-first side
are all genuine edges before the finite Catalan gate is invoked. -/
theorem boundary_subset_actualGraph :
    OuterFanGrammar.boundary (count C D L j) ⊆ actualGraph C D L j := by
  intro e he
  have hh : e.1 < e.2 ∧ (e.1.val+1=e.2.val ∨
      (e.1.val=0 ∧ e.2.val+1=count C D L j)) := (Finset.mem_filter.mp he).2
  exact (actualGraph_edge C D L j e).mpr
    ⟨hh.1,boundary_adjacent C D L j e.1 e.2 hh.1 hh.2⟩








end
end DiskCovering.N27.Classification.ActualSectorLabels
