module

public import DiskCovering.N27.Lower.Classification.CentralBlockIncidence

@[expose] public section

/-! Reindex the accepted actual central incidence theorem without changing
any physical site or original face. The enumeration is an arbitrary bijection
onto the SAME block, not an abstract graph assumed to be realizable. -/
namespace DiskCovering.N27.Classification.CentralEnumeration

open UnitDiskVoronoi CentralPatchBoundary CentralBarrier
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def common {n : ℕ} (v : Fin n → Fin C.siteCount) (a b : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j =>
    VoronoiAdjacent C.centers (v a) (v j) ∧ VoronoiAdjacent C.centers (v b) (v j)

/-- Cardinality transport to the already accepted `CentralBlockLabels`
enumeration. This is the only reindexing step used by the two-deep graph. -/
theorem common_card_rim (D : Data C.centers C.block) {n : ℕ} (v : Fin n → Fin C.siteCount)
    (hinj : Function.Injective v) (hmem : ∀ i, v i ∈ C.block)
    (hsurj : ∀ j ∈ C.block, ∃ i, v i = j)
    (hdeep : deepSites C.centers ⊆ C.block) (a b : Fin n)
    (hab : VoronoiAdjacent C.centers (v a) (v b)) :
    (common C v a b).card =
      if (v a,v b) ∈ rim C.centers C.block ∨ (v b,v a) ∈ rim C.centers C.block
      then 1 else 2 := by
  classical
  let e : Fin n → Fin (D.size + C.blockDeep.card) :=
    fun i => Classical.choose (CentralBlockLabels.exists_site C D (hmem i))
  have he (i : Fin n) : CentralBlockLabels.site C D (e i) = v i :=
    Classical.choose_spec (CentralBlockLabels.exists_site C D (hmem i))
  have einj : Function.Injective e := by
    intro i j h
    apply hinj
    rw [← he i, ← he j, h]
  have esurj : Function.Surjective e := by
    intro j
    obtain ⟨i, hi⟩ := hsurj _ (CentralBlockLabels.site_mem C D j)
    refine ⟨i, CentralBlockLabels.site_injective C D ?_⟩
    rw [he, hi]
  have himage : (common C v a b).image e =
      CentralBlockLabels.blockNeighbors C D (e a) ∩
        CentralBlockLabels.blockNeighbors C D (e b) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
      apply Finset.mem_inter.mpr
      constructor <;> rw [CentralBlockLabels.mem_blockNeighbors, he, he]
      · exact hia
      · exact hib
    · intro hj
      obtain ⟨i, rfl⟩ := esurj j
      obtain ⟨hia, hib⟩ := Finset.mem_inter.mp hj
      rw [CentralBlockLabels.mem_blockNeighbors, he, he] at hia hib
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩, rfl⟩
  have hab' : e b ∈ CentralBlockLabels.blockNeighbors C D (e a) := by
    rw [CentralBlockLabels.mem_blockNeighbors, he, he]
    exact hab
  have hc := CentralBlockLabels.common_neighbor_card C D hdeep hab'
  rw [← Finset.card_image_of_injective (common C v a b) einj, himage, hc]
  have hrim := (CentralBlockLabels.rim_iff_shell_cycle C D (e a) (e b)).symm
  rw [he, he] at hrim
  exact if_congr hrim rfl rfl

end
end DiskCovering.N27.Classification.CentralEnumeration
