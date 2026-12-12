module

public import DiskCovering.N29.Lower.Classification.OwnerPerturbation
public import DiskCovering.N29.Lower.Classification.PositiveOwnerCount
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Set Filter Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped Topology Classical

abbrev FaceSet (n : ℕ) := Finset (Finset (Fin n))
abbrev DiagramLabels (n : ℕ) := FaceSet n × Finset (Fin n × Fin n)

noncomputable def rimPairs {n : ℕ} {e : Fin n → Point} (C : BoundaryCycle e) :
    Finset (Fin n × Fin n) := Finset.univ.image (fun k => (C.owner k, C.owner (C.next k)))

/-- A compact witness carrier makes simultaneous weak nearest-site incidences
closed under displacement of all the centers, with every physical label fixed. -/
def CommonIn {n : ℕ} (S : Set Point) (f : Finset (Fin n)) (e : Fin n → Point) : Prop :=
  ∃ p ∈ S, ∀ i ∈ f, ∀ j, sqDist p (e i) ≤ sqDist p (e j)

private theorem common_closed {n : ℕ} {S : Set Point} (hS : IsCompact S) (f : Finset (Fin n)) :
    IsClosed {e : Fin n → Point | CommonIn S f e} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let pairs : Set ((Fin n → Point) × S) := ⋂ i : f, ⋂ j : Fin n,
    {v | sqDist v.2.val (v.1 i.val) ≤ sqDist v.2.val (v.1 j)}
  have hc : IsClosed pairs := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_le <;> fun_prop [sqDist]
  have he : Prod.fst '' pairs = {e : Fin n → Point | CommonIn S f e} := by
    ext e
    constructor
    · rintro ⟨⟨d,p⟩, hp, rfl⟩
      exact ⟨p.val,p.property,fun i hi j => Set.mem_iInter.mp (Set.mem_iInter.mp hp ⟨i,hi⟩) j⟩
    · rintro ⟨p, hp, hi⟩
      exact ⟨(e,⟨p,hp⟩),Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (hi _ i.property)),rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hc

def Recurs {n : ℕ} (d : Fin n → Point) (mark : Fin n → Rim) (r : ℝ)
    (K : DiagramLabels n) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ∃ (e : Fin n → Point) (C : BoundaryCycle e),
    Approximation d e mark r ε ∧ r+2*ε < 1/2 ∧ voronoiFaces e = K.1 ∧ rimPairs C = K.2

theorem fixed_labels {M n : ℕ} {d : Fin n → Point} {r : ℝ}
    (h : CappedMinimum M n r d) (hr : r < 1/4) (mark : Fin n → Rim) :
    ∃ K : DiagramLabels n, Recurs d mark r K := by
  classical
  let Good (K : DiagramLabels n) (η : ℝ) := ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
    ∃ (e : Fin n → Point) (C : BoundaryCycle e), Approximation d e mark r ε ∧
      r+2*ε < 1/2 ∧ voronoiFaces e = K.1 ∧ rimPairs C = K.2
  have allSmall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ K, Good K η := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : 0 < η := hη
    obtain ⟨ε,h0,hε,e,he⟩ := approximate_same_labels h hr mark
      (min η (1/16)) (lt_min hη' (by norm_num))
    have hhalf : r+2*ε < 1/2 := by linarith [hε.trans_le (min_le_right _ _)]
    obtain ⟨C⟩ := boundaryCycle_exists he.normalized hhalf
    exact ⟨(voronoiFaces e,rimPairs C),ε,h0,hε.trans_le (min_le_left _ _),e,C,he,hhalf,rfl,rfl⟩
  obtain ⟨K,hK⟩ := Filter.frequently_exists.mp allSmall.frequently
  refine ⟨K, fun η hη => ?_⟩
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < η :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)
  obtain ⟨x, hx, hxη⟩ := (hK.and_eventually hlt).exists
  obtain ⟨ε,h0,hε,e,C,he,hh,hf,hrim⟩ := hx
  exact ⟨ε,h0,hε.trans hxη,e,C,he,hh,hf,hrim⟩

theorem Recurs.at_original {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (freq : Recurs d mark r K) {A : Set (Fin n → Point)} (closed : IsClosed A)
    (all : ∀ (e : Fin n → Point) (C : BoundaryCycle e) (ε : ℝ),
      Approximation d e mark r ε → r+2*ε < 1/2 → voronoiFaces e = K.1 →
      rimPairs C = K.2 → e ∈ A) : d ∈ A := by
  apply closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨ε,_,hε,e,C,ha,hh,hf,hrim⟩ := freq (δ/2) (by positivity)
  refine ⟨e,all e C ε ha hh hf hrim,(dist_pi_lt_iff hδ).mpr (fun i => ?_)⟩
  exact (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i])

theorem Recurs.face_incidences {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (freq : Recurs d mark r K) {f : Finset (Fin n)} (hf : f ∈ K.1) :
    f.card = 3 ∧ CommonIn {p | inUnitDisk p} f d := by
  obtain ⟨_,_,_,e,_,_,_,he,_⟩ := freq 1 (by norm_num)
  refine ⟨((mem_voronoiFaces_iff e f).mp (he.symm ▸ hf)).1, ?_⟩
  apply freq.at_original (common_closed compact_disk f)
  intro e C _ _ _ hfaces _
  obtain ⟨hcard,p,hp⟩ := (mem_voronoiFaces_iff e f).mp (hfaces.symm ▸ hf)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
  exact ⟨p,(hp i hi).1,fun j hj => (hp j hj).2⟩

theorem Recurs.rim_incidences {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (freq : Recurs d mark r K) {ij : Fin n × Fin n} (hij : ij ∈ K.2) :
    CommonIn {p | sqNorm p = 1} {ij.1,ij.2} d := by
  apply freq.at_original (common_closed compact_rim _)
  intro e C _ _ _ _ hC
  obtain ⟨k,_,hpair⟩ := Finset.mem_image.mp (show ij ∈ rimPairs C from hC.symm ▸ hij)
  subst ij
  have h := C.switch_cells k
  refine ⟨C.switch k, C.switch_unit k, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hh
  · exact h.1.2
  · have h' := Finset.mem_singleton.mp hh
    subst j
    exact h.2.2

theorem Approximation.boundary_labels {n : ℕ} {d e : Fin n → Point} {mark : Fin n → Rim}
    {r ε : ℝ} (ha : Approximation d e mark r ε) : unitBoundaryCells e = positiveOwners d := by
  ext i
  rw [mem_positiveOwners, ← (ha.owners i).1]
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p,hp,hn⟩
    exact ⟨⟨p,hp⟩,hn.2⟩
  · rintro ⟨p,hp⟩
    exact ⟨p.val,p.property,(unitDisk_iff _).mpr p.property.le,hp⟩

theorem Recurs.face_count {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (freq : Recurs d mark r K) :
    K.1.card + (positiveOwners d).card + 2 = 2*n := by
  obtain ⟨_,_,_,e,C,ha,hh,hf,_⟩ := freq 1 (by norm_num)
  have hb := ha.boundary_labels
  simpa only [hf,C.count_eq_boundary_card,hb] using (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count C ha.normalized hh)

end DiskCovering.N29.Lower.Classification
