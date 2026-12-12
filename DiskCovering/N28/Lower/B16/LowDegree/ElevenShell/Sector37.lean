module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SegmentBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ}

/-- The positively ordered triples of the original segment with shell steps
3,4,5,6,7. Local label 11 is the sole deep center. -/
def sectorFace (i : Fin 4) : Fin 12 × Fin 12 × Fin 12 :=
  ![(3,4,5), (3,5,6), (3,6,7), (3,7,11)] i

def sectorPocket : List (Fin 12 × Fin 12) :=
  [(3,4), (4,5), (5,6), (6,7), (7,3)]

def sectorComplement : List (Fin 12 × Fin 12) :=
  [(7,8), (8,9), (9,10), (10,0), (0,1), (1,2), (2,3), (3,11), (11,7)]

def polygonArea (z : Fin 12 → Point) (cycle : List (Fin 12 × Fin 12)) : ℝ :=
  (cycle.map (fun e => cross (z e.1) (z e.2))).sum / 2

private def frame (a b d : Fin n) : Finset (Fin n × Fin n) := {(a,b), (b,d), (d,a)}

private theorem frame_of_edge {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) {a b d : Fin n} (hval : f.val = {a,b,d})
    (he : (a,b) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = frame a b d := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hverts : t.vertices = {a,b,d} := (positiveTriangle_vertices f).trans hval
  have hd : d ∈ t.vertices := by simp [hverts]
  have htA : t.a ≠ t.b := ht.1.ne
  have htB : t.b ≠ t.c := ht.2.1.ne
  have htD : t.c ≠ t.a := ht.2.2.ne
  have hdA : d ≠ a := by
    intro heq
    have hf := f.card
    rw [hval, heq] at hf
    simp at hf
    have hle := Finset.card_insert_le b ({a} : Finset (Fin n))
    simp [hf] at hle
  have hdB : d ≠ b := by
    intro heq
    have hf := f.card
    rw [hval, heq] at hf
    simp at hf
    have hle := Finset.card_insert_le a ({b} : Finset (Fin n))
    simp [hf] at hle
  change (a,b) ∈ directedEdges t at he
  change directedEdges t = _
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    rcases hd with rfl | rfl | rfl <;> try contradiction
    ext e
    simp [directedEdges, frame, or_comm, or_left_comm, or_assoc]

/-- Triangles needed by the sector use the genuine common witness of
the specified original face. -/
theorem face_witness {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    (f : VoronoiFace c) {a b d : Fin n} (hval : f.val = {a,b,d}) :
    sqDist f.witness (c a) = sqDist f.witness (c b) ∧
    sqDist f.witness (c a) = sqDist f.witness (c d) ∧
    sqDist f.witness (c a) ≤ r^2 := by
  have ha := f.witness_mem h.no_three_collinear a (by simp [hval])
  have hb := f.witness_mem h.no_three_collinear b (by simp [hval])
  have hd := f.witness_mem h.no_three_collinear d (by simp [hval])
  exact ⟨le_antisymm (ha.2 b) (hb.2 a), le_antisymm (ha.2 d) (hd.2 a),
    cell_distance_le h.covering ha⟩

def shellEdges (label : Fin 12 ↪ Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin 11 => (label (Fin.castSucc i), label (Fin.castSucc (i+1))))

private theorem shell_mem {c : Fin n → Point} {Q : Finset (Fin n)} {label : Fin 12 ↪ Fin n}
    (hrim : rim c Q = shellEdges label) (i : Fin 11) : label (Fin.castSucc i) ∈ Q := by
  have he : (label (Fin.castSucc i), label (Fin.castSucc (i+1))) ∈ rim c Q := by
    rw [hrim]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have ha := (Finset.mem_filter.mp he).1
  obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp ha
  have hfa : label (Fin.castSucc i) ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨hh,_⟩ <;> simp [hh, Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact (Finset.mem_filter.mp hf).2 hfa

private theorem oriented_at_rim {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {Q : Finset (Fin n)} {f : VoronoiFace c} (hf : f ∈ faces c Q) {a b d : Fin n}
    (hval : f.val = {a,b,d}) (hne : a ≠ b) (hrim : (a,b) ∈ rim c Q) :
    directedEdges (positiveTriangle f) = frame a b d := by
  have hab := (directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c) (positiveTriangle f)
    (positiveTriangle_valid h f) a b).mpr ⟨hne,
      by rw [positiveTriangle_vertices, hval]; simp,
      by rw [positiveTriangle_vertices, hval]; simp⟩
  rcases hab with hab | hab
  · exact frame_of_edge h f hval hab
  · exact False.elim ((Finset.mem_filter.mp hrim).2 (Finset.mem_biUnion.mpr ⟨f,hf,hab⟩))

private theorem oriented_next {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {f g : VoronoiFace c} (hfg : f ≠ g) {a b d : Fin n}
    (hval : g.val = {a,b,d}) (hne : a ≠ b)
    (hedge : (b,a) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle g) = frame a b d := by
  have hab := (directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph c) (positiveTriangle g)
    (positiveTriangle_valid h g) a b).mpr ⟨hne,
      by rw [positiveTriangle_vertices, hval]; simp,
      by rw [positiveTriangle_vertices, hval]; simp⟩
  rcases hab with hab | hab
  · exact frame_of_edge h g hval hab
  · exact False.elim (hfg (directed_edge_unique h f g (b,a) hedge hab))

theorem sector_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (D : Data c (originalBlock root))
    (h11 : D.size = 11) (label : Fin 12 ↪ Fin 28) (hdeep : label 11 = root.val)
    (hrim : rim c (originalBlock root) = shellEdges label)
    (f : Fin 4 → VoronoiFace c)
    (hfaces : ∀ i, (f i).val =
      ({(sectorFace i).1, (sectorFace i).2.1, (sectorFace i).2.2} : Finset (Fin 12)).map label) :
    polygonArea (c ∘ label) sectorPocket ≤ 3 * (3 * Real.sqrt 3 / 4) * r^2 ∧
    polygonArea (c ∘ label) sectorComplement ≤ 7 * (3 * Real.sqrt 3 / 4) * r^2 := by
  let Q := originalBlock root
  let value : Fin 28 × Fin 28 → ℝ := fun e => cross (c e.1) (c e.2)
  have a0 : (f 0).val = {label 3,label 4,label 5} := by simpa [sectorFace] using hfaces 0
  have a1 : (f 1).val = {label 3,label 5,label 6} := by simpa [sectorFace] using hfaces 1
  have a2 : (f 2).val = {label 3,label 6,label 7} := by simpa [sectorFace] using hfaces 2
  have a3 : (f 3).val = {label 3,label 7,label 11} := by simpa [sectorFace] using hfaces 3
  have b0 : f 0 ∈ faces c Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [a0]
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (shell_mem hrim 3) (And.intro (shell_mem hrim 4) (shell_mem hrim 5))⟩
  have b1 : f 1 ∈ faces c Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [a1]
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (shell_mem hrim 3) (And.intro (shell_mem hrim 5) (shell_mem hrim 6))⟩
  have b2 : f 2 ∈ faces c Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [a2]
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (shell_mem hrim 3) (And.intro (shell_mem hrim 6) (shell_mem hrim 7))⟩
  have b3 : f 3 ∈ faces c Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [a3]
    simpa [hdeep, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (shell_mem hrim 3) (And.intro (shell_mem hrim 7) (origin_mem root))⟩
  have hf : Function.Injective f := by
    intro i j he
    have hh := congrArg Subtype.val he
    rw [hfaces i, hfaces j] at hh
    exact (show Function.Injective (fun i : Fin 4 =>
      ({(sectorFace i).1, (sectorFace i).2.1, (sectorFace i).2.2} : Finset (Fin 12))) from
      by decide) (Finset.map_injective label hh)
  have hd {i j : Fin 12} (hi : i ≠ j) : label i ≠ label j := label.injective.ne hi
  have rim34 : (label 3,label 4) ∈ rim c Q := by
    rw [hrim]
    exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
  have e0 := oriented_at_rim h b0 a0 (hd (by decide : (3 : Fin 12) ≠ 4)) rim34
  have e1 := oriented_next h (hf.ne (by decide : (0 : Fin 4) ≠ 1)) a1
    (hd (by decide : (3 : Fin 12) ≠ 5)) (by simp [e0, frame])
  have e2 := oriented_next h (hf.ne (by decide : (1 : Fin 4) ≠ 2)) a2
    (hd (by decide : (3 : Fin 12) ≠ 6)) (by simp [e1, frame])
  have e3 := oriented_next h (hf.ne (by decide : (2 : Fin 4) ≠ 3)) a3
    (hd (by decide : (3 : Fin 12) ≠ 7)) (by simp [e2, frame])
  let v : Fin 12 → Point := c ∘ label
  have shell_sum : (∑ e ∈ rim c Q, value e) = ∑ i : Fin 11,
      cross (v (Fin.castSucc i)) (v (Fin.castSucc (i+1))) := by
    rw [hrim, shellEdges, Finset.sum_image]
    · rfl
    · intro i _ j _ he
      exact Fin.castSucc_injective 11 (label.injective (congrArg Prod.fst he))
  let valueFace : Fin 4 → ℝ := fun i => ∑ e ∈ directedEdges (positiveTriangle (f i)), value e
  have face_value {i : Fin 4} {a b d : Fin 12}
      (he : directedEdges (positiveTriangle (f i)) = frame (label a) (label b) (label d))
      (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a) :
      valueFace i = cross (v a) (v b) + cross (v b) (v d) + cross (v d) (v a) := by
    suffices hsum : (∑ e ∈ frame (label a) (label b) (label d), value e) = _ by
      unfold valueFace
      rw [he, hsum]
    have ne1 : (label a,label b) ≠ (label b,label d) := fun hh => hd hab (congrArg Prod.fst hh)
    have ne2 : (label a,label b) ≠ (label d,label a) := fun hh => hd hda (congrArg Prod.fst hh).symm
    have ne3 : (label b,label d) ≠ (label d,label a) := fun hh => hd hbd (congrArg Prod.fst hh)
    simp [frame, ne1, ne2, ne3, value, v, add_assoc]
  have value0 := face_value e0 (by decide) (by decide) (by decide)
  have value1 := face_value e1 (by decide) (by decide) (by decide)
  have value2 := face_value e2 (by decide) (by decide) (by decide)
  have value3 := face_value e3 (by decide) (by decide) (by decide)
  have bounds (i : Fin 4) : valueFace i ≤ 3 * Real.sqrt 3 / 2 * r^2 :=
    Classification.FaceBudget.face_bound h (f i)
  constructor
  · have pocket : valueFace 0 + valueFace 1 + valueFace 2 = 2 * polygonArea v sectorPocket := by
      rw [value0,value1,value2]
      simp [polygonArea, sectorPocket, cross]
      ring
    linarith only [pocket, bounds 0, bounds 1, bounds 2]
  · let F := Finset.univ.image f
    have hF : F ⊆ faces c Q := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      fin_cases i <;> assumption
    have hcard : F.card = 4 := by rw [Finset.card_image_of_injective _ hf]; simp
    have h11' := (patch_size h C h16 root hroot D h11).2
    have bound := complement_budget h Q F hF h11'
    change (∑ e ∈ rim c Q, value e) - (∑ g ∈ F,
      ∑ e ∈ directedEdges (positiveTriangle g), value e) ≤ _ at bound
    rw [hcard, shell_sum, Finset.sum_image (fun _ _ _ _ hij => hf hij)] at bound
    change _ - (∑ i : Fin 4, valueFace i) ≤ _ at bound
    have cut : (∑ i : Fin 11, cross (v (Fin.castSucc i)) (v (Fin.castSucc (i+1)))) -
        (∑ i : Fin 4, valueFace i) = 2 * polygonArea v sectorComplement := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change cross (v 0) (v 1) + (cross (v 1) (v 2) + (cross (v 2) (v 3) +
        (cross (v 3) (v 4) + (cross (v 4) (v 5) + (cross (v 5) (v 6) +
        (cross (v 6) (v 7) + (cross (v 7) (v 8) + (cross (v 8) (v 9) +
        (cross (v 9) (v 10) + (cross (v 10) (v 0) + 0)))))))))) -
        (valueFace 0 + (valueFace 1 + (valueFace 2 + (valueFace 3 + 0)))) =
          2 * polygonArea v sectorComplement
      simp [polygonArea, sectorComplement, value0, value1, value2, value3]
      unfold cross
      ring
    rw [cut] at bound
    norm_num at bound
    linarith only [bound]

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
