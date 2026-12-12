module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.Sector37
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary

@[expose] public section

/-! Original annular incidences for the no-ear word `02202211222`. The
rim faces give both end supports of each fan. A fan of advance two needs
only the middle owner incidence in order to recover both SOO faces. -/

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary (ownerSite)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

def advance (i : Fin 11) : Nat := ![0,2,2,0,2,2,1,1,2,2,2] i

def incoming (i : Fin 11) : Fin 16 := Fin.ofNat 16 (((List.ofFn advance).take i.val).sum)

def outgoing (i : Fin 11) : Fin 16 := incoming i + Fin.ofNat 16 (advance i)

def receiver (j : Fin 16) : Fin 11 :=
  ((List.finRange 11).find? fun i =>
    decide ((incoming i).val ≤ j.val ∧ j.val < (incoming i).val + advance i)).getD 0

def rimSite (i : Fin 11) : Site := ⟨32 + i.val, by omega⟩

def outerFaceLabels (j : Fin 16) : Site × Site × Site :=
  (ownerSite j, ownerSite (j + 1), rimSite (receiver j))

def shellFaceLabels (i : Fin 11) : Site × Site × Site :=
  (rimSite i, ownerSite (outgoing i), rimSite (i + 1))

def annularFaceLabels : List (Site × Site × Site) :=
  List.ofFn outerFaceLabels ++ List.ofFn shellFaceLabels

private theorem outgoing_previous (i : Fin 11) : outgoing (i - 1) = incoming i := by
  revert i
  decide +kernel

private theorem receiver_cases (j : Fin 16) :
    let i := receiver j
    (j = incoming i ∧ j + 1 = outgoing i) ∨
    (advance i = 2 ∧ ((j = incoming i ∧ j + 1 = incoming i + 1) ∨
      (j = incoming i + 1 ∧ j + 1 = outgoing i))) := by
  revert j
  decide +kernel

noncomputable section

variable {n : Nat} {c : Fin n → Point} {Q : Finset (Fin n)}
variable {C : BoundaryCycle c} {D : Data c Q}

/-- A positive reading of the actual original rings for this word. The SSO
support identities and the middle incidences are the remaining obligations
of matching an actual annulus to the word. -/
structure Layout (ownerPos : Fin 16 ≃ Fin C.count) (rimPos : Fin 11 ≃ Fin D.size) : Prop where
  owner_next : ∀ j, ownerPos (j + 1) = C.next (ownerPos j)
  rim_next : ∀ i, rimPos (i + 1) = finRotate D.size (rimPos i)
  support : ∀ i, D.support (rimPos i) = C.owner (ownerPos (outgoing i))
  middle : ∀ i, advance i = 2 →
    VoronoiAdjacent c (D.vertex (rimPos i)) (C.owner (ownerPos (incoming i + 1)))

variable {ownerPos : Fin 16 ≃ Fin C.count} {rimPos : Fin 11 ≃ Fin D.size}

theorem rim_not_boundary (D : Data c Q) (i : Fin D.size) :
    D.vertex i ∉ unitBoundaryCells c := by
  classical
  have hm : D.vertex i ∈ shellSites c := (Finset.mem_inter.mp (D.vertex_mem i)).2
  exact mem_interiorSites.mp ((Finset.mem_filter.mp hm).1)

/-- Join the positive original shell order to the actual unique deep site. -/
def centralLabels (D : Data c Q) (rimPos : Fin 11 ≃ Fin D.size) (deep : Fin n)
    (hdeep : deep ∉ shellSites c) : Fin 12 ↪ Fin n where
  toFun := Fin.lastCases deep (D.vertex ∘ rimPos)
  inj' := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply]
    · intro _
      trivial
    · intro he
      exact False.elim (hdeep (he.symm ▸ (Finset.mem_inter.mp (D.vertex_mem (rimPos j))).2))
    · intro he
      exact False.elim (hdeep (he ▸ (Finset.mem_inter.mp (D.vertex_mem (rimPos i))).2))
    · intro he
      rw [rimPos.injective (D.vertex.injective he)]

@[simp] theorem centralLabels_rimSite (D : Data c Q) (rimPos : Fin 11 ≃ Fin D.size)
    (deep : Fin n) (hdeep : deep ∉ shellSites c) (i : Fin 11) :
    centralLabels D rimPos deep hdeep i.castSucc = D.vertex (rimPos i) := by
  change Fin.lastCases deep (D.vertex ∘ rimPos) i.castSucc = D.vertex (rimPos i)
  simp only [Fin.lastCases_castSucc, Function.comp_apply]

@[simp] theorem centralLabels_deep (D : Data c Q) (rimPos : Fin 11 ≃ Fin D.size)
    (deep : Fin n) (hdeep : deep ∉ shellSites c) :
    centralLabels D rimPos deep hdeep 11 = deep := by
  change Fin.lastCases deep (D.vertex ∘ rimPos) (Fin.last 11) = deep
  simp only [Fin.lastCases_last]

theorem centralLabels_rim (D : Data c Q) (rimPos : Fin 11 ≃ Fin D.size)
    (deep : Fin n) (hdeep : deep ∉ shellSites c)
    (next : ∀ i, rimPos (i + 1) = finRotate D.size (rimPos i)) :
    rim c Q = shellEdges (centralLabels D rimPos deep hdeep) := by
  rw [D.rim_complete, shellEdges]
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, centralLabels_rimSite, next]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rimPos.symm i, by simp⟩
  · rintro ⟨i,rfl⟩
    exact ⟨rimPos i,rfl⟩

private theorem supports_adjacent {r : ℝ} (h : NormalizedCover c r)
    (D : Data c Q) (i : Fin D.size) :
    VoronoiAdjacent c (D.vertex i) (D.support i) ∧
    VoronoiAdjacent c (D.vertex (finRotate D.size i)) (D.support i) := by
  have support_mem : D.support i ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  have edge (j : Fin D.size) (hj : D.vertex j ∈ (D.outsideFace i).val) :
      VoronoiAdjacent c (D.vertex j) (D.support i) := by
    refine ⟨?_, (D.outsideFace i).witness,
      (D.outsideFace i).witness_mem h.no_three_collinear _ hj,
      (D.outsideFace i).witness_mem h.no_three_collinear _ support_mem⟩
    intro he
    exact rim_not_boundary D j (he ▸ D.support_outer i)
  exact ⟨edge i (by rw [D.outside_vertices]; simp),
    edge (finRotate D.size i) (by rw [D.outside_vertices]; simp)⟩

theorem outerFace {r : ℝ} (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (hr : r < 1 / 2) (L : Layout ownerPos rimPos) (j : Fin 16) :
    ∃ f : VoronoiFace c,
      f.val = {C.owner (ownerPos j), C.owner (ownerPos (j + 1)), D.vertex (rimPos (receiver j))} ∧
      (C.owner (ownerPos j), C.owner (ownerPos (j + 1))) ∈ directedEdges (positiveTriangle f) := by
  let owner := fun t => C.owner (ownerPos t)
  let i := receiver j
  let v := D.vertex (rimPos i)
  have ho : owner (j + 1) = C.owner (C.next (ownerPos j)) := congrArg C.owner (L.owner_next j)
  have hab : VoronoiAdjacent c (owner j) (owner (j + 1)) := by
    rw [ho]
    exact ⟨C.neighbor_labels_ne (by have := C.seven_le_count h hr; omega) (ownerPos j),
      C.switch (ownerPos j), (C.switch_cells _).1, (C.switch_cells _).2⟩
  have hright : VoronoiAdjacent c v (owner (outgoing i)) := by
    change VoronoiAdjacent c v (C.owner (ownerPos (outgoing i)))
    rw [← L.support]
    exact (supports_adjacent h D (rimPos i)).1
  have hleft : VoronoiAdjacent c v (owner (incoming i)) := by
    change VoronoiAdjacent c v (C.owner (ownerPos (incoming i)))
    rw [← outgoing_previous, ← L.support]
    have hnext : finRotate D.size (rimPos (i - 1)) = rimPos i := by
      rw [← L.rim_next, sub_add_cancel]
    simpa only [hnext] using (supports_adjacent h D (rimPos (i - 1))).2
  have incidences : VoronoiAdjacent c v (owner j) ∧ VoronoiAdjacent c v (owner (j + 1)) := by
    rcases receiver_cases j with ⟨ha, hb⟩ | ⟨hg, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨ha ▸ hleft, hb ▸ hright⟩
    · exact ⟨ha ▸ hleft, hb ▸ L.middle i hg⟩
    · exact ⟨ha ▸ L.middle i hg, hb ▸ hright⟩
  obtain ⟨f, hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face h hp
    hab incidences.2.symm incidences.1
  refine ⟨f,hf, ?_⟩
  change (owner j, owner (j + 1)) ∈ directedEdges (positiveTriangle f)
  rw [ho]
  exact Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed C h hr (ownerPos j) f
    (by change owner j ∈ f.val; rw [hf]; simp) (by rw [← ho, hf]; simp)

theorem shellFace (L : Layout ownerPos rimPos) (i : Fin 11) :
    (D.outsideFace (rimPos i)).val =
      {D.vertex (rimPos i), C.owner (ownerPos (outgoing i)), D.vertex (rimPos (i + 1))} := by
  rw [D.outside_vertices, L.support, L.rim_next]
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Recover the original Voronoi face for each requested annular charge. Both
tiers use the same original center map, including at the cyclic seam. -/
theorem actualFace {r : ℝ} (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (hr : r < 1 / 2) (L : Layout ownerPos rimPos)
    (label : Site → Fin n)
    (hOwner : ∀ j, label (ownerSite j) = C.owner (ownerPos j))
    (hRim : ∀ i, label (rimSite i) = D.vertex (rimPos i))
    {a b d : Site} (habd : (a,b,d) ∈ annularFaceLabels) :
    ∃ f : VoronoiFace c, f.val = {label a, label b, label d} := by
  rcases List.mem_append.mp habd with ha | ha
  · obtain ⟨j, he⟩ := List.mem_ofFn.mp ha
    simp only [outerFaceLabels, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    obtain ⟨f, hf, _⟩ := outerFace h hp hr L j
    exact ⟨f, by simpa only [hOwner, hRim] using hf⟩
  · obtain ⟨i, he⟩ := List.mem_ofFn.mp ha
    simp only [shellFaceLabels, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact ⟨D.outsideFace (rimPos i), by simpa only [hOwner, hRim] using shellFace L i⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
