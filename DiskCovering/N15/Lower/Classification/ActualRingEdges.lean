module

public import DiskCovering.N15.Lower.Geometry.FiniteShortCycle
public import DiskCovering.N15.Lower.Classification.SupportedChord

@[expose] public section

/-!
Every BII face uses an edge of the actual Hamiltonian inner ring. An extra
supported inner chord would split its nonzero angular weight into a shorter
nonzero supported cycle, contradicting the exact F/G count theorem.

The actual BII faces are then put in bijection with the original inner-ring
edges. The faces and their guard witnesses are the same `cycleSupport`
objects already used by the real-direction-covering argument.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem owner_not_inner (b : Fin D.boundaryCount) : ¬ D.IsInner (D.cycle.owner b) := by
  intro h
  exact h ((D.cycle.owner_range _).mpr ⟨b,rfl⟩)

variable {D}

/-- The two endpoints of any real boundary-supported inner pair must be
consecutive in the actual ring, in one of the two orientations. -/
theorem HamiltonianInnerRing.supported_pair_is_ring {k : ℕ}
    (R : D.HamiltonianInnerRing k) (hρ : ρ < radiusMajorant)
    (hk45 : k = 4 ∨ k = 5) (hkI : k = D.innerCount)
    (hweight : (∑ i : Fin k,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (R.vertex i))
      (D.prepared.center (R.vertex (finRotate k i)))) ≠ 0)
    {u v : Fin D.prepared.m} (huv : u ≠ v)
    (hu : D.IsInner u) (hv : D.IsInner v) (hsupport : D.HasBoundarySupport u v) :
    ∃ i : Fin k,
      (u = R.vertex i ∧ v = R.vertex (finRotate k i)) ∨
      (v = R.vertex i ∧ u = R.vertex (finRotate k i)) := by
  classical
  obtain ⟨i,hi⟩ := (R.inner_iff u).mp hu
  obtain ⟨j,hj⟩ := (R.inner_iff v).mp hv
  by_contra hnone
  have hij : i ≠ j := by intro h; apply huv; rw [← hi,← hj,h]
  have hnext : j ≠ finRotate k i := by
    intro h
    exact hnone ⟨i,Or.inl ⟨hi.symm,by rw [← hj,h]⟩⟩
  have hprev : i ≠ finRotate k j := by
    intro h
    exact hnone ⟨j,Or.inr ⟨hj.symm,by rw [← hi,h]⟩⟩
  let w : Fin D.prepared.m → Fin D.prepared.m → ℝ :=
    fun a b => DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center a) (D.prepared.center b)
  have hchord : D.HasBoundarySupport (R.vertex i) (R.vertex j) := by
    simpa only [hi,hj] using hsupport
  obtain ⟨s⟩ := DiskCovering.N15.Lower.Geometry.FiniteShortCycle.of_chord hk45 D.HasBoundarySupport
    (fun _ _ h => h.symm) w (fun a b => DiskCovering.N15.Lower.Classification.SignedAngle.weight_swap _ _)
    R.vertex R.vertex_injective R.edge_hasBoundarySupport i j hij hnext hprev hchord hweight
  have hsmall : s.length < D.innerCount := by rw [← hkI]; exact s.length_lt
  have hz := D.short_supported_walk_weight_zero hρ s.length_ge_three hsmall s.vertex s.edges
  exact s.weight_ne_zero hz

variable (D)

/-- Actual BII incidence, expressed by two distinct real inner labels and
one real boundary owner in the same three-site face. -/
def IsBIIFace (f : D.ActualFace) : Prop :=
  ∃ u v : Fin D.prepared.m, u ≠ v ∧ D.IsInner u ∧ D.IsInner v ∧
    u ∈ f.val ∧ v ∈ f.val ∧ ∃ b : Fin D.boundaryCount,D.cycle.owner b ∈ f.val

def biiFaces : Finset D.ActualFace := by
  classical
  exact Finset.univ.filter D.IsBIIFace

@[simp] theorem mem_biiFaces (f : D.ActualFace) : f ∈ D.biiFaces ↔ D.IsBIIFace f := by
  classical
  simp [biiFaces]

theorem supported_face_eq_three (f : D.ActualFace)
    {u v : Fin D.prepared.m} (huv : u ≠ v) (hu : D.IsInner u) (hv : D.IsInner v)
    (huf : u ∈ f.val) (hvf : v ∈ f.val) (b : Fin D.boundaryCount)
    (hbf : D.cycle.owner b ∈ f.val) : f.val = {u,v,D.cycle.owner b} := by
  have hub : u ≠ D.cycle.owner b := by intro h; rw [h] at hu; exact D.owner_not_inner b hu
  have hvb : v ≠ D.cycle.owner b := by intro h; rw [h] at hv; exact D.owner_not_inner b hv
  exact f.eq_three_members huv hub hvb huf hvf hbf

variable {D}

theorem InnerEdgeSupport.outside_isBII
    {e : Fin D.prepared.m × Fin D.prepared.m} (he : e ∈ D.reducedInnerEdges)
    (S : D.InnerEdgeSupport e) : D.IsBIIFace S.outside := by
  have hinner := D.reducedInnerEdge_inner he
  exact ⟨e.1,e.2,D.reducedInnerEdges_simple.1 e he,hinner.1,hinner.2,
    S.first_mem,S.second_mem,S.guard,S.guard_mem⟩

/-- The BII side of a retained edge is unique among all actual faces.
A second face on the III orientation would equal the original inner face;
on the other orientation the actual positive-edge uniqueness theorem applies.
-/
theorem InnerEdgeSupport.outside_unique
    {e : Fin D.prepared.m × Fin D.prepared.m} (S : D.InnerEdgeSupport e)
    (f : D.ActualFace) (huf : e.1 ∈ f.val) (hvf : e.2 ∈ f.val)
    (hb : ∃ b : Fin D.boundaryCount,D.cycle.owner b ∈ f.val) : f = S.outside := by
  have hne := (S.inside.positive_edge_side D.prepared.general_position.no_three
    e S.inside_edge).1
  rcases (f.positive_edge_iff_pair e hne).mpr ⟨huf,hvf⟩ with hf | hf
  · have heq : f = S.inside := positive_actual_edge_unique
      D.prepared.general_position.injective D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
      f S.inside e hf S.inside_edge
    obtain ⟨b,hb⟩ := hb
    rw [heq] at hb
    exact False.elim (D.owner_not_inner b (S.inside_inner _ hb))
  · exact positive_actual_edge_unique
      D.prepared.general_position.injective D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
      f S.outside e.swap hf S.outside_edge

variable (D)

theorem cycleSupport_outside_val (c : SimpleCycle D.reducedInnerEdges) (i : Fin c.length) :
    (D.cycleSupport c i).outside.val =
      {c.vertex i,c.vertex (finRotate c.length i),D.cycle.owner (D.cycleSupport c i).guard} := by
  let S := D.cycleSupport c i
  have he := c.edge_mem i
  have hi := D.reducedInnerEdge_inner he
  exact D.supported_face_eq_three S.outside (D.reducedInnerEdges_simple.1 _ he)
    hi.1 hi.2 S.first_mem S.second_mem S.guard S.guard_mem

theorem cycleSupport_inner_members (c : SimpleCycle D.reducedInnerEdges) (i : Fin c.length)
    (v : Fin D.prepared.m) (hv : D.IsInner v)
    (hmem : v ∈ (D.cycleSupport c i).outside.val) :
    v = c.vertex i ∨ v = c.vertex (finRotate c.length i) := by
  rw [D.cycleSupport_outside_val c i] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hv
    exact False.elim (D.owner_not_inner _ hv)

/-- Equality in the guard-count bound means that the actual original
cycle supports use pairwise distinct boundary-owner indices. -/
theorem cycleSupport_guard_injective (c : SimpleCycle D.reducedInnerEdges)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length) :
    Function.Injective (fun i => (D.cycleSupport c i).guard) := by
  classical
  have himage :
      (Finset.univ.image (fun i => (D.cycleSupport c i).guard)).card =
        (Finset.univ : Finset (Fin c.length)).card := by
    simpa only [guardOwners,supportedCycle,Finset.card_univ,Fintype.card_fin] using hcard
  have hinj := Finset.injOn_of_card_image_eq himage
  intro i j hij
  exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- Each original BII support has exactly its recorded boundary owner.
Its other two labels are the original inner-ring endpoints. -/
theorem cycleSupport_owner_mem_iff (c : SimpleCycle D.reducedInnerEdges)
    (i : Fin c.length) (b : Fin D.boundaryCount) :
    D.cycle.owner b ∈ (D.cycleSupport c i).outside.val ↔
      b = (D.cycleSupport c i).guard := by
  constructor
  · intro hb
    rw [D.cycleSupport_outside_val c i] at hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    have hinner := D.reducedInnerEdge_inner (c.edge_mem i)
    rcases hb with hb | hb | hb
    · exact False.elim (D.owner_not_inner b (by rw [hb]; exact hinner.1))
    · exact False.elim (D.owner_not_inner b (by rw [hb]; exact hinner.2))
    · exact D.cycle.owner_injective hb
  · intro hb
    rw [hb]
    exact (D.cycleSupport c i).guard_mem

/-- Two original ring edges cannot name the same BII face. The only two
inner labels of that face would force equal directed edges or a forbidden
opposite pair in the reduced boundary. -/
theorem cycleSupport_outside_injective (c : SimpleCycle D.reducedInnerEdges) :
    Function.Injective (fun i => (D.cycleSupport c i).outside) := by
  intro i j heq
  change (D.cycleSupport c i).outside = (D.cycleSupport c j).outside at heq
  have hjInner := D.reducedInnerEdge_inner (c.edge_mem j)
  have hfirst : c.vertex j ∈ (D.cycleSupport c i).outside.val := by
    rw [heq]
    exact (D.cycleSupport c j).first_mem
  have hsecond : c.vertex (finRotate c.length j) ∈ (D.cycleSupport c i).outside.val := by
    rw [heq]
    exact (D.cycleSupport c j).second_mem
  rcases D.cycleSupport_inner_members c i _ hjInner.1 hfirst with h | h
  · exact (c.vertex_injective h).symm
  · rcases D.cycleSupport_inner_members c i _ hjInner.2 hsecond with h' | h'
    · have hreverse : (c.vertex (finRotate c.length i),c.vertex i) ∈ D.reducedInnerEdges := by
        exact (congrArg (fun e => e ∈ D.reducedInnerEdges) (Prod.ext h h')).mp
          (c.edge_mem j)
      exact False.elim (D.reducedInnerEdges_simple.2 _ (c.edge_mem i) hreverse)
    · have hlo : c.vertex j = c.vertex (finRotate c.length j) := h.trans h'.symm
      exact False.elim (D.reducedInnerEdges_simple.1 _ (c.edge_mem j) hlo)

/-- Every actual BII face occurs as the already-chosen outside support of
one original ring edge. No additional face-table completeness assumption is
used: extra BII chords have just been excluded geometrically. -/
theorem biiFaces_eq_cycleSupport (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ i : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
      (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0) :
    D.biiFaces = Finset.univ.image (fun i => (D.cycleSupport c i).outside) := by
  classical
  let R := HamiltonianInnerRing.ofCycle D c hkI
  have hR : R.vertex = c.vertex := rfl
  ext f
  constructor
  · intro hf
    obtain ⟨u,v,huv,hu,hv,huf,hvf,b,hbf⟩ := (D.mem_biiFaces f).mp hf
    have hs : D.HasBoundarySupport u v := ⟨f,b,huf,hvf,hbf⟩
    obtain ⟨i,hi | hi⟩ := R.supported_pair_is_ring hρ hk45 hkI hweight huv hu hv hs
    · have hfi : c.vertex i ∈ f.val := by simpa only [hi.1,hR] using huf
      have hfj : c.vertex (finRotate c.length i) ∈ f.val := by simpa only [hi.2,hR] using hvf
      have heq := (D.cycleSupport c i).outside_unique f hfi hfj ⟨b,hbf⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,heq.symm⟩
    · have hfi : c.vertex i ∈ f.val := by simpa only [hi.1,hR] using hvf
      have hfj : c.vertex (finRotate c.length i) ∈ f.val := by simpa only [hi.2,hR] using huf
      have heq := (D.cycleSupport c i).outside_unique f hfi hfj ⟨b,hbf⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,heq.symm⟩
  · intro hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact (D.mem_biiFaces _).mpr
      ((D.cycleSupport c i).outside_isBII (c.edge_mem i))

theorem biiFaces_card (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ i : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
      (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0) :
    D.biiFaces.card = D.innerCount := by
  rw [D.biiFaces_eq_cycleSupport hρ c hk45 hkI hweight,
    Finset.card_image_of_injective _ (D.cycleSupport_outside_injective c)]
  simpa only [Finset.card_univ,Fintype.card_fin] using hkI

/-- A boundary owner appearing in any actual BII face is the guard of its
unique original support slot. -/
theorem biiFace_owner_eq_guard (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ i : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
      (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0)
    (f : D.ActualFace) (hf : f ∈ D.biiFaces)
    (b : Fin D.boundaryCount) (hb : D.cycle.owner b ∈ f.val) :
    ∃ i : Fin c.length,f = (D.cycleSupport c i).outside ∧
      b = (D.cycleSupport c i).guard := by
  rw [D.biiFaces_eq_cycleSupport hρ c hk45 hkI hweight] at hf
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hf
  refine ⟨i,hi.symm,?_⟩
  apply (D.cycleSupport_owner_mem_iff c i b).mp
  simpa only [hi] using hb

/-- A real boundary owner is incident with at most one BII face. This
uses the actual distinct guards, not merely an aggregate count of BII faces.
-/
theorem biiFace_owner_unique (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ i : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex i))
      (D.prepared.center (c.vertex (finRotate c.length i)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (f g : D.ActualFace) (hf : f ∈ D.biiFaces) (hg : g ∈ D.biiFaces)
    (b : Fin D.boundaryCount)
    (hbf : D.cycle.owner b ∈ f.val) (hbg : D.cycle.owner b ∈ g.val) : f = g := by
  obtain ⟨i,hfi,hbi⟩ := D.biiFace_owner_eq_guard hρ c hk45 hkI hweight f hf b hbf
  obtain ⟨j,hgj,hbj⟩ := D.biiFace_owner_eq_guard hρ c hk45 hkI hweight g hg b hbg
  have hij := D.cycleSupport_guard_injective c hcard (hbi.symm.trans hbj)
  exact hfi.trans (by rw [hij]; exact hgj.symm)

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
