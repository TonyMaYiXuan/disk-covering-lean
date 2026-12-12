module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

/-!
Cutting a genuine ordered star at one of its original neighbours.
The side of a face is computed from its position in the complete original
face path.  It is constant along every other radial edge.  On the selected
edge it is exactly the actual positive orientation of that edge; hence the
two endpoint stars of a cut choose compatible copies automatically.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
open DiskCovering.Geometry.Basic (length)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
open scoped Classical
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {allowed : VoronoiFace c → Prop}
variable {v first last : Fin n} (P : Data c allowed v first last)

def after (cut : Fin P.length) (f : VoronoiFace c) : Prop :=
  ∃ i : Fin (P.length-1), P.face i = f ∧ cut.val ≤ i.val

theorem after_face (cut : Fin P.length) (i : Fin (P.length-1)) :
    after P cut (P.face i) ↔ cut.val ≤ i.val := by
  constructor
  · rintro ⟨j, hji, hj⟩
    have he := P.face.injective hji
    simpa only [he] using hj
  · exact fun hi => ⟨i, rfl, hi⟩

theorem face_other_vertices (i : Fin (P.length-1)) {x : Fin n}
    (hx : x ∈ (P.face i).val) (hxv : x ≠ v) :
    x = P.vertex ⟨i.val, by have hi := i.isLt; omega⟩ ∨
      x = P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩ := by
  rw [P.face_vertices] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx.resolve_left hxv

theorem vertex_index (f : VoronoiFace c) (hf : allowed f) (hv : v ∈ f.val)
    {x : Fin n} (hx : x ∈ f.val) (hxv : x ≠ v) :
    ∃ k : Fin P.length, P.vertex k = x := by
  obtain ⟨i, rfl⟩ := P.face_complete f hf hv
  rcases face_other_vertices P i hx hxv with he | he
  · exact ⟨⟨i.val, by have hi := i.isLt; omega⟩, he.symm⟩
  · exact ⟨⟨i.val+1, by have hi := i.isLt; omega⟩, he.symm⟩

theorem index_internal (k : Fin P.length)
    (hfirst : P.vertex k ≠ first) (hlast : P.vertex k ≠ last) :
    0 < k.val ∧ k.val+1 < P.length := by
  have hk0 : k.val ≠ 0 := by
    intro he
    have hk : k = ⟨0, by have hh := P.length_ge_two; omega⟩ := Fin.ext he
    apply hfirst
    rw [hk]
    exact P.first_eq
  have hkLast : k.val ≠ P.length-1 := by
    intro he
    have hk : k = ⟨P.length-1, by have hh := P.length_ge_two; omega⟩ := Fin.ext he
    apply hlast
    rw [hk]
    exact P.last_eq
  have hk := k.isLt
  omega

/-- Two incident original faces make the same copy choice at every radial
edge other than the edge selected for cutting. -/
theorem after_same_neighbor (cut : Fin P.length) (f g : VoronoiFace c)
    (hf : allowed f) (hg : allowed g) (hvf : v ∈ f.val) (hvg : v ∈ g.val)
    {x : Fin n} (hxf : x ∈ f.val) (hxg : x ∈ g.val)
    (hxv : x ≠ v) (hxcut : x ≠ P.vertex cut) :
    after P cut f ↔ after P cut g := by
  obtain ⟨i, rfl⟩ := P.face_complete f hf hvf
  obtain ⟨j, rfl⟩ := P.face_complete g hg hvg
  rw [after_face, after_face]
  have hi := i.isLt
  have hj := j.isLt
  rcases face_other_vertices P i hxf hxv with hxi | hxi
  · have hki : cut.val ≠ i.val := by
      intro he
      have he' : cut = ⟨i.val, by omega⟩ := Fin.ext he
      exact hxcut (hxi.trans (congrArg P.vertex he').symm)
    rcases face_other_vertices P j hxg hxv with hxj | hxj
    · have hij := congrArg Fin.val (P.vertex.injective (hxi.symm.trans hxj))
      dsimp at hij
      omega
    · have hij := congrArg Fin.val (P.vertex.injective (hxi.symm.trans hxj))
      dsimp at hij
      omega
  · have hki : cut.val ≠ i.val+1 := by
      intro he
      have he' : cut = ⟨i.val+1, by omega⟩ := Fin.ext he
      exact hxcut (hxi.trans (congrArg P.vertex he').symm)
    rcases face_other_vertices P j hxg hxv with hxj | hxj
    · have hij := congrArg Fin.val (P.vertex.injective (hxi.symm.trans hxj))
      dsimp at hij
      omega
    · have hij := congrArg Fin.val (P.vertex.injective (hxi.symm.trans hxj))
      dsimp at hij
      omega

theorem face_last_edge {r : ℝ} (h : NormalizedCover c r) (i : Fin (P.length-1)) :
    (P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩, v) ∈
      directedEdges (positiveTriangle (P.face i)) := by
  have hb : P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩ ∈
      (positiveTriangle (P.face i)).vertices := by
    rw [positiveTriangle_vertices, P.face_vertices]
    simp
  have hab : P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩ ≠
      P.vertex ⟨i.val, by have hi := i.isLt; omega⟩ := by
    intro he
    have hh := congrArg Fin.val (P.vertex.injective he)
    dsimp at hh
    omega
  exact (following_edges (positiveTriangle_valid h _) (P.face_direction i) hb
    (P.vertex_ne _) hab).2

/-- The two sides of a selected radial edge are named by its original
face orientation, with no independent orientation choice at the other
endpoint of the cut. -/
theorem after_iff_direction {r : ℝ} (h : NormalizedCover c r)
    (cut : Fin P.length) (f : VoronoiFace c) (hf : allowed f)
    (hvf : v ∈ f.val) (hcut : P.vertex cut ∈ f.val) :
    after P cut f ↔ (v, P.vertex cut) ∈ directedEdges (positiveTriangle f) := by
  obtain ⟨i, rfl⟩ := P.face_complete f hf hvf
  rw [after_face]
  have hi := i.isLt
  rcases face_other_vertices P i hcut (P.vertex_ne cut) with he | he
  · have hk := P.vertex.injective he
    have hkv := congrArg Fin.val hk
    dsimp at hkv
    constructor
    · intro _
      simpa only [hk] using P.face_direction i
    · intro _
      omega
  · have hk := P.vertex.injective he
    have hkv := congrArg Fin.val hk
    dsimp at hkv
    have hreverse : (P.vertex cut,v) ∈ directedEdges (positiveTriangle (P.face i)) := by
      simpa only [hk] using face_last_edge P h i
    constructor
    · intro hkBefore
      omega
    · intro hforward
      exact False.elim (CentralPatch.CentralPatchIncidence.positive_no_reverse h _ hforward hreverse)

theorem before_face_exists (cut : Fin P.length) (hk : 0 < cut.val) :
    ∃ f : VoronoiFace c, allowed f ∧ v ∈ f.val ∧ P.vertex cut ∈ f.val ∧ ¬ after P cut f := by
  let i : Fin (P.length-1) := ⟨cut.val-1, by have hh := cut.isLt; omega⟩
  have hnext : (⟨i.val+1, by have hi := i.isLt; omega⟩ : Fin P.length) = cut :=
    Fin.ext (by dsimp [i]; omega)
  refine ⟨P.face i, P.face_allowed i, ?_, ?_, ?_⟩
  · rw [P.face_vertices]; simp
  · rw [P.face_vertices, hnext]; simp
  · rw [after_face]
    dsimp [i]
    omega

theorem after_face_exists (cut : Fin P.length) (hk : cut.val+1 < P.length) :
    ∃ f : VoronoiFace c, allowed f ∧ v ∈ f.val ∧ P.vertex cut ∈ f.val ∧ after P cut f := by
  let i : Fin (P.length-1) := ⟨cut.val, by omega⟩
  refine ⟨P.face i, P.face_allowed i, ?_, ?_, ?_⟩
  · rw [P.face_vertices]; simp
  · rw [P.face_vertices]
    change P.vertex cut ∈ {v,P.vertex cut,P.vertex ⟨i.val+1, by have hi := i.isLt; omega⟩}
    simp
  · exact (after_face P cut i).mpr le_rfl

/-- The first boundary edge always belongs to the first side of an
interior cut; the last boundary edge belongs to the second side. -/
theorem initial_side (cut : Fin P.length) (hk : 0 < cut.val)
    (f : VoronoiFace c) (hf : allowed f) (hvf : v ∈ f.val) (hfirst : first ∈ f.val) :
    ¬ after P cut f := by
  obtain ⟨i, rfl⟩ := P.face_complete f hf hvf
  have hfirstv : first ≠ v := by
    rw [← P.first_eq]
    exact P.vertex_ne _
  rcases face_other_vertices P i hfirst hfirstv with he | he
  · have hh := congrArg Fin.val (P.vertex.injective (P.first_eq.trans he))
    dsimp at hh
    rw [after_face]
    omega
  · have hh := congrArg Fin.val (P.vertex.injective (P.first_eq.trans he))
    dsimp at hh
    omega

theorem terminal_side (cut : Fin P.length) (hk : cut.val+1 < P.length)
    (f : VoronoiFace c) (hf : allowed f) (hvf : v ∈ f.val) (hlast : last ∈ f.val) :
    after P cut f := by
  obtain ⟨i, rfl⟩ := P.face_complete f hf hvf
  have hlastv : last ≠ v := by
    rw [← P.last_eq]
    exact P.vertex_ne _
  have hi := i.isLt
  rcases face_other_vertices P i hlast hlastv with he | he
  · have hh := congrArg Fin.val (P.vertex.injective (P.last_eq.trans he))
    dsimp at hh
    omega
  · have hh := congrArg Fin.val (P.vertex.injective (P.last_eq.trans he))
    dsimp at hh
    rw [after_face]
    omega

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
