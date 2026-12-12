module

public import DiskCovering.N12.Lower.Classification.Angles
public import DiskCovering.N12.Lower.Classification.LegalDisk
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree

@[expose] public section

/-!
# Literal triples for all actual faces

The list indexes the complete actual Voronoi-face subtype bijectively.
Each row is sorted only after the same boundary-first vertex bijection is
applied.  The inverse face bijection is retained for geometry and energy:
it identifies the single physical witness belonging to each finite row.
-/

namespace DiskCovering.N12.Lower.Classification.ActualCoverData
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.FiniteComplex.FiniteLinkEuler

noncomputable section

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

abbrev F : ℕ := D.faces.card

def faceEnum : Fin D.F ≃ D.Face := D.faces.equivFin.symm

def faceLabels (f : D.Face) : Fin 3 ↪o Fin (D.B+D.I) :=
  (D.labeledFace f).orderEmbOfFin (D.labeledFace_card f)

theorem faceLabels_mem (f : D.Face) (i : Fin 3) :
    D.faceLabels f i ∈ D.labeledFace f :=
  (D.labeledFace f).orderEmbOfFin_mem (D.labeledFace_card f) i

theorem mem_iff_faceLabels (f : D.Face) (i : Fin (D.B+D.I)) :
    i ∈ D.labeledFace f ↔
      i = D.faceLabels f 0 ∨ i = D.faceLabels f 1 ∨ i = D.faceLabels f 2 := by
  classical
  constructor
  · intro hi
    have hmem : i ∈ Finset.univ.image (D.faceLabels f) := by
      unfold faceLabels
      rw [Finset.image_orderEmbOfFin_univ]
      exact hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    fin_cases k <;> simp
  · intro hi
    rcases hi with rfl | rfl | rfl <;> exact D.faceLabels_mem f _

def faceRow (f : D.Face) : DiskCovering.N12.Lower.Energy.Metric.Face :=
  ⟨(D.faceLabels f 0).val, (D.faceLabels f 1).val, (D.faceLabels f 2).val⟩

theorem faceRow_sorted (f : D.Face) :
    (D.faceRow f).a < (D.faceRow f).b ∧
    (D.faceRow f).b < (D.faceRow f).c ∧ (D.faceRow f).c < D.B+D.I := by
  exact ⟨(D.faceLabels f).strictMono (by decide : (0 : Fin 3) < 1),
    (D.faceLabels f).strictMono (by decide : (1 : Fin 3) < 2),
    (D.faceLabels f 2).isLt⟩

theorem mem_faceRow (f : D.Face) (i : Fin (D.B+D.I)) :
    i.val ∈ faceVertices (D.faceRow f) ↔ D.labels i ∈ f.val := by
  rw [← D.mem_labeledFace, D.mem_iff_faceLabels]
  simp only [faceVertices, faceRow, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

theorem faceRow_injective : Function.Injective D.faceRow := by
  intro f g hfg
  apply D.labeledFace_injective
  ext i
  rw [D.mem_labeledFace, D.mem_labeledFace,
    ← D.mem_faceRow f i, ← D.mem_faceRow g i, hfg]

theorem faceRow_card (f : D.Face) : (faceVertices (D.faceRow f)).card = 3 := by
  have h := D.faceRow_sorted f
  have h01 := ne_of_lt h.1
  have h12 := ne_of_lt h.2.1
  have h02 := ne_of_lt (h.1.trans h.2.1)
  simp [faceVertices, h01, h02, h12]

def faceRows : List DiskCovering.N12.Lower.Energy.Metric.Face := List.ofFn (fun i : Fin D.F => D.faceRow (D.faceEnum i))

theorem faceRows_length : D.faceRows.length = D.F := by simp [faceRows]

def faceSlot : Fin D.faceRows.length ≃ D.Face :=
  (finCongr D.faceRows_length).trans D.faceEnum

theorem faceRows_get (i : Fin D.faceRows.length) :
    D.faceRows.get i = D.faceRow (D.faceSlot i) := by
  exact List.get_ofFn (fun k : Fin D.F => D.faceRow (D.faceEnum k)) i

theorem containsVertex_iff (i : Fin D.faceRows.length) (v : Fin (D.B+D.I)) :
    containsVertex D.faceRows i v.val ↔ D.labels v ∈ (D.faceSlot i).val := by
  unfold containsVertex
  rw [D.faceRows_get]
  exact D.mem_faceRow (D.faceSlot i) v

theorem faceRows_sorted : ∀ f ∈ D.faceRows,
    f.a < f.b ∧ f.b < f.c ∧ f.c < D.B+D.I := by
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact D.faceRow_sorted _

theorem faceRows_nodup : D.faceRows.Nodup := by
  apply List.nodup_ofFn.mpr
  exact D.faceRow_injective.comp D.faceEnum.injective

theorem faceRows_get_card (i : Fin D.faceRows.length) :
    (faceVertices (D.faceRows.get i)).card = 3 := by
  rw [D.faceRows_get]
  exact D.faceRow_card _

theorem faceRows_get_vertices_injective :
    Function.Injective (fun i : Fin D.faceRows.length => faceVertices (D.faceRows.get i)) := by
  intro i j hij
  apply D.faceSlot.injective
  apply Subtype.ext
  ext v
  have h := Finset.ext_iff.mp hij (D.labels.symm v).val
  change containsVertex D.faceRows i (D.labels.symm v).val ↔
    containsVertex D.faceRows j (D.labels.symm v).val at h
  simpa only [D.containsVertex_iff, Equiv.apply_symm_apply] using h

def diagram (ht : target ≤ 4/11) : RadialDiagram D.prepared.center D.ρ :=
  ⟨D.prepared.normalizedCover, by have h := D.below_target; linarith, D.cycle⟩

theorem faceRows_euler (ht : target ≤ 4/11) :
    D.faceRows.length+D.B+2 = 2*(D.B+D.I) := by
  have h := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count D.cycle) D.prepared.normalizedCover
    (D.diagram ht).radius_lt_half
  rw [D.faceRows_length, D.boundary_add_interior]
  exact h

/-- Exact witness attached to each row in its finite list position. -/
def rowWitness (i : Fin D.faceRows.length) : Point := D.metricWitness (D.faceSlot i)

theorem rowWitness_rods (i : Fin D.faceRows.length) {v : Fin (D.B+D.I)}
    (hv : containsVertex D.faceRows i v.val) :
    sqDist (D.rowWitness i) (D.metricCenter v) ≤ D.ρ^2 := by
  apply D.metricWitness_rods
  exact (D.mem_labeledFace (D.faceSlot i) v).2 ((D.containsVertex_iff i v).1 hv)


end
end DiskCovering.N12.Lower.Classification.ActualCoverData
