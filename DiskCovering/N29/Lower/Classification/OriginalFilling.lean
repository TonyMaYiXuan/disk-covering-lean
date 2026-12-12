module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped Classical BigOperators
noncomputable section

/-- Edges of the chosen weak triangulation. A cocircular cell can have
extra empty-circle chords, so the incidence definition uses the fixed faces. -/
def diskEdges {n : ℕ} (F : FaceSet n) : FaceSet n :=
  F.biUnion (fun f => f.powersetCard 2)

def rimEdges {n : ℕ} (R : Finset (Fin n × Fin n)) : FaceSet n :=
  R.image (fun ij => {ij.1, ij.2})

def labelIncidence {n : ℕ} (E : FaceSet n) : Matrix (Fin n) (↥E) (ZMod 2) :=
  fun i e => if i ∈ e.val then 1 else 0

def labelBoundary {n : ℕ} (E : FaceSet n) (f : Finset (Fin n)) : ↥E → ZMod 2 :=
  fun e => if e.val ⊆ f then 1 else 0

def UniqueFilling {n : ℕ} (F E : FaceSet n) : Prop :=
  ∀ z : ↥E → ZMod 2, (labelIncidence E).mulVecLin z = 0 →
    ∃! a : ↥F → ZMod 2, (∑ f, a f • labelBoundary E f.val) = z

theorem normalized_edges {n : ℕ} {e : Fin n → Point} {ρ : ℝ}
    (C : BoundaryCycle e) (h : Geometry.Radial.RadialNormalization.NormalizedCover e ρ) (hρ : ρ < 1/2) :
    diskEdges (voronoiFaces e) = voronoiEdges e := by
  classical
  ext t
  simp only [diskEdges, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨f,hf,ht,h2⟩
    obtain ⟨_,p,hp⟩ := (mem_voronoiFaces_iff e f).mp hf
    exact (mem_voronoiEdges_iff e t).mpr ⟨h2,p,fun i hi => hp i (ht hi)⟩
  · intro ht
    have hj := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence C) h hρ t ht
    have hpos : 0 < ((voronoiFaces e).filter (fun f => t ⊆ f)).card := by
      rw [hj]
      split <;> decide
    obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f,(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2,
      ((mem_voronoiEdges_iff e t).mp ht).1⟩

private theorem normalized_filling {n : ℕ} {e : Fin n → Point} {ρ : ℝ}
    (h : Geometry.Radial.RadialNormalization.NormalizedCover e ρ) :
    UniqueFilling (voronoiFaces e) (voronoiEdges e) := by
  classical
  intro z hz
  have heq : labelIncidence (voronoiEdges e) =
      Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst := by
    ext i t
    simp only [labelIncidence,Geometry.FiniteComplex.FiniteCycleFilling.incidence,Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.mem_iff]
  have boundary (f : VoronoiFace e) :
      Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f = labelBoundary (voronoiEdges e) f.val := by
    funext t
    by_cases ht : t.val ⊆ f.val <;>
      simp [Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary, Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch, labelBoundary, ht]
  rw [heq] at hz
  simpa only [boundary] using Geometry.UnitDiskVoronoi.VoronoiCycleFilling.existsUnique_actual_filling h z hz

theorem Recurs.original_filling {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (h : Recurs d mark r K) : UniqueFilling K.1 (diskEdges K.1) := by
  obtain ⟨_,_,_,e,C,ha,hh,hF,_⟩ := h 1 zero_lt_one
  rw [← hF,normalized_edges C ha.normalized hh]
  exact normalized_filling ha.normalized

/-- The boundary of the sum of *all* retained faces is exactly the
original owner ring. Every even edge chain has a unique filling on these labels. -/
structure FilledLabels {n : ℕ} (K : DiagramLabels n) : Prop where
  unique : UniqueFilling K.1 (diskEdges K.1)
  rim_subset : rimEdges K.2 ⊆ diskEdges K.1
  whole : (∑ f : ↥K.1, labelBoundary (diskEdges K.1) f.val) =
    fun e => if e.val ∈ rimEdges K.2 then (1 : ZMod 2) else 0

theorem Recurs.filled_labels {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (h : Recurs d mark r K) (hb : 2 ≤ (positiveOwners d).card) :
    FilledLabels K := by
  classical
  refine ⟨h.original_filling,?_,?_⟩
  · obtain ⟨_,_,_,e,C,ha,hh,hF,hR⟩ := h 1 zero_lt_one
    have hcount : 2 ≤ C.count := by
      simpa only [C.count_eq_boundary_card,ha.boundary_labels] using hb
    rw [← hR,← hF,normalized_edges C ha.normalized hh]
    simpa only [rimEdges, rimPairs_image_eq_boundaryEdges C] using (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset C) hcount
  · funext e
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp e.property
    obtain ⟨hsub,h2⟩ := Finset.mem_powersetCard.mp he
    have hc := h.edge_incidence hf hsub h2
    change (K.1.filter (fun g => e.val ⊆ g)).card =
      (if e.val ∈ rimEdges K.2 then 1 else 2) at hc
    simp only [Finset.sum_apply,labelBoundary]
    rw [Finset.sum_coe_sort K.1 (fun g => if e.val ⊆ g then (1 : ZMod 2) else 0)]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hc]
    split <;> decide +kernel

end
end DiskCovering.N29.Lower.Classification
