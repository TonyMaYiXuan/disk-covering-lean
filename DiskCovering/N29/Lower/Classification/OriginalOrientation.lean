module

public import DiskCovering.N29.Lower.Classification.OriginalFilling
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open Set Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

abbrev LabelTriple (n : ℕ) := Fin n × Fin n × Fin n
def toTriangle {n : ℕ} (t : LabelTriple n) : Triangle (Fin n) := ⟨t.1,t.2.1,t.2.2⟩
def tripleEdges {n : ℕ} (t : LabelTriple n) := directedEdges (toTriangle t)

def IsLabelOrientation {n : ℕ} (K : DiagramLabels n) (a : ↥K.1 → LabelTriple n) : Prop :=
  (∀ f, (toTriangle (a f)).vertices = f.val ∧ (a f).1 ≠ (a f).2.1 ∧
    (a f).1 ≠ (a f).2.2 ∧ (a f).2.1 ≠ (a f).2.2) ∧
  (∀ f g e, e ∈ tripleEdges (a f) → e ∈ tripleEdges (a g) → f=g) ∧
  boundaryEdges Finset.univ (fun f => tripleEdges (a f)) = K.2

abbrev Orientation {n : ℕ} (K : DiagramLabels n) :=
  {a : ↥K.1 → LabelTriple n // IsLabelOrientation K a}

def tripleArea {n : ℕ} (d : Fin n → Point) (t : LabelTriple n) :=
  orient (d t.1) (d t.2.1) (d t.2.2)

private theorem gp_orientation {n : ℕ} {e : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (hr : ρ < 1/2) :
    ∃ a : Orientation (voronoiFaces e,rimPairs C), ∀ f, 0 ≤ tripleArea e (a.val f) := by
  let a := fun f : VoronoiFace e => ((positiveTriangle f).a,(positiveTriangle f).b,(positiveTriangle f).c)
  refine ⟨⟨a,?_,?_,?_⟩,fun f => (positiveTriangle_positive h f).le⟩
  · intro f
    have hv := positiveTriangle_valid h f
    exact ⟨positiveTriangle_vertices f,hv.1.1,hv.2.2.1.symm,hv.2.1.1⟩
  · intro f g e' hf hg
    exact directed_edge_unique h f g e' hf hg
  · exact Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hr

theorem Recurs.original_orientation {M n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (freq : Recurs d mark r K) (h : CappedMinimum M n r d) :
    ∃ a : Orientation K, ∀ f, 0 < tripleArea d (a.val f) := by
  let X : Set (Fin n → Point) := ⋃ a : Orientation K, ⋂ f : ↥K.1,
    {e | 0 ≤ tripleArea e (a.val f)}
  have closed : IsClosed X := by
    apply isClosed_iUnion_of_finite
    intro a
    apply isClosed_iInter
    intro f
    exact isClosed_le continuous_const (by fun_prop [tripleArea,orient,cross,Geometry.Basic.vsub])
  have hz := freq.at_original closed (by
    intro e C ε ha hh hF hR
    have hex : ∃ a : Orientation K, ∀ f, 0 ≤ tripleArea e (a.val f) := by
      have hk : (voronoiFaces e,rimPairs C)=K := Prod.ext hF hR
      rw [← hk]
      exact gp_orientation ha.normalized C hh
    obtain ⟨a,ht⟩ := hex
    exact mem_iUnion.mpr ⟨a,mem_iInter.mpr ht⟩)
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  refine ⟨a,fun f => ?_⟩
  obtain ⟨he,hab,hac,hbc⟩ := a.property.1 f
  have he' : ({(a.val f).1,(a.val f).2.1,(a.val f).2.2} : Finset (Fin n)) = f.val := he
  have ma : (a.val f).1 ∈ f.val := by rw [← he']; simp
  have mb : (a.val f).2.1 ∈ f.val := by rw [← he']; simp
  have mc : (a.val f).2.2 ∈ f.val := by rw [← he']; simp
  obtain ⟨_,_,_,_,_,_,hne⟩ := freq.physical_triangle h f.property ma mb mc hab hac hbc
  exact lt_of_le_of_ne (mem_iInter.mp ha f) (Ne.symm hne)

/-- Stokes for any antisymmetric edge functional on the *original*
labels. In particular this fixes the sign of the physical shoelace sum. -/
theorem Orientation.integral {n : ℕ} {K : DiagramLabels n} (a : Orientation K)
    (v : Fin n × Fin n → ℝ) (hv : ∀ e, v e + v e.swap = 0) :
    (∑ f, ∑ e ∈ tripleEdges (a.val f), v e) = ∑ e ∈ K.2,v e := by
  rw [← a.property.2.2]
  exact sum_faces_eq_boundary Finset.univ (fun f => tripleEdges (a.val f)) v
    (fun f _ g _ e => a.property.2.1 f g e) (fun e _ => hv e)

end
end DiskCovering.N29.Lower.Classification
