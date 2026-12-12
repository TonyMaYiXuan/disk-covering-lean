module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.DirectedBoundary

@[expose] public section

/-! The mod-two boundary and the reduced positive directed boundary of one
actual face subset have the same undirected edge support. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open DiskCovering
open Geometry.UnitDiskVoronoi
open scoped BigOperators

noncomputable section

private theorem actual_face_no_reverse {m : ℕ} {centers : Fin m → Point}
    (f : ActualFace centers) (e : Fin m × Fin m) (he : e ∈ f.positiveEdges) :
    e.swap ∉ f.positiveEdges := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let c := f.positiveThird
  have hd := f.positive_labels
  have hab : a ≠ b := hd.1
  have hbc : b ≠ c := hd.2.1
  have hac : a ≠ c := hd.2.2.1
  have he' : e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
    simpa [ActualFace.positiveEdges,a,b,c] using he
  rcases he' with h | h | h <;> subst e <;>
    simp [ActualFace.positiveEdges,a,b,c,hab,hab.symm,hbc,hbc.symm,hac,hac.symm]

/-- Parity of the genuine unordered face edges is one exactly when one
direction survives cancellation in the very same positive face boundary. -/
theorem actualSide_mod_boundary_support {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (e : ActualEdge centers) :
    (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔
      (actualEdgeSrc e,actualEdgeDst e) ∈ actualDirectedBoundary faces ∨
        (actualEdgeDst e,actualEdgeSrc e) ∈ actualDirectedBoundary faces := by
  classical
  let u := actualEdgeSrc e
  let v := actualEdgeDst e
  let p := faces.filter (fun f => (u,v) ∈ f.positiveEdges)
  let q := faces.filter (fun f => (v,u) ∈ f.positiveEdges)
  let E := actualDirectedBoundary faces
  have hne : u ≠ v := actualEdge_ne e
  have hface (f : ActualFace centers) :
      e.val ∈ f.linkTriangle.edges ↔
        (u,v) ∈ f.positiveEdges ∨ (v,u) ∈ f.positiveEdges := by
    rw [←actualEdge_endpoints e, f.linkTriangle_edge]
    simpa [u,v,hne] using (f.positive_edge_iff_pair (u,v) hne).symm
  have hpiece (f : ActualFace centers) :
      actualEdgeFaceBoundary f e =
        (if (u,v) ∈ f.positiveEdges then (1 : ZMod 2) else 0) +
          (if (v,u) ∈ f.positiveEdges then 1 else 0) := by
    by_cases hp : (u,v) ∈ f.positiveEdges
    · have hq : (v,u) ∉ f.positiveEdges := actual_face_no_reverse f (u,v) hp
      simp [actualEdgeFaceBoundary,hface,hp,hq]
    · by_cases hq : (v,u) ∈ f.positiveEdges <;>
        simp [actualEdgeFaceBoundary,hface,hp,hq]
  have hpsum : (∑ f ∈ faces, if (u,v) ∈ f.positiveEdges then (1 : ZMod 2) else 0) =
      (p.card : ZMod 2) := by simp [p]
  have hqsum : (∑ f ∈ faces, if (v,u) ∈ f.positiveEdges then (1 : ZMod 2) else 0) =
      (q.card : ZMod 2) := by simp [q]
  have hsum : (∑ f ∈ faces, actualEdgeFaceBoundary f e) =
      (p.card : ZMod 2)+(q.card : ZMod 2) := by
    calc
      _ = ∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ZMod 2) else 0) +
          (if (v,u) ∈ f.positiveEdges then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro f _
        exact hpiece f
      _ = _ := by rw [Finset.sum_add_distrib,hpsum,hqsum]
  have hp : p.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (u,v)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hq : q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (v,u)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hpedge : (u,v) ∈ actualDirectedEdges faces ↔ p.card = 1 := by
    constructor
    · intro h
      obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp h
      have hp' : 0 < p.card := Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hfe⟩⟩
      omega
    · intro h
      obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      have hf' := Finset.mem_filter.mp hf
      exact Finset.mem_biUnion.mpr ⟨f,hf'.1,hf'.2⟩
  have hqedge : (v,u) ∈ actualDirectedEdges faces ↔ q.card = 1 := by
    constructor
    · intro h
      obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp h
      have hq' : 0 < q.card := Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hfe⟩⟩
      omega
    · intro h
      obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < q.card)
      have hf' := Finset.mem_filter.mp hf
      exact Finset.mem_biUnion.mpr ⟨f,hf'.1,hf'.2⟩
  have hsupport : ((u,v) ∈ E ∨ (v,u) ∈ E) ↔
      (p.card = 1 ∧ q.card = 0) ∨ (q.card = 1 ∧ p.card = 0) := by
    simp only [E,actualDirectedBoundary,Finset.mem_filter,Prod.swap,hpedge,hqedge]
    omega
  have hp01 : p.card = 0 ∨ p.card = 1 := by omega
  have hq01 : q.card = 0 ∨ q.card = 1 := by omega
  have htwo : (1 : ZMod 2)+1 = 0 := by decide +kernel
  change (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔ (u,v) ∈ E ∨ (v,u) ∈ E
  rw [hsum,hsupport]
  rcases hp01 with hp0 | hp1
  · rcases hq01 with hq0 | hq1
    · simp [hp0,hq0]
    · simp [hp0,hq1]
  · rcases hq01 with hq0 | hq1
    · simp [hp1,hq0]
    · simp [hp1,hq1,htwo]

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
