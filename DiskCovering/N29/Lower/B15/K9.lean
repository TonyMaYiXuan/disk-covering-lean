module

public import DiskCovering.N29.Lower.B15.ShellAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open B18.K9.Classification.Eighteen.Chord (FaceArea Lifts NineGeometry NineLabels original_cycle_with_geometry)
open B18.Classification.Eighteen.Chord (q support)
open DiskCovering.N29.Lower.Classification (Approximation Autonomous DiagramLabels Rim block_shell_labels diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell)
open Geometry.Basic (cross dot length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Set
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section

theorem geometry_closed {n m : ℕ} (v : Fin m→Fin n) :
    IsClosed {p : ((Fin n→Point)×ℝ) × Lifts m | NineGeometry p.1.1 v p.2} := by
  unfold NineGeometry
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  apply IsClosed.inter
  · exact isClosed_iInter (fun i => isClosed_eq (by fun_prop [cross]) (by fun_prop [length,sqNorm]))
  · exact isClosed_iInter (fun i => isClosed_eq (by fun_prop [dot]) (by fun_prop [length,sqNorm]))

/-- The original nine-edge cycle and a caller-supplied property of its exact
two label maps survive the same compact extraction. Strict positive steps
at each approximant give nonnegative limiting angles on these labels. -/
theorem original_nine_positive_with {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (owners : (positiveOwners d).card ≤ 18) (hsize : (shell Q (positiveOwners d) K.1).card=9)
    (Pred : (m : ℕ) → (Fin n→Point) → ℝ → (Fin m→Fin n) → (Fin m→Fin n) → Prop)
    (closedPred : ∀ v o,IsClosed {z : (Fin n→Point)×ℝ | Pred 9 z.1 z.2 v o})
    (sample : ∀ {ε : ℝ} {e : Fin n→Point} (_C : BoundaryCycle e) (root : InteriorVertex e)
      (P : Data e (originalBlock root)), Approximation d e mark r ε →
      (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1 → voronoiFaces e=K.1 →
      originalBlock root=Q → deepSites e⊆originalBlock root →
      root.val∉shellSites e → Pred P.size e (r+2*ε) P.vertex P.support) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ (∀ i,0≤(a i).val) ∧ Pred 9 d r v o := by
  let Good := fun m (w : Fin n→Point) (v : Fin m→Fin n) =>
    ∃ α : Lifts m,NineGeometry w v α ∧ ∀ i,0≤(α i).val
  have closed (v : Fin 9→Fin n) : IsClosed {p : (Fin n→Point) × ℝ | Good 9 p.1 v} := by
    let Y := {z : ((Fin n→Point) × ℝ) × Lifts 9 | NineGeometry z.1.1 v z.2 ∧ ∀ i,0≤(z.2 i).val}
    have nonnegative : IsClosed {z : ((Fin n→Point) × ℝ) × Lifts 9 | ∀ i,0≤(z.2 i).val} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
    have hc : IsClosed Y := (geometry_closed v).inter nonnegative
    have eq : {p : (Fin n→Point) × ℝ | Good 9 p.1 v} = Prod.fst '' Y := by
      ext p
      constructor
      · rintro ⟨α,hα⟩; exact ⟨(p,α),hα,rfl⟩
      · rintro ⟨⟨p',α⟩,hα,rfl⟩; exact ⟨α,hα⟩
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ hc
  let Extra := fun m (w : Fin n→Point) (ρ : ℝ) (v o : Fin m→Fin n) => Pred m w ρ v o ∧ Good m w v
  have get := original_cycle_with_geometry A hu hattach hsize (fun _ _ => True) Extra
    (fun v o => (closedPred v o).inter (closed v))
    (by
      intro ε e C root P ha small hF hQ hd hs
      refine ⟨trivial,sample C root P ha small hF hQ hd hs,?_⟩
      let : NeZero n := ⟨by have := root.val.isLt; omega⟩
      have size : P.size=9 := by
        have bind := block_shell_labels ha C (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) hF root
        change (ownerShell Q (positiveOwners d) (diskEdges K.1)).card=9 at hsize
        rw [←hQ,bind,←P.size_eq_shell_card] at hsize
        exact hsize
      have bo : (unitBoundaryCells e).card ≤ 18 := by rwa [ha.boundary_labels]
      have forward := DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps.sample_nine_positive ha.normalized C root hd P small bo size
      let α (i : Fin P.size) : Icc (-Real.pi) Real.pi := ⟨DiskCovering.N29.Lower.Classification.EightShellCone.delta P i,by
        have abs : |DiskCovering.N29.Lower.Classification.EightShellCone.delta P i|≤Real.pi :=
          (Geometry.Basic.SignedAngle.abs_value _ _).le.trans (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2
        exact abs_le.mp abs⟩
      have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one ha.normalized (by
        norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) C (originalBlock_subset root) P
        (fun f hf i hi => DiskCovering.N29.Lower.Classification.ShellCone.exterior_far ha.normalized (by
          norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) root hd hf hi)
      simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at wind
      exact ⟨α,⟨by simpa only [α,DiskCovering.N29.Lower.Classification.EightShellCone.delta,one_mul] using
        (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind,
        fun _ => Geometry.Basic.SignedAngle.cross_value _ _,fun _ => Geometry.Basic.SignedAngle.gram_value _ _⟩,
        fun i => (forward i).le⟩)
  obtain ⟨v,o,_,labels,_,area,_,pred,α,geom,forward⟩ := get
  exact ⟨v,o,α,labels,geom,area,forward,pred⟩


theorem original_nine_positive {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n < (positiveOwners d).card+Q.card+4)
    (owners : (positiveOwners d).card ≤ 18) (hsize : (shell Q (positiveOwners d) K.1).card=9)
    (Pred : (m : ℕ) → (Fin m→Fin n) → (Fin m→Fin n) → Prop)
    (sample : ∀ {ε : ℝ} {e : Fin n→Point} (_C : BoundaryCycle e) (root : InteriorVertex e)
      (P : Data e (originalBlock root)), Approximation d e mark r ε →
      (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1 → voronoiFaces e=K.1 →
      originalBlock root=Q → deepSites e⊆originalBlock root →
      root.val∉shellSites e → Pred P.size P.vertex P.support) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ (∀ i,0≤(a i).val) ∧ Pred 9 v o := by
  exact original_nine_positive_with A hu hattach owners hsize (fun m _ _ v o => Pred m v o)
    (fun v o => by by_cases h : Pred 9 v o <;> simp [h]) sample

end
end DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
