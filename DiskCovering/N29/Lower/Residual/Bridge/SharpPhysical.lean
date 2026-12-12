module

public import DiskCovering.N29.Lower.Residual.Bridge.SharpCone

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf (support_count_of_profile)
open DiskCovering.N29.Lower.Residual.Receiver (budget)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.ShellCone DiskCovering.N29.Lower.Classification.EightShellCone Set
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

/-- One original site order has forward lifts, the exact 17 owner cone payments
at scale 3609/800, the multiplicity count and the original block identity. -/
theorem original (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o ∧
      NineGeometry d v a ∧ (∀ i,0≤(a i).val) ∧ 8≤(Finset.univ.image o).card ∧
      (∀ Y : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity Y Q d v) ∧
      ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤
        Real.arcsin (2/(DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d y)) := by
  let O := positiveOwners d
  let Good := fun (m : ℕ) (w : Fin n→Point) (ρ : ℝ) (v o : Fin m→Fin n) =>
    ∃ α : Lifts m,NineGeometry w v α ∧ (∀ i,0≤(α i).val) ∧ Real.pi≤credit O w ρ o α
  have sz : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9 := P.size_eq.symm.trans hs
  have closed (v o : Fin 9→Fin n) : IsClosed {s : (Fin n→Point)×ℝ | Good 9 s.1 s.2 v o} := by
    let E := ((Fin n→Point)×ℝ)×Lifts 9
    let Y := {z : E | NineGeometry z.1.1 v z.2 ∧ (∀ i,0≤(z.2 i).val) ∧ Real.pi≤credit O z.1.1 z.1.2 o z.2}
    have ap (j : Fin n) : Continuous (fun z : E => aperture (z.1.1 j) z.1.2) := by
      apply Real.continuous_arcsin.comp
      apply Continuous.div
      · fun_prop
      · fun_prop [length,sqNorm]
      · intro s;exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right _ _)).ne'
    have coord (i : Fin 9) : Continuous (fun z : E => (z.2 i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    have part (j : ↥O) : Continuous (fun z : E =>
        ∑ i∈Finset.univ.filter (fun i => o i=j.val),max ((z.2 i).val) 0/2) := by
      apply continuous_finsetSum
      intro i _
      exact ((coord i).max continuous_const).div_const _
    have cost : Continuous (fun z : E => credit O z.1.1 z.1.2 o z.2) := by
      unfold credit
      exact continuous_finsetSum _ (fun j _ => (part j).min (ap j.val))
    have nonneg : IsClosed {z : E | ∀ i : Fin 9,0≤(z.2 i).val} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (coord i))
    have yc : IsClosed Y := (geometry_closed v).inter (nonneg.inter (isClosed_le continuous_const cost))
    have eq : {s : (Fin n→Point)×ℝ | Good 9 s.1 s.2 v o}=Prod.fst '' Y := by
      ext s
      constructor
      · rintro ⟨a,geo⟩;exact ⟨(s,a),geo,rfl⟩
      · rintro ⟨⟨s,a⟩,geo,rfl⟩;exact ⟨a,geo⟩
    rw [eq];exact isClosedMap_fst_of_compactSpace _ yc
  obtain ⟨v,o,_,L,_,_,many,disk,a,G,positive,budget⟩ := original_cycle_with_geometry A hu
    (by
      calc
        n = 29 := hn
        _ < _ := by rw [hb,T.eleven]; decide) sz (fun _ o => 8≤(Finset.univ.image o).card)
    (fun m w ρ v o => (∀ Y : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity Y Q w v) ∧ Good m w ρ v o)
    (fun v o => by
      have all : IsClosed {s : (Fin n→Point)×ℝ | ∀ Y : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity Y Q s.1 v} := by
        rw [Set.ofPred_forall];exact isClosed_iInter (fun Y => DiskCovering.N29.Lower.Classification.BlockStokes.closed Y Q v)
      exact all.inter (closed v o))
    (by
      intro ε e C root V ha small hf hQ hd _
      have bind := block_shell_labels ha C (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith) hf root
      have size : V.size=9 := by
        change (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card=9 at sz
        rw [←hQ,bind,←V.size_eq_shell_card] at sz
        exact sz
      let : NeZero n := ⟨by have := root.val.isLt;omega⟩
      have B : (unitBoundaryCells e).card=17 := by rwa [ha.boundary_labels]
      let α : Lifts V.size := fun i => ⟨delta V i,abs_le.mp
        ((Geometry.Basic.SignedAngle.abs_value _ _).le.trans (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2)⟩
      have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one ha.normalized (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith)
        C (originalBlock_subset root) V (fun f hf i hi => DiskCovering.N29.Lower.Classification.ShellCone.exterior_far ha.normalized
          (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith) root hd hf hi)
      simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at wind
      have pos := B15.Classification.FifteenPositiveCaps.sample_nine_positive ha.normalized C root hd V small (by omega) size
      refine ⟨support_count_of_profile V ((support_profile ha.normalized C root hd V small).2.2.1 B size),
        fun Y => hQ ▸ DiskCovering.N29.Lower.Classification.BlockStokes.sample ha.normalized root V Y hf,α,
        ⟨by simpa only [α,delta,one_mul] using (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind,
          fun _ => Geometry.Basic.SignedAngle.cross_value _ _,fun _ => Geometry.Basic.SignedAngle.gram_value _ _⟩,fun i => (pos i).le,?_⟩
      have measured := sample_credit ha.normalized C root hd V small
      change Real.pi≤credit (positiveOwners d) e _ V.support α
      rw [←ha.boundary_labels]
      unfold credit
      apply measured.trans_eq
      apply Finset.sum_congr rfl
      intro j _
      have eq (i : Fin V.size) : supportOwner V i=j ↔ V.support i=j.val := Subtype.ext_iff
      rw [Finset.filter_congr_decidable Finset.univ (fun i => supportOwner V i=j) _]
      simp only [eq,α])
  refine ⟨v,o,a,L,G,positive,many,disk,fun y hy => ?_⟩
  exact (cone_payment L.2.2.1 positive G.1 budget y hy).trans (sharp M hu y hy)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
