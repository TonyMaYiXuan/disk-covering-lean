module

public import DiskCovering.N29.Lower.Classification.SupportMultiplicity
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Orientation Rim positiveOwners profile_budget repeated singles)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N29.Lower.Classification.ShellCone B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

def multiplicity {n k : ℕ} (O : Finset (Fin n)) (o : Fin k→Fin n) (i : ↥O) :=
  (Finset.univ.filter (fun j => o j=i.val)).card
def enough (s j : ℕ) : Prop := 17945419<2076875*s+3263750*j
instance (s j : ℕ) : Decidable (enough s j) := by unfold enough;infer_instance
def Supply {n k : ℕ} (O : Finset (Fin n)) (o : Fin k→Fin n) : Prop :=
  enough (singles (multiplicity O o)).card (repeated (multiplicity O o)).card

theorem sample {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ) (C : BoundaryCycle e)
    (root : InteriorVertex e) (P : Data e (originalBlock root)) (hd : deepSites e⊆originalBlock root)
    (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ≤1) (size : (unitBoundaryCells e).card=16) : Supply (unitBoundaryCells e) P.support := by
  have bill:=profile_budget h C root hd P small DiskCovering.N29.Lower.Classification.ShellPrice.profile16 (by norm_num) DiskCovering.N29.Lower.Classification.ShellPrice.profile16_check
  have eq : mult P=multiplicity (unitBoundaryCells e) P.support := by
    funext i
    unfold mult multiplicity
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact Subtype.ext_iff
  rw [size,eq] at bill
  let s:=(singles (multiplicity (unitBoundaryCells e) P.support)).card
  let j:=(repeated (multiplicity (unitBoundaryCells e) P.support)).card
  change (1+(31/50:ℚ):ℝ)*Real.pi≤(s:ℝ)*(3323/10000:ℚ)+(j:ℝ)*(2611/5000:ℚ)+
    (31/50:ℚ)*(16:ℕ)*(DiskCovering.N29.Lower.Classification.ShellPrice.angleCap:ℝ) at bill
  norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at bill
  have pi:=Real.pi_gt_d6
  have strict : (17945419:ℝ)<2076875*(s:ℝ)+3263750*(j:ℝ) := by linarith only [pi,bill]
  change 17945419<2076875*s+3263750*j
  exact_mod_cast strict

theorem original {n k : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {K : DiagramLabels n}
    {Q : Finset (Fin n)} (A : Autonomous d mark r K Q) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=16) (attach : n<(positiveOwners d).card+Q.card+4)
    (size : (shell Q (positiveOwners d) K.1).card=k) :
    ∃ v o : Fin k→Fin n,NineLabels (shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧
      Supply (positiveOwners d) o ∧ ∀ T : Orientation K,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v := by
  have get:=original_cycle_with_geometry A cap attach size (fun _ o => Supply (positiveOwners d) o)
    (fun _ w _ v _ => ∀ T : Orientation K,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q w v) (by
      intro v o
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun T => DiskCovering.N29.Lower.Classification.BlockStokes.closed T Q v)) (by
      intro ε e C root P ha small faces same hd _
      refine ⟨?_,fun T => same ▸ DiskCovering.N29.Lower.Classification.BlockStokes.sample ha.normalized root P T faces⟩
      rw [←ha.boundary_labels]
      exact sample ha.normalized C root P hd small (by rwa [ha.boundary_labels]))
  obtain ⟨v,o,_,L,_,_,roles,stokes⟩:=get
  exact ⟨v,o,L,roles,stokes⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
