module

public import DiskCovering.N29.Lower.Residual.Bridge.Leaf
public import DiskCovering.N29.Lower.Classification.SupportMultiplicity

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (only_shell_support)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

theorem support_count_of_profile {n : ℕ} {e : Fin n→Point} {Q : Finset (Fin n)} (G : Data e Q)
    (h : (singles (Classification.ShellCone.mult G)).card+2*(repeated (Classification.ShellCone.mult G)).card=9 ∧
      (repeated (Classification.ShellCone.mult G)).card≤1) : 8≤(Finset.univ.image G.support).card := by
  let a := singles (Classification.ShellCone.mult G)
  let b := repeated (Classification.ShellCone.mult G)
  have dis : Disjoint a b := Finset.disjoint_left.mpr (fun i hi hj => by
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    omega)
  have sub : (a∪b).image Subtype.val ⊆ Finset.univ.image G.support := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have pos : 0<Classification.ShellCone.mult G i := by
      rcases Finset.mem_union.mp hi with h|h <;> have H := (Finset.mem_filter.mp h).2 <;> omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val (Finset.mem_filter.mp hj).2⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_union_of_disjoint dis] at H
  change a.card+2*b.card=9 ∧ b.card≤1 at h
  omega

/-- Any actual nine-shell patch in the B17 domain has at least eight
different original supporting owners. This comparison applies to the
supplied physical patch, independently of its start and orientation. -/
theorem eight_supporters {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=17) (hs : P.size=9) :
    8≤(Finset.univ.image P.supporter).card := by
  have qt := A.ten
  have sh : (shell Q (positiveOwners d) D.labels.1).card=9 := by
    change (ownerShell _ _ _).card=9
    rw [←P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective]
    simp [hs]
  have named := original_nine_with_pred A hu (by omega) sh (fun _ o => 8≤(Finset.univ.image o).card)
  obtain ⟨v,o,α,L,_,_,eight⟩ := named (by
    intro ε e C root G sample small faces block hd _
    have hρ : r+2*ε<1/2 := by norm_num [Classification.ShellPrice.q] at small; linarith
    have B : (unitBoundaryCells e).card=17 := by rw [sample.boundary_labels,hb]
    have bind := block_shell_labels sample C hρ faces root
    have size : G.size=9 := by
      change (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card=9 at sh
      rw [←block,bind,←G.size_eq_shell_card] at sh
      exact sh
    exact support_count_of_profile G ((support_profile sample.normalized C root hd G small).2.2.1 B size))
  have vq (i : Fin 9) : v i∈Q := (Finset.mem_filter.mp
    (show v i∈shell Q (positiveOwners d) D.labels.1 from L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have pq (j : Fin P.size) : P.vertices j∈Q := (Finset.mem_filter.mp
    (show P.vertices j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) from
      P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ j))).1
  have subset : Finset.univ.image o ⊆ Finset.univ.image P.supporter := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    let f : Finset (Fin n) := {v i,v (finRotate 9 i),o i}
    have no : o i∉Q := fun h => Finset.disjoint_left.mp A.nonowners h (L.2.2.1 i)
    have ne := L.1.ne ((by decide : ∀ j : Fin 9,j≠finRotate 9 j) i)
    obtain ⟨j,eq⟩ := only_shell_support D A P ne (vq i) (vq _) (L.2.2.2 i) (by simp) (by simp)
      (fun h => no (h (by simp)))
    have mem : o i∈({P.vertices j,P.vertices (finRotate P.size j),P.supporter j}:Finset (Fin n)) :=
      eq ▸ (by simp [f] : o i∈f)
    have nn (k : Fin P.size) : o i≠P.vertices k := fun e => no (e.symm ▸ pq k)
    have same : o i=P.supporter j := by simpa [nn] using mem
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,same.symm⟩
  exact eight.trans (Finset.card_le_card subset)

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf
