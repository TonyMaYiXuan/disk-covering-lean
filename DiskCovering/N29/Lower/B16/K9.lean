module

public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes
public import DiskCovering.N29.Lower.B15.K9
public import DiskCovering.N29.Lower.B18.FanRoles
public import DiskCovering.N29.Lower.Classification.SupportMultiplicity
public import DiskCovering.N29.Lower.B18.K9.Cycle

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification
open DiskCovering.N29.Lower.Classification (Approximation Autonomous DiagramLabels Orientation Rim block_shell_labels cyclicEdges diskEdges normalized_edges onBlock ownerShell positiveOwners repeated support_profile)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralPatchBoundary B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators

private theorem injective_of_no_repeat {n : ℕ} {e : Fin n → Point}
    {Q : Finset (Fin n)} (P : Data e Q) (zero : (repeated (DiskCovering.N29.Lower.Classification.ShellCone.mult P)).card=0) :
    Function.Injective P.support := by
  have hem := Finset.card_eq_zero.mp zero
  intro i j he
  by_contra hn
  let L := DiskCovering.N29.Lower.Classification.ShellCone.supportOwner P
  have eq : L j=L i := Subtype.ext he.symm
  have sub : ({i,j}:Finset (Fin P.size)) ⊆ Finset.univ.filter (fun k => L k=L i) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k; simp
    · have hk' := Finset.mem_singleton.mp h
      subst k; simp [eq]
  have h2 : 2 ≤ DiskCovering.N29.Lower.Classification.ShellCone.mult P (L i) := by
    simpa [DiskCovering.N29.Lower.Classification.ShellCone.mult,L,hn] using Finset.card_le_card sub
  have mem : L i∈repeated (DiskCovering.N29.Lower.Classification.ShellCone.mult P) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩
  simp [hem] at mem

/-- Injectivity on the particular approximating oriented shell; this same
statement can be transported jointly with a marked central-star cost. -/
theorem sixteen_nine_sample {n : ℕ} {d e : Fin n→Point} {r ε : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (hb : (positiveOwners d).card=16)
    (K9 : (ownerShell Q (positiveOwners d) (diskEdges K.1)).card=9)
    (C : BoundaryCycle e) (root : InteriorVertex e) (P : Data e (originalBlock root))
    (sample : Approximation d e mark r ε) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1)
    (faces : voronoiFaces e=K.1) (block : originalBlock root=Q)
    (hd : deepSites e⊆originalBlock root) : Function.Injective P.support := by
  have hρ : r+2*ε<1/2 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith
  have B' : (unitBoundaryCells e).card=16 := by rw [sample.boundary_labels,hb]
  have K' : P.size=9 := by
    rw [←block,block_shell_labels sample C hρ faces root,←P.size_eq_shell_card] at K9
    exact K9
  exact injective_of_no_repeat P ((support_profile sample.normalized C root hd P small).2.1 B' K').2

/-- On the original nine-shell ring at B=16 the nine outside third
vertices are nine different physical owners. The order and signed area
are transported with those same labels. -/
theorem Autonomous.sixteen_nine {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n<(positiveOwners d).card+Q.card+4)
    (T : Orientation K) (B : (positiveOwners d).card=16) (K9 : (ownerShell Q (positiveOwners d) (diskEdges K.1)).card=9) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9),
      NineLabels (ownerShell Q (positiveOwners d) (diskEdges K.1)) (positiveOwners d) K.1 v o ∧
      NineGeometry d v a ∧ FaceArea d r Q.card v ∧ (∀ i,0≤(a i).val) ∧ Function.Injective o ∧
      B18.Classification.Eighteen.Marked.RingIncidence K.1 Q v ∧ DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v := by
  apply original_nine_positive_with A hu hattach (by omega) K9
    (fun _ e _ v o => Function.Injective o ∧ B18.Classification.Eighteen.Marked.RingIncidence K.1 Q v ∧ DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q e v)
  · intro v o
    by_cases io : Function.Injective o
    · by_cases inc : B18.Classification.Eighteen.Marked.RingIncidence K.1 Q v
      · simpa only [io,inc,true_and] using DiskCovering.N29.Lower.Classification.BlockStokes.closed T Q v
      · simp [inc]
    · simp [io]
  intro ε e C root P sample small faces block hd hs
  refine ⟨sixteen_nine_sample B K9 C root P sample small faces block hd,?_,block ▸ DiskCovering.N29.Lower.Classification.BlockStokes.sample sample.normalized root P T faces⟩
  intro edge he
  have hE : diskEdges K.1=voronoiEdges e := by
    rw [←faces,normalized_edges C sample.normalized (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith)]
  have he' : edge∈Geometry.CentralPatch.CentralPatchEuler.edges e (originalBlock root) := by
    simpa only [onBlock,hE,Geometry.CentralPatch.CentralPatchEuler.edges,block] using he
  have large := A.ten
  have cnt := Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence sample.normalized root hs hd
    (by rw [block]; omega) edge he'
  have hrim : Geometry.CentralPatch.CentralPatchEuler.boundaryPairs e (originalBlock root) = cyclicEdges P.vertex := by
    ext pair
    simp only [Geometry.CentralPatch.CentralPatchEuler.boundaryPairs, P.rim_complete, Finset.image_image,
      cyclicEdges, Finset.mem_image, Function.comp_apply]
  have hrimQ : Geometry.CentralPatch.CentralPatchEuler.boundaryPairs e Q = cyclicEdges P.vertex := block ▸ hrim
  simpa only [Geometry.CentralPatch.CentralPatchEuler.faceSets, onBlock, faces, block, hrimQ] using cnt

end DiskCovering.N29.Lower.B16.Classification
