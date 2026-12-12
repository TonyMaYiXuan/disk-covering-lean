module

public import DiskCovering.N29.Lower.B15.LongChords
public import DiskCovering.N29.Lower.B16.Sole.RimCounts
public import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
open DiskCovering.N29.Lower.Classification (Approximation Autonomous CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch block_shell_labels cyclicEdges diskEdges normalized_edges onBlock ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.OwnerAnnulus
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Keep the incidence patch that supplied the positively oriented lifted cycle.
The existence predicate on labels is closed under passage to the physical limit. -/
def Aligned (O Q : Finset (Fin n)) (F : FaceSet n) {m : ℕ} (v : Fin m→Fin n) :=
  ∃ (P : ShellPatch O Q F) (s : P.size=m),∀ i,P.vertices i=v (finCongr s i)

private theorem aligned_sample {ε : ℝ} {e : Fin n→Point} (cycle : BoundaryCycle e) (z : InteriorVertex e)
    (B : Data e (originalBlock z)) (A : Autonomous d mark r D.labels Q)
    (H : Approximation d e mark r ε) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε)≤1)
    (faces : voronoiFaces e=D.labels.1) (block : originalBlock z=Q) (deep : deepSites e⊆originalBlock z)
    (off : z.val∉shellSites e) : Aligned (positiveOwners d) Q D.labels.1 (fun j=>B.vertex j) := by
  have need : r+2*ε<1/2:=by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith
  have bind:=block_shell_labels (K:=D.labels) H cycle need faces z
  have edges : diskEdges D.labels.1=voronoiEdges e:=by rw [←faces,normalized_edges cycle H.normalized need]
  have count : 3≤(originalBlock z).card:=by rw [block];have:=A.ten;omega
  have sites : Finset.univ.image B.vertex=ownerShell Q (positiveOwners d) (diskEdges D.labels.1):=by
    rw [←block,bind,B.vertex_image]
  have sz:=A.eight
  rw [←sites,Finset.card_image_of_injective _ B.vertex.injective,Finset.card_univ,Fintype.card_fin] at sz
  let P : ShellPatch (positiveOwners d) Q D.labels.1:=⟨B.size,sz,B.vertex,sites,
    fun i=>(B.insideFace i).val,fun i=>Finset.mem_filter.mpr ⟨faces ▸ (B.insideFace i).property,block ▸ B.inside_subset i⟩,
    fun i=>by
      obtain ⟨_,_,u,v,_⟩:=directed_edge_owners H.normalized _ (B.inside_edge i)
      exact ⟨u,v⟩,
    B.support,fun i=>H.boundary_labels ▸ B.support_outer i,fun i=>by rw [←B.outside_vertices i,←faces];exact (B.outsideFace i).property,
    fun edge he=>by
      rw [←block] at he ⊢
      have mem : edge∈Geometry.CentralPatch.CentralPatchEuler.edges e (originalBlock z):=by simpa only [onBlock,edges,Geometry.CentralPatch.CentralPatchEuler.edges] using he
      have inc:=Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence H.normalized z off deep count edge mem
      have rim : Geometry.CentralPatch.CentralPatchEuler.boundaryPairs e (originalBlock z)=cyclicEdges B.vertex := by
        rw [Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,B.rim_complete,Finset.image_image]
        rfl
      rw [rim] at inc
      by_cases hit : edge∈cyclicEdges B.vertex
      · simpa only [onBlock,Geometry.CentralPatch.CentralPatchEuler.faceSets,faces,ite_eq_left hit] using inc
      · simpa only [onBlock,Geometry.CentralPatch.CentralPatchEuler.faceSets,faces,ite_eq_right hit] using inc,
    by rw [←block];simpa only [onBlock,Geometry.CentralPatch.CentralPatchEuler.faceSets,faces] using Geometry.CentralPatch.CentralPatchEuler.face_count H.normalized z off deep count B,
    by rw [←block];simpa only [onBlock,edges,Geometry.CentralPatch.CentralPatchEuler.edges] using Geometry.CentralPatch.CentralPatchEuler.edge_count H.normalized z off deep count B⟩
  exact ⟨P,rfl,fun _=>rfl⟩

private theorem transport_lifts {m b : ℕ} {u : Fin m→Fin n} {v : Fin b→Fin n}
    (s : m=b) (eq : ∀ i,u i=v (finCongr s i)) {a : Lifts b} (geom : NineGeometry d v a) :
    ∃ t : Lifts m,NineGeometry d u t := by
  subst b
  have uv : u=v:=funext (fun i=>by simpa using eq i)
  exact ⟨a,uv.symm ▸ geom⟩

theorem ordered_of_size {b:ℕ} (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ))
    (attach : n<(positiveOwners d).card+Q.card+4) (size : (shell Q (positiveOwners d) D.labels.1).card=b) :
    ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (a : Lifts P.size),P.size=b ∧ NineGeometry d P.vertices a := by
  have source:=original_cycle_with_geometry A hu attach size (fun _ _=>True)
    (fun _ _ _ v _=>Aligned (positiveOwners d) Q D.labels.1 v) (by
      intro v o
      by_cases h : Aligned (positiveOwners d) Q D.labels.1 v <;> simp [h]) (by
      intro ε e C z B H small faces block deep off
      exact ⟨trivial,aligned_sample C z B A H small faces block deep off⟩)
  obtain ⟨v,_,a,_,geom,_,_,P,s,eq⟩:=source
  obtain ⟨t,h⟩:=transport_lifts s eq geom
  exact ⟨P,t,s,h⟩

theorem ordered (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ))
    (attach : n<(positiveOwners d).card+Q.card+4) (size : (shell Q (positiveOwners d) D.labels.1).card=12) :
    ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (a : Lifts P.size),P.size=12 ∧ NineGeometry d P.vertices a :=
  ordered_of_size A hu attach size

def opposite {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val+6)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem no_diameter (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16)
    (attach : n<(positiveOwners d).card+Q.card+4) (size : (shell Q (positiveOwners d) D.labels.1).card=12) :
    ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1),P.size=12 ∧
      ∀ i,P.vertices (opposite i)∉neighbors D.labels.1 (P.vertices i) := by
  obtain ⟨P,a,sz,geom⟩:=ordered A cap attach size
  let : NeZero P.size:=⟨by omega⟩
  refine ⟨P,sz,fun i edge=>?_⟩
  exact B15.Classification.OwnerAnnulus.Fifteen.LongChords.obstruct (l:=6) (k:=6) M W cap (by omega) (patch_labels P) geom i (by omega) (by decide) (by decide) edge

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
