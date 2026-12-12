module

public import DiskCovering.N28.Lower.B18.FourFanExclude
public import DiskCovering.N28.Lower.B18.K8.DeepPair
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
public import DiskCovering.N28.Lower.Classification.SupportWord
meta import DiskCovering.N28.Lower.B18.FourFanExclude
meta import DiskCovering.N28.Lower.B18.K8.DeepPair
meta import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell
open Root (upperRadius)
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.LowDegree.DeepPayment (patch deep_subset)
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem patch_count_sum (h18 : C.count=18) : (patch A).card+A.rim.size=18 := by
  let P:=patch A
  let e : ↥P ≃ Geometry.CentralPatch.CentralPatchEuler.PatchFace d (originalBlock A.root) :=
    ⟨fun f=>⟨f.val,(Finset.mem_filter.mp f.property).2⟩,
      fun f=>⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩,fun _=>rfl,fun _=>rfl⟩
  have eq:=Fintype.card_congr e
  rw [Fintype.card_coe,Geometry.CentralPatch.CentralPatchEuler.face_card] at eq
  dsimp only [P] at eq
  have Q:=(A.saturated (by omega)).1
  have hc:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h18,←Q] at hc
  have faces:=A.faces
  omega

include A in
theorem in_face (f : VoronoiFace d) {a b : Fin 28} (ha : a∈f.val) (hb : b∈f.val) (ne : a≠b) :
    VoronoiAdjacent d a b :=
  ⟨ne,f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ ha,
    f.witness_mem A.diagram.normalized.no_three_collinear _ hb⟩

def count (v : Nat) := (Finset.univ.filter (fun i => A.advance i=v)).card

theorem support_rows : ∀ r∈Classification.SupportPrice.originalRows,r.1=18 → r.2.1=8 →
    r.2.2.1=8 ∧ r.2.2.2=0 := by native_decide

/-- The one-, two- and three-step counts refer to the same eight original shell sites. -/
theorem counts (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    (∀ i,1≤A.advance i ∧ A.advance i≤3) ∧ count A 1≤3 ∧
    count A 3=count A 1+2 ∧ count A 2+2*count A 1=6 := by
  have Q:=(A.saturated (by omega : 28=C.count+10)).1
  have fan:=DiskCovering.N28.Lower.B18.FourFaceFan.advance_le_three A hn h18 ho
  obtain ⟨single,multiple⟩:=support_rows _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h18 h8
  change Classification.SupportPrice.single A=8 at single
  change Classification.SupportPrice.multiple A=0 at multiple
  have z:=A.zero_budget Q ho
  rw [single,multiple] at z
  have pos (i) : 1≤A.advance i := by
    by_contra! small
    have m : i∈Finset.univ.filter (fun j => A.advance j=0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have := Finset.card_pos.mpr ⟨i,m⟩
    omega
  have exact_counts (i) : ((if A.advance i=1 then 1 else 0)+(if A.advance i=2 then 1 else 0)+
      (if A.advance i=3 then 1 else 0)=1) ∧
      ((if A.advance i=1 then 1 else 0)+(if A.advance i=2 then 2 else 0)+
      (if A.advance i=3 then 3 else 0)=A.advance i) := by
    have :=pos i
    have :=fan i
    constructor <;> split_ifs <;> omega
  have n:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (exact_counts i).1)
  have total:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (exact_counts i).2)
  have sum:=A.advance_sum Q
  rw [Fintype.card_eq_zero_iff.mpr ho,Nat.add_zero,h18] at sum
  simp only [Finset.sum_add_distrib,Classification.SupportPrice.count_sum,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at n total
  change count A 1+count A 2+count A 3=A.rim.size at n
  change count A 1+count A 2*2+count A 3*3=∑ i,A.advance i at total
  exact ⟨fun i=>⟨pos i,fan i⟩,by omega,by omega,by omega⟩

private def star (z : Fin 28) := Finset.univ.filter (fun f : VoronoiFace d => z∈f.val)

include A in
private theorem star_size {z : Fin 28} (h : z∈deepSites d) :
    (star (d:=d) z).card=(neighbors d z).card := by
  rw [←incident_card_eq_neighbor_card A.diagram.normalized (mem_interiorSites.mp (Finset.mem_sdiff.mp h).1)]
  exact (Fintype.card_subtype _).symm

/-- Two degrees at least six in a ten-face central patch force two shared DDS
faces, exact degree six at each deep site, and exhaust the entire patch. -/
theorem double_star (h18 : C.count=18) (h8 : A.rim.size=8)
    {x y : Fin 28} (hx : x∈deepSites d) (hy : y∈deepSites d) (ne : x≠y)
    (dx : 6≤(neighbors d x).card) (dy : 6≤(neighbors d y).card) :
    VoronoiAdjacent d x y ∧ (neighbors d x).card=6 ∧ (neighbors d y).card=6 ∧
    (Finset.univ.filter (fun f : VoronoiFace d=>x∈f.val ∧ y∈f.val)).card=2 ∧
    ∀ f∈patch A,x∈f.val ∨ y∈f.val := by
  let X:=star (d:=d) x
  let Y:=star (d:=d) y
  have size : (patch A).card=10 := by have :=patch_count_sum A h18; omega
  have sx : X.card=(neighbors d x).card:=star_size A hx
  have sy : Y.card=(neighbors d y).card:=star_size A hy
  have sub : X∪Y⊆patch A := Finset.union_subset
    (fun f hf => deep_subset A hx f (Finset.mem_filter.mp hf).2)
    (fun f hf => deep_subset A hy f (Finset.mem_filter.mp hf).2)
  have cnt:=Finset.card_union_add_card_inter X Y
  have lower:=Finset.card_le_card sub
  obtain ⟨f,hf⟩ : (X∩Y).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨fx,fy⟩:=Finset.mem_inter.mp hf
  have adj:=in_face A f (Finset.mem_filter.mp fx).2 (Finset.mem_filter.mp fy).2 ne
  have both:=Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card A.diagram.normalized
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1) adj
  have eq : X∩Y=Finset.univ.filter (fun f : VoronoiFace d=>x∈f.val ∧ y∈f.val) := by
    ext f; simp [X,Y,star]
  have shared : (X∩Y).card=2 := by rw [eq]; exact both
  have allFaces := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨adj,by omega,by omega,both,?_⟩
  intro f h
  rw [←allFaces] at h
  simpa [X,Y,star] using h

end
end DiskCovering.N28.Lower.B18.K8.EightShell
