module

public import DiskCovering.N28.Lower.B17.K10.OriginalBodies

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenSymmetry
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.B17.K10.TenBodies DiskCovering.N28.Lower.B17.K10.TenChart Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading
open Classification.OneDeepPatch (chart Chart internal)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators

def perm (flip : Bool) (t : Fin 10) : Equiv.Perm (Fin 10):=by
  cases flip
  · exact Equiv.addLeft t
  · exact ⟨fun i=>t-i,fun i=>t-i,fun i=>by revert t i; decide +kernel,fun i=>by revert t i; decide +kernel⟩

def ren (flip : Bool) (t : Fin 10) : Equiv.Perm Node where
  toFun:=place flip t
  invFun:=place flip (if flip then t else -t)
  left_inv i:=by revert flip t i; decide +kernel
  right_inv i:=by revert flip t i; decide +kernel

def relabel (flip : Bool) (t : Fin 10) (X : Finset Tile):=X.image (Finset.map (ren flip t).symm.toEmbedding)

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 10 A.rim.size rev) (D : deepSites d={A.root.val})

def read (flip : Bool) (t : Fin 10) : Reading 10 A.rim.size (rev.xor flip):=by
  refine ⟨(perm flip t).trans S.map,fun i=>?_⟩
  have forward : ∀ t i : Fin 10, perm false t (finRotate 10 i) = finRotate 10 (perm false t i) := by
    decide +kernel
  have backward : ∀ t i : Fin 10, finRotate 10 (perm true t (finRotate 10 i)) = perm true t i := by
    decide +kernel
  cases flip
  · have h := S.step (perm false t i)
    rw [←forward] at h
    cases rev <;> exact h
  · have h := S.step (perm true t (finRotate 10 i))
    rw [backward] at h
    cases rev <;> exact h.symm

theorem label (flip : Bool) (t : Fin 10) (i : Node):
    (chart (read S flip t) D).node i=(chart S D).node (ren flip t i):=by
  by_cases hi:i.val<10
  · let k:Fin 10:=⟨i.val,hi⟩
    have eq : i=DiskCovering.N28.Lower.B17.K10.TenChart.shell k:=Fin.ext rfl
    rw [eq,DiskCovering.N28.Lower.B17.K10.TenChart.onShell]
    have toShell : ren flip t (DiskCovering.N28.Lower.B17.K10.TenChart.shell k)=DiskCovering.N28.Lower.B17.K10.TenChart.shell (perm flip t k):=by
      change (if h : k.val < 10 then DiskCovering.N28.Lower.B17.K10.TenChart.shell (if flip then t-⟨k.val,h⟩ else t+⟨k.val,h⟩)
        else 10) = DiskCovering.N28.Lower.B17.K10.TenChart.shell (perm flip t k)
      rw [dite_eq_left k.isLt]
      cases flip <;> rfl
    rw [toShell,DiskCovering.N28.Lower.B17.K10.TenChart.onShell]
    rfl
  · have h:i=10:=Fin.ext (by have:=i.isLt; change i.val=10; omega)
    subst i
    simp [chart,ren,place]

theorem patch (flip : Bool) (t : Fin 10) :
    (chart (read S flip t) D).patch=relabel flip t (chart S D).patch :=by
  let P:=ren flip t
  have go (f : Tile) : (chart (read S flip t) D).push f=(chart S D).push (f.map P.toEmbedding):=by
    simp only [Classification.OneDeepPatch.Chart.push,Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro i
    exact label S D flip t i
  have yes (f : Tile) : f∈(chart (read S flip t) D).patch ↔ f.map P.toEmbedding∈(chart S D).patch:=by
    simp only [Classification.OneDeepPatch.Chart.patch,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,go,Finset.card_map]
  have undo (f : Tile) : (f.map P.toEmbedding).map P.symm.toEmbedding = f := by
    rw [Finset.map_map]
    have eq : P.toEmbedding.trans P.symm.toEmbedding = Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      exact P.symm_apply_apply
    rw [eq,Finset.map_refl]
  have redo (f : Tile) : (f.map P.symm.toEmbedding).map P.toEmbedding = f := by
    rw [Finset.map_map]
    have eq : P.symm.toEmbedding.trans P.toEmbedding = Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      exact P.apply_symm_apply
    rw [eq,Finset.map_refl]
  ext f
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨f.map P.toEmbedding,(yes f).mp h,undo f⟩
  · intro h
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
    apply (yes _).mpr
    change (u.map P.symm.toEmbedding).map P.toEmbedding ∈ _
    rw [redo]
    exact hu

theorem digit (flip : Bool) (t i : Fin 10) : A.advance ((read S flip t).map i)=A.advance (S.map (perm flip t i)):=rfl

theorem shell_degree (Q : originalBlock A.root=interiorSites d) (hp : PrivateWitnesses d σ) (i : Fin 10):
    4 ≤ internal (chart S D).patch (DiskCovering.N28.Lower.B17.K10.TenChart.shell i)+A.advance (S.map i)+1 :=by
  let v:=A.rim.vertex (S.map i)
  have hi:=mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).1)
  have low:=interior_degree_at_least_four A.diagram.normalized hp _ hi
  have deg := B16.LowDegree.InsideDegree.fan_count A Q (S.map i)
  change B16.LowDegree.InsideDegree.inside A v + (A.advance (S.map i)+1) = (neighbors d v).card at deg
  change 4 ≤ (neighbors d v).card at low
  rw [(chart S D).degree_inside,DiskCovering.N28.Lower.B17.K10.TenChart.onShell]
  change 4≤B16.LowDegree.InsideDegree.inside A v+A.advance (S.map i)+1
  omega

end
end DiskCovering.N28.Lower.B17.K10.TenSymmetry
