module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalDisk
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalDisk

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRecovered
open K9.LeafNineTariff K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalFill
open K9.LeafNineWalk K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A) (Z : Deeps M)

private theorem canonical_rows {t : Triangle} (row : t∈triples) :
    K9.LeafNineWords.normalize t=t ∧ K9.LeafNineWords.normalize (swapFace t)=swapFace t ∧
      t.1<12 ∧ t.2.1<12 ∧ t.2.2<12:=by
  have all:triples.all (fun t=>decide (K9.LeafNineWords.normalize t=t ∧ K9.LeafNineWords.normalize (swapFace t)=swapFace t ∧
      t.1<12 ∧ t.2.1<12 ∧ t.2.2<12))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp all t row)

theorem core_name (v : ℕ) (bound : v<12) : number Q Z (center v)=loc Q Z (v:Fin 12):=by
  by_cases h:v<10
  · let j : Fin 10:=⟨v,h⟩
    change number Q Z (center j.val)=_
    have nv:center j.val=34+j.val:=by simp [center,show ¬10≤j.val by omega]
    have eq:(v:Fin 12)=⟨j.val,by dsimp [j];omega⟩:=Fin.ext (Nat.mod_eq_of_lt bound)
    rw [nv,eq,loc_shell]
    exact shell Q Z j
  · let j : Fin 2:=⟨v-10,by omega⟩
    have nv:center v=45+j.val:=by simp only [center,ite_eq_left (Nat.le_of_not_lt h),j];omega
    have eq:(v:Fin 12)=⟨10+j.val,by dsimp [j];omega⟩:=by
      apply Fin.ext
      change v%12=10+(v-10)
      rw [Nat.mod_eq_of_lt bound];omega
    rw [nv,eq,loc_deep]
    exact inner Q Z j

theorem reverse_name (v : ℕ) (bound : v<12) : number Q (reverse Z) (center (nameSwap v))=loc Q Z (v:Fin 12):=by
  have pairs : ∀k : Fin 12,nameSwap k.val<12:=by decide
  let k : Fin 12:=⟨v,bound⟩
  rw [core_name Q (reverse Z) _ (pairs k)]
  by_cases little:v<10
  · have m:nameSwap v=v:=by simp [nameSwap,show v≠10 by omega,show v≠11 by omega]
    rw [m]
    let j : Fin 10:=⟨v,little⟩
    have eq:(v:Fin 12)=⟨j.val,by dsimp [j];omega⟩:=Fin.ext (Nat.mod_eq_of_lt bound)
    rw [eq,loc_shell,loc_shell]
  · rcases (show v=10 ∨ v=11 by omega) with rfl|rfl <;> rfl

private theorem actual_row {t : Triangle} (at_t : t∈active Q Z) (f : ℕ→ℕ)
    (Z' : Deeps M) (same : ∀v,v<12→number Q Z' (center (f v))=loc Q Z (v:Fin 12)) :
    Nonempty (RealFace M (number Q Z') Q.back (centerRow (f t.1,f t.2.1,f t.2.2))):=by
  let s:=chooseFace Q Z t
  have read:reads Q Z t s:=(actual Q Z at_t).2
  obtain ⟨_,_,a,b,c⟩:=canonical_rows (List.mem_toFinset.mp (Finset.mem_filter.mp at_t).1)
  have edge:physicalEdge Q Z (t.1,t.2.1)∈directedEdges (positiveTriangle s):=by
    rw [←read.2]
    exact Finset.mem_image_of_mem _ (by simp [DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain.oriented])
  refine ⟨⟨s,?_,?_⟩⟩
  · simpa only [labels,centerRow,same t.1 a,same t.2.1 b,same t.2.2 c] using read.1.symm
  · simpa only [physicalEdge,centerRow,same t.1 a,same t.2.1 b,same t.2.2 c] using edge

theorem selected (disk : DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.Disk (active Q Z)) :
    ∃F∈models,∃Z' : Deeps M,∀t∈F,Nonempty (RealFace M (number Q Z') Q.back (centerRow t)):=by
  obtain ⟨L,paid,model⟩:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.recover disk
  refine ⟨normalized L,model,?_⟩
  unfold normalized
  dsimp only
  split
  · refine ⟨Z,?_⟩
    intro t tm
    obtain ⟨u,um,eq⟩:=List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp tm)
    have h:=paid u um
    rw [(canonical_rows (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)).1] at eq
    subst t
    exact actual_row Q Z h id Z (core_name Q Z)
  · refine ⟨reverse Z,?_⟩
    intro t tm
    obtain ⟨u,um,eq⟩:=List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp tm)
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp um
    have h:=paid v vm
    rw [(canonical_rows (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2.1] at eq
    subst t
    exact actual_row Q Z h nameSwap (reverse Z) (reverse_name Q Z)

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRecovered
