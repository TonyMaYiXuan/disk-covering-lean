module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Payment

import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open scoped BigOperators

def degree (w : List Nat) (X : Finset Face) (i : Vertex) := internal X i+(if i.val<11 then w.getD i.val 0+1 else 0)
def final (w : List Nat) (X : Finset Face) := decide
  ((∀ i,4≤degree w X i) ∧ degree w X 11≤10 ∧ (∃ i,degree w X i<6) ∧
    ∀ i j l,adjacent X i j→adjacent X j l→adjacent X l i→({i,j,l}:Face)∈X)

private def neighbours (X : Finset Face) (i : Vertex) : Finset Vertex :=
  ((X.filter (i ∈ ·)).biUnion id).erase i

private theorem mem_neighbours (X : Finset Face) (i j : Vertex) :
    j ∈ neighbours X i ↔ adjacent X i j := by
  simp only [neighbours, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, adjacent, id_eq]
  constructor
  · rintro ⟨ne, t, ⟨ht, hi⟩, hj⟩
    exact ⟨ne.symm, t, ht, hi, hj⟩
  · rintro ⟨ne, t, ht, hi, hj⟩
    exact ⟨ne.symm, t, ⟨ht, hi⟩, hj⟩

private theorem adjacent_symm {X : Finset Face} {i j : Vertex} :
    adjacent X i j ↔ adjacent X j i := by
  unfold adjacent
  tauto

@[no_expose] def finalCached (w : List Nat) (X : Finset Face) : Bool :=
  let links := Vector.ofFn (neighbours X)
  let ns := links.get
  let d := fun i : Vertex => (ns i).card + (if i.val<11 then w.getD i.val 0+1 else 0)
  decide ((∀ i,4≤d i) ∧ d 11≤10 ∧ (∃ i,d i<6)) &&
    (List.finRange 12).all (fun i =>
      (ns i).checkAll (fun j =>
        (ns i ∩ ns j).checkAll (fun l => decide (({i,j,l}:Face) ∈ X))))

theorem finalCached_eq (w : List Nat) (X : Finset Face) : finalCached w X = final w X := by
  have degree_eq (i : Vertex) :
      (neighbours X i).card + (if i.val<11 then w.getD i.val 0+1 else 0) = degree w X i := by
    have hn : neighbours X i = Finset.univ.filter (adjacent X i) := by
      ext j
      simp only [mem_neighbours, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [degree, internal, hn]
  rw [Bool.eq_iff_iff]
  simp only [finalCached, final, Bool.and_eq_true, decide_eq_true_eq, Exact.Certificate.FiniteTable.vector_get_ofFn,
    degree_eq, List.all_eq_true, List.mem_finRange, true_implies, Finset.checkAll_eq_true,
    mem_neighbours, Finset.mem_inter]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, h₃, fun i j l ij jl li => h₄ i j ij l ⟨adjacent_symm.mp li, jl⟩⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂, h₃⟩, fun i j ij l h => h₄ i j l ij h.2 (adjacent_symm.mp h.1)⟩

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

variable {rev : Bool} (S : Reading 11 A.rim.size rev) {z : Fin 28} (D : deepSites d={z})

theorem exact_degree (Q : originalBlock A.root=interiorSites d) (i : Vertex) :
    degree (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch i=(neighbors d ((DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node i)).card := by
  rw [degree,(DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).degree_inside]
  by_cases sh : i.val<11
  · let j : Fin 11:=⟨i.val,sh⟩
    have eq : (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node i=DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S j := by
      change (if h : i.val<11 then DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val,h⟩ else z)=_
      exact dite_eq_left sh
    rw [ite_eq_left sh,eq]
    have hj : j.val < (List.ofFn fun t : Fin 11 => A.advance (S.map t)).length := by simp
    have entry : (DiskCovering.N28.Lower.Classification.AnnularReading.word A S).getD i.val 0 = A.advance (S.map j) := by
      unfold DiskCovering.N28.Lower.Classification.AnnularReading.word
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]
    rw [entry]
    exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.fan_count A Q (S.map j)
  · have eq : (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node i=z:=by simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart,sh]
    rw [ite_eq_right sh,eq,add_zero]
    exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.deep_count A z (by simp [D])

theorem final_true (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) :
    final (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch=true := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  apply decide_eq_true
  refine ⟨fun i=>?_,?_,?_,T.clique hp⟩
  · rw [exact_degree S D Q]
    exact interior_degree_at_least_four A.diagram.normalized hp _ (mem_interiorSites.mp (originalBlock_subset A.root (T.land i)))
  · rw [exact_degree S D Q,show (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node 11=z by simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart]]
    exact DiskCovering.N28.Lower.B16.LowDegree.ElevenCeiling.ten A hn h16 ho (by simp [D])
  · have mem : x∈originalBlock A.root:=Q.symm ▸ mem_interiorSites.mpr hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp (T.image.symm ▸ mem)
    have low : (neighbors d (T.node i)).card < 6 := by omega
    exact ⟨i,by rw [exact_degree S D Q]; exact low⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore
