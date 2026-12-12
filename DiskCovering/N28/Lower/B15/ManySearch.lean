module

public import DiskCovering.N28.Lower.B15.ManySearch.Checker
import DiskCovering.N28.Lower.B15.ManySearch.Ten.RimOther
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim2
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim3
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim8
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Rim9
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Rim
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep10Deep
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep11Rim
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep11Deep
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep12Rim
import DiskCovering.N28.Lower.B15.ManySearch.Ten.Deep12Deep
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.RimOther
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim2
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim3
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim4
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim8
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim9
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Rim10
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Deep11Rim
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Deep11Deep
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Deep12Rim
import DiskCovering.N28.Lower.B15.ManySearch.Eleven.Deep12Deep

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.B15.ManyShapes
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators

private theorem ten (a b : Node) : run 10 a b = true := by
  fin_cases a
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.Rim2.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.Rim3.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.Rim8.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 10 _ _ _ Ten.Rim9.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · by_cases h : b.val < 10
    · exact checkBatch_sound 10 _ _ _ Ten.Deep10Rim.checked _ b (by decide +kernel) (by have := b.isLt; omega)
    · exact checkBatch_sound 10 _ _ _ Ten.Deep10Deep.checked _ b (by decide +kernel) (by have := b.isLt; omega)
  · by_cases h : b.val < 10
    · exact checkBatch_sound 10 _ _ _ Ten.Deep11Rim.checked _ b (by decide +kernel) (by have := b.isLt; omega)
    · exact checkBatch_sound 10 _ _ _ Ten.Deep11Deep.checked _ b (by decide +kernel) (by have := b.isLt; omega)
  · by_cases h : b.val < 10
    · exact checkBatch_sound 10 _ _ _ Ten.Deep12Rim.checked _ b (by decide +kernel) (by have := b.isLt; omega)
    · exact checkBatch_sound 10 _ _ _ Ten.Deep12Deep.checked _ b (by decide +kernel) (by have := b.isLt; omega)

private theorem eleven (a b : Node) : run 11 a b = true := by
  fin_cases a
  · exact checkBatch_sound 11 _ _ _ Eleven.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim2.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim3.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim4.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.RimOther.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim8.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim9.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · exact checkBatch_sound 11 _ _ _ Eleven.Rim10.checked _ b (by decide +kernel) ⟨Nat.zero_le _,b.isLt⟩
  · by_cases h : b.val < 11
    · exact checkBatch_sound 11 _ _ _ Eleven.Deep11Rim.checked _ b (by decide +kernel) (by have := b.isLt; omega)
    · exact checkBatch_sound 11 _ _ _ Eleven.Deep11Deep.checked _ b (by decide +kernel) (by have := b.isLt; omega)
  · by_cases h : b.val < 11
    · exact checkBatch_sound 11 _ _ _ Eleven.Deep12Rim.checked _ b (by decide +kernel) (by have := b.isLt; omega)
    · exact checkBatch_sound 11 _ _ _ Eleven.Deep12Deep.checked _ b (by decide +kernel) (by have := b.isLt; omega)

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} {S : Reading k A.rim.size rev} (L : DiskCovering.N28.Lower.B15.ManyChart.FrameSites S)

theorem actual (hk : A.rim.size=k) (h15 : C.count=15) (size : k=10 ∨ k=11) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    ∃ M,fit k L.T.patch M := by
  let X:=L.T.patch
  let base:=DiskCovering.N28.Lower.B15.ManyChart.space k
  have R:=DiskCovering.N28.Lower.B15.ManyChart.represents S L hk hu hn
  have atSide {u v : Node} (ne : u≠v) (real : ({u,v}:Tile)∈base.edges) (rim : base.rim {u,v}=true) :
      ∃ a : Node,∀ f∈X,¬(u∈f ∧ v∈f) ∨ f=({u,v,a}:Tile) :=by
    have count : (base.atEdge X {u,v}).card=1:=by
      have cc:=R.exact_count _ real (Or.inl rim)
      change _=if base.rim {u,v} then 1 else 2 at cc
      simpa only [rim,ite_true] using cc
    obtain ⟨f,one⟩:=Finset.card_eq_one.mp count
    have mem : f∈base.atEdge X {u,v}:=one.symm ▸ Finset.mem_singleton_self _
    obtain ⟨inside,hit⟩:=Finset.mem_filter.mp mem
    have both : ({u,v}:Tile)⊆f:=of_decide_eq_true hit
    have three:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp inside).1).2
    obtain ⟨a,fa,apart⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={u,v}) (t:=f) (by simp [ne,three])
    have eq : ({u,v,a}:Tile)=f:=by
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨both (by simp),both (by simp),fa⟩
      · have sep : a≠u ∧ a≠v:=by simpa using apart
        simp [ne,Ne.symm sep.1,Ne.symm sep.2,three]
    refine ⟨a,?_⟩
    intro g hg
    by_cases edge : u∈g ∧ v∈g
    · right
      have em : g∈base.atEdge X {u,v}:=Finset.mem_filter.mpr ⟨hg,decide_eq_true (Finset.insert_subset_iff.mpr ⟨edge.1, Finset.singleton_subset_iff.mpr edge.2⟩)⟩
      exact (Finset.mem_singleton.mp (one ▸ em)).trans eq.symm
    · exact Or.inl edge
  have available : ({0,1}:Tile)∈base.edges ∧ base.rim {0,1}=true ∧ ({1,2}:Tile)∈base.edges ∧ base.rim {1,2}=true:=by
    rcases size with rfl | rfl
    · exact edgesTen
    · exact edgesEleven
  obtain ⟨a,first⟩:=atSide (by decide : (0:Node)≠1) available.1 available.2.1
  obtain ⟨b,second⟩:=atSide (by decide : (1:Node)≠2) available.2.2.1 available.2.2.2
  let s:=region k a b
  have restricted : s.Represents X:=⟨fun f hf=>List.mem_filter.mpr ⟨R.listed f hf,decide_eq_true ⟨first f hf,second f hf⟩⟩,
    R.allowed,R.limit,R.exact_count⟩
  have all : run k a b = true := by
    rcases size with rfl | rfl
    · exact ten a b
    · exact eleven a b
  have answer : finish k s X = true := by
    apply Classification.OneDeepPatch.Fast.sound s restricted
    change Classification.OneDeepPatch.Fast.run s (Classification.OneDeepPatch.Fast.build s) (finish k s) L.T.patch.card ∅
      ⟨(Classification.OneDeepPatch.Fast.build s).waiting, (Classification.OneDeepPatch.Fast.build s).free⟩ = true
    rw [DiskCovering.N28.Lower.B15.ManyChart.count S L h15 hk Q]
    exact all
  have r4 : rank k (links X)=true:=by
    apply List.all_eq_true.mpr
    intro j hj
    have jhi : k≤j.val := by
      rcases size with rfl|rfl
      · exact (show ∀ j∈deepList 10,10≤j.val by decide) _ hj
      · exact (show ∀ j∈deepList 11,11≤j.val by decide) _ hj
    apply decide_eq_true
    rw [atNode_eq]
    exact DiskCovering.N28.Lower.B15.ManyChart.deepDegrees S L hp j jhi
  have filled:=original_cliques X (L.T.clique hp)
  have got : found k X=true:=by simpa [finish,s.closed_of_represents restricted,r4,filled] using answer
  obtain ⟨M,_,passed⟩:=List.any_eq_true.mp got
  exact ⟨M,of_decide_eq_true passed⟩

end
end DiskCovering.N28.Lower.B15.ManySearch
