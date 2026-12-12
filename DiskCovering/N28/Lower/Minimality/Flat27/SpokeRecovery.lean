module

public import DiskCovering.N28.Lower.Minimality.Flat27.SpokeSites

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Minimality.ThreeChain Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27→Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}
namespace Anchored
variable (J : Anchored A)

theorem shape (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (ears : OnlyEars A) (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1)
    (low : ∀ x∉unitBoundaryCells d,4<(neighbors d x).card)
    (high : ∀ z∈deepSites d,(neighbors d z).card≤7) : Shape J.colors := by
  have pm : ports J.colors=Finset.univ.filter (fun i : Fin 9 =>
      VoronoiAdjacent d (J.deep 0) (A.rim.vertex (J.shell i)) ∧ VoronoiAdjacent d (J.deep 1) (A.rim.vertex (J.shell i))) := by
    ext i; simp [ports,colors,mask,sh]
  have mm : missing J.colors=Finset.univ.filter (fun i : Fin 9 => ¬HasDeep A (J.shell i)) := by
    ext i; simp only [J.missing_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨Finset.mem_inter.mpr ⟨(J.hit (j:=0)).mpr (J.first 0),(J.hit (j:=1)).mpr (J.first 1)⟩,
    ?_,?_,?_⟩
  · rw [pm,count_equiv J.shell (fun i => VoronoiAdjacent d (J.deep 0) (A.rim.vertex i) ∧
      VoronoiAdjacent d (J.deep 1) (A.rim.vertex i))]
    exact J.common
  · rw [mm,count_equiv J.shell (fun i => ¬HasDeep A i)]
    exact few
  · intro j
    have D := J.deepMem j
    have z0 := mem_interiorSites.mp (Finset.mem_sdiff.mp D).1
    have upper := high _ D
    have strict := low _ z0
    rw [J.degree Q j] at strict upper
    exact ⟨by omega,by omega,J.link_bound hn Q ears j⟩

def gapsOf (upper : ∀ i,A.advance i≤3) : Gaps :=
  fun i => ⟨A.advance (J.shell i),by have := upper (J.shell i); omega⟩

theorem gaps_ok (upper : ∀ i,A.advance i≤3) (total : (∑ i,A.advance i)=16)
    (few0 : (Finset.univ.filter (fun i => A.advance i=0)).card≤1)
    (few3 : (Finset.univ.filter (fun i => A.advance i=3)).card≤1) : GapsOK (J.gapsOf upper) := by
  change (∑ i,A.advance (J.shell i))=16 ∧ _ ∧ _
  refine ⟨(J.shell.sum_comp A.advance).trans total,?_,?_⟩
  · exact (count_equiv J.shell (fun i => A.advance i=0)).le.trans few0
  · exact (count_equiv J.shell (fun i => A.advance i=3)).le.trans few3

theorem local_bound (Q : originalBlock A.root=interiorSites d)
    (ears : OnlyEars A) (upper : ∀ i,A.advance i≤3)
    (low : ∀ x∉unitBoundaryCells d,4<(neighbors d x).card)
    (pos : ∀ i,0<A.advance i → 6≤(neighbors d (A.rim.vertex i)).card) : Local J.colors (J.gapsOf upper) := by
  intro i
  let p := J.sh i
  let s := J.shell i
  let X := (close J.colors i).image J.sh
  let Y := (Finset.univ.filter (fun j => i∈set J.colors j)).image J.deep
  let O := Finset.univ.image (fun k => C.owner (A.ownerAt Q s k))
  have cover : neighbors d p⊆(X∪Y)∪O := by
    intro v hv
    have edge := mem_neighbors.mp hv
    by_cases owner : v∈unitBoundaryCells d
    · have hm : v ∈ neighbors d (A.rim.vertex s) ∩ unitBoundaryCells d := Finset.mem_inter.mpr ⟨hv,owner⟩
      rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) Q s] at hm
      exact Finset.mem_union_right _ hm
    · apply Finset.mem_union_left
      rcases J.cover Q (mem_interiorSites.mpr owner) with ⟨j,rfl⟩|⟨k,rfl⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,J.hit.mpr edge.symm⟩,rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,J.allowed Q ears edge⟩,rfl⟩)
  have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ O)
  have cap' := Finset.card_union_le X Y
  have cx : X.card=(close J.colors i).card := Finset.card_image_of_injective _ J.sh.injective
  have cy : Y.card=spoke J.colors i := Finset.card_image_of_injective _ J.deep.injective
  have co : O.card≤A.advance s+1 := Finset.card_image_le.trans_eq (by simp)
  have pi := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem s)).1)
  have minDegree := low p pi
  change 5+(if 0<A.advance s then 1 else 0)≤(close J.colors i).card+spoke J.colors i+1+A.advance s
  split_ifs with positive
  · have hip := pos s positive; change 6≤(neighbors d p).card at hip; omega
  · omega

theorem core (table : Complete) (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (ears : OnlyEars A)
    (upper : ∀ i,A.advance i≤3) (sp : Shape J.colors) (sg : GapsOK (J.gapsOf upper))
    (sl : Local J.colors (J.gapsOf upper)) :
    ∃ w,Constraints w ∧ Nonempty (Core A w) := by
  let P := J.colors
  let G := J.gapsOf upper
  let w := word P G
  obtain ⟨hw,widths,b,allowed⟩ := recover table sp sg sl
  have injective : Function.Injective (flip b) := by
    have H : ∀ b : Bool,∀ x y : Fin 2,flip b x=flip b y → x=y := by decide
    exact fun {_ _} h => H b _ _ h
  let E : Fin 2 ↪ Fin 27 := (⟨flip b,injective⟩ : Fin 2 ↪ Fin 2).trans J.deep
  refine ⟨w,hw,⟨⟨J.shell,J.rot,E,fun j => J.deepMem (flip b j),fun i => (widths i).symm,?_⟩⟩⟩
  intro f u v fu fv uv
  apply allowed
  rcases u with i|i <;> rcases v with k|k
  · have ne : J.sh i≠J.sh k := fun eq => uv (congrArg Sum.inl (J.sh.injective eq))
    exact J.allowed Q ears (from_face hn fu fv ne)
  · exact J.hit.mpr (from_face hn fv fu (J.separate (flip b k) i))
  · exact J.hit.mpr (from_face hn fu fv (J.separate (flip b i) k))
  · exact fun eq => uv (congrArg Sum.inr eq)

end Anchored

theorem recovery (table : Complete) (A : Frame d σ C) (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (B : DiskCovering.N28.Lower.Minimality.Central27.Routes16 A) (no : IsEmpty (OwnerFace d)) (h16 : C.count=16) (nine : A.rim.size=9) (ears : OnlyEars A)
    (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1) (upper : ∀ i,A.advance i≤3)
    (scarce : (Finset.univ.filter (fun i => A.advance i=3)).card≤1)
    (known : ∃ x y : Fin 27,deepSites d={x,y} ∧ x≠y ∧ VoronoiAdjacent d x y ∧
      (Finset.univ.filter (fun i : Fin A.rim.size => VoronoiAdjacent d x (A.rim.vertex i) ∧
        VoronoiAdjacent d y (A.rim.vertex i))).card=2)
    (low : ∀ x∉unitBoundaryCells d,4<(neighbors d x).card)
    (pos : ∀ i,0<A.advance i → 6≤(neighbors d (A.rim.vertex i)).card)
    (maxdeg : ∀ z∈deepSites d,(neighbors d z).card≤7) : ∃ w,Constraints w ∧ Nonempty (Core A w) := by
  obtain ⟨x,y,D,xy,edge,ports⟩ := known
  obtain ⟨J⟩ := anchor A nine D xy edge ports
  have hz := A.zero_budget Q no
  have few0 : (Finset.univ.filter (fun i => A.advance i=0)).card≤1 := by
    rcases B.supports with ⟨_,⟨u,v⟩|⟨u,v⟩⟩|⟨ten,_⟩ <;> omega
  have sum := A.advance_sum Q
  rw [Fintype.card_eq_zero_iff.mpr no,Nat.add_zero,h16] at sum
  exact J.core table hn Q ears upper (J.shape hn Q ears few low maxdeg)
    (J.gaps_ok upper sum few0 scarce) (J.local_bound Q ears upper low pos)

end
end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
