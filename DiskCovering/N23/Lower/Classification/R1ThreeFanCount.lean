module

public import DiskCovering.N23.Lower.Classification.CapClusterBudget
public import DiskCovering.N23.Lower.Classification.PositiveFanSeparation
public import DiskCovering.N23.Lower.Geometry.FaceClusterBudget

@[expose] public section

/-! Three length-three fans cannot occur in the positive cap-free B14
annulus.  Adjacent length-three fans are already excluded by the actual
two-fan cluster bound.  Positive fan positions therefore make their three
four-owner sets disjoint.  The three 3ρ replacement disks and two remaining
original owner disks cannot cover the unit circle.  Positivity is an
explicit hypothesis; the statement is not extended to repeated owners.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (b14_adjacent_fan_sum_le_five)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b14_positive_three_fans_disjoint (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    Disjoint (D.fanOwners hq i) (D.fanOwners hq j) := by
  apply D.positive_nonadjacent_fans_disjoint hq hc hpos i j hne
  · intro he
    have h:=(DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b14_adjacent_fan_sum_le_five D) hB hq i
    rw [hi,he,hj] at h
    omega
  · intro he
    have h:=(DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b14_adjacent_fan_sum_le_five D) hB hq j
    rw [hj,he,hi] at h
    omega

theorem b14_three_positive_three_fans_impossible (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j k : Fin D.centralBoundary.size)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) (hk : D.fanLength k=3) :
    False := by
  have hdij:=D.b14_positive_three_fans_disjoint hB hq hc hpos i j hij hi hj
  have hdik:=D.b14_positive_three_fans_disjoint hB hq hc hpos i k hik hi hk
  have hdjk:=D.b14_positive_three_fans_disjoint hB hq hc hpos j k hjk hj hk
  have hd : Disjoint (D.fanOwners hq i∪D.fanOwners hq j) (D.fanOwners hq k) := by
    apply Finset.disjoint_left.mpr
    intro o ho hok
    rcases Finset.mem_union.mp ho with hoi|hoj
    · exact Finset.disjoint_left.mp hdik hoi hok
    · exact Finset.disjoint_left.mp hdjk hoj hok
  have hcard : ((D.fanOwners hq i∪D.fanOwners hq j)∪D.fanOwners hq k).card=12 := by
    rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hdij,
      D.fanOwners_card,D.fanOwners_card,D.fanOwners_card,hi,hj,hk]
  exact D.no_two_rest_three_clusters
    (D.fanOwners hq i) (D.fanOwners hq j) (D.fanOwners hq k)
    (by rw [hcard,hB])
    (D.center (D.centralBoundary.vertex i))
    (D.center (D.centralBoundary.vertex j))
    (D.center (D.centralBoundary.vertex k))
    (D.fanOwners_close hq i) (D.fanOwners_close hq j) (D.fanOwners_close hq k)

theorem b14_positive_at_most_two_three_fans (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card≤2 := by
  let K:=(Finset.univ : Finset (Fin D.centralBoundary.size)).filter
    (fun i=>D.fanLength i=3)
  change K.card≤2
  by_contra hn
  have hK : K.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩:=hK
  have hKi : (K.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj⟩:=hKi
  have hKij : ((K.erase i).erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi]
    omega
  obtain ⟨k,hk⟩:=hKij
  have hji : j≠i:=(Finset.mem_erase.mp hj).1
  have hjK : j∈K:=(Finset.mem_erase.mp hj).2
  have hkj : k≠j:=(Finset.mem_erase.mp hk).1
  have hki : k≠i:=(Finset.mem_erase.mp ((Finset.mem_erase.mp hk).2)).1
  have hkK : k∈K:=(Finset.mem_erase.mp ((Finset.mem_erase.mp hk).2)).2
  exact D.b14_three_positive_three_fans_impossible hB hq hc hpos i j k
    hji.symm hki.symm hkj.symm
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hjK).2 (Finset.mem_filter.mp hkK).2

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
