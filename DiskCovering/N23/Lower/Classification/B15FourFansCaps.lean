module

public import DiskCovering.N23.Lower.Classification.B15Caps
public import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster
public import DiskCovering.N23.Lower.Classification.CapFanCensus
meta import DiskCovering.N23.Lower.Classification.B15AdjacentFanCluster
meta import DiskCovering.N23.Lower.Classification.CapFanCensus

@[expose] public section

/-! A five-owner shallow fan is a true consecutive five-window, for
every cap count.  Every short ear must meet it and its tip must avoid it.
Two different such ears can only have starts six steps apart.  The
actual h=3 cap classification therefore forbids all four-edge fans. -/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

namespace B15FourFansCaps

def window5 {b : ℕ} (a : Fin b) : Finset (Fin b) :=
  Finset.univ.filter (fun j=>DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a j≤4)

def Compatible {b : ℕ} (a i : Fin b) : Prop :=
  finRotate b i∉window5 a ∧ ¬Disjoint (window5 a) (DiskCovering.N23.Lower.Classification.B15ShortEars.window i)

instance {b : ℕ} (a i : Fin b) : Decidable (Compatible a i) := by
  unfold Compatible window5
  infer_instance

theorem window_card_check : ∀ b : Fin 16,b.val=15 →
    ∀ a : Fin b.val,(window5 a).card=5 := by native_decide

theorem compatible_ear_count_check : ∀ b : Fin 16,b.val=15 →
    ∀ a : Fin b.val,((Finset.univ : Finset (Fin b.val)).filter (Compatible a)).card≤2 := by
  native_decide

theorem five_window_common_edge_check : ∀ b : Fin 16,b.val=15 →
    ∀ a c : Fin b.val,2≤(window5 a∩window5 c).card →
      ∃ o : Fin b.val,o∈window5 a ∧ finRotate b.val o∈window5 a ∧
        o∈window5 c ∧ finRotate b.val o∈window5 c := by native_decide

theorem two_ear_span_check : ∀ b : Fin 16,b.val=15 →
    ∀ a i j : Fin b.val,i≠j → Compatible a i → Compatible a j →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j=6 := by native_decide

def longShortStart {b : ℕ} (a : Fin b) (t : Fin 2) : Fin b :=
  if t=0 then a else DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 1

theorem long_disjoint_check : ∀ b : Fin 16,b.val=15 →
    ∀ a i : Fin b.val,∀ t : Fin 2,
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (longShortStart a t) i=6 →
      Disjoint (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (DiskCovering.N23.Lower.Classification.B15ShortEars.window i) := by native_decide

end B15FourFansCaps

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

theorem four_fan_original_window (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=4) :
    ∃ a : Fin D.B,D.fanOwners hq i=DiskCovering.N23.Lower.Classification.B15FourFansCaps.window5 a := by
  obtain ⟨a,ha⟩:=D.ownerNeighbors_window (D.centralBoundary.vertex i)
  refine ⟨a,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro o ho
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h:=ha _ (D.fanOwner_neighbor hq i k)
    omega
  · rw [DiskCovering.N23.Lower.Classification.B15FourFansCaps.window_card_check
      ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a,D.fanOwners_card,hi]

theorem fan_boundary_pair_face (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (a : Fin D.B)
    (ha : a∈D.fanOwners hq i) (hb : finRotate D.B a∈D.fanOwners hq i) :
    (D.boundaryFace a).val={D.centralBoundary.vertex i,D.boundary.owner a,
      D.boundary.owner (finRotate D.B a)} := by
  have hsa:=D.fanOwners_adjacent hq i a ha
  have hsb:=D.fanOwners_adjacent hq i _ hb
  obtain ⟨f,hf⟩:=D.three_cycle_is_face hsa (D.owner_next_adjacent a)
    (voronoiDualGraph_symmetric D.center hsb)
  have he : f=D.boundaryFace a := by
    apply D.boundaryFace_unique a f
    · rw [hf];simp
    · rw [D.boundary.next_eq_finRotate,hf];simp
  rwa [he] at hf

theorem four_fan_intersection_any_cap (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i j : Fin D.centralBoundary.size) (hij : i≠j)
    (hi : D.fanLength i=4) (hj : D.fanLength j=4) :
    (D.fanOwners hq i∩D.fanOwners hq j).card≤1 := by
  obtain ⟨a,ha⟩:=D.four_fan_original_window hB hq i hi
  obtain ⟨b,hb⟩:=D.four_fan_original_window hB hq j hj
  by_contra hcard
  rw [ha,hb] at hcard
  obtain ⟨o,hoa,hna,hob,hnb⟩:=DiskCovering.N23.Lower.Classification.B15FourFansCaps.five_window_common_edge_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b (by omega)
  have hfi:=D.fan_boundary_pair_face hq i o (ha.symm ▸ hoa) (ha.symm ▸ hna)
  have hfj:=D.fan_boundary_pair_face hq j o (hb.symm ▸ hob) (hb.symm ▸ hnb)
  have hm : D.centralBoundary.vertex i∈(D.boundaryFace o).val := by rw [hfi];simp
  rw [hfj] at hm
  rcases (show D.centralBoundary.vertex i=D.centralBoundary.vertex j ∨
      D.centralBoundary.vertex i=D.boundary.owner o ∨
      D.centralBoundary.vertex i=D.boundary.owner (finRotate D.B o) by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm) with h | h | h
  · exact hij (D.centralBoundary.vertex.injective h)
  · exact D.centralVertex_inner i (h.symm ▸ D.boundary.owner_boundary _)
  · exact D.centralVertex_inner i (h.symm ▸ D.boundary.owner_boundary _)

theorem b15_four_fan_unique_any_cap (hB : D.B=15) (hq : D.outsideCentral.card=0)
    {i j : Fin D.centralBoundary.size}
    (hi : D.fanLength i=4) (hj : D.fanLength j=4) : i=j := by
  by_contra hij
  have hSi : (D.fanOwners hq i).card=5 := by rw [D.fanOwners_card,hi]
  have hSj : (D.fanOwners hq j).card=5 := by rw [D.fanOwners_card,hj]
  by_cases hd : Disjoint (D.fanOwners hq i) (D.fanOwners hq j)
  · exact D.b15_no_disjoint_five_clusters hB _ _ hSi hSj hd
      (D.center (D.centralBoundary.vertex i)) (D.center (D.centralBoundary.vertex j))
      (D.fanOwners_close hq i) (D.fanOwners_close hq j)
  · have ho : ∃ o,o∈D.fanOwners hq i ∧ o∈D.fanOwners hq j := by
      by_contra hn
      apply hd
      exact Finset.disjoint_left.mpr (fun o hoi hoj=>hn ⟨o,hoi,hoj⟩)
    obtain ⟨o,hoi,hoj⟩:=ho
    have hsmall:=D.four_fan_intersection_any_cap hB hq i j hij hi hj
    have hcount:=Finset.card_union_add_card_inter (D.fanOwners hq i) (D.fanOwners hq j)
    have hu : 9≤(D.fanOwners hq i∪D.fanOwners hq j).card := by omega
    exact D.b15_no_shared_nine_cluster hB _ _ hu o hoi hoj
      (D.center (D.centralBoundary.vertex i)) (D.center (D.centralBoundary.vertex j))
      (D.fanOwners_close hq i) (D.fanOwners_close hq j)

theorem b15_at_most_one_four_fan_any_cap (hB : D.B=15) (hq : D.outsideCentral.card=0) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=4)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact D.b15_four_fan_unique_any_cap hB hq (Finset.mem_filter.mp hi).2
    (Finset.mem_filter.mp hj).2

theorem short_ear_tip_not_in_fan (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    finRotate D.B a∉D.fanOwners hq i := by
  intro hm
  have hadj:=D.fanOwners_adjacent hq i _ hm
  obtain ⟨f,hf⟩:=D.short_ear_vertices ha
  have hf' : f.val={D.boundary.owner a,D.boundary.owner (finRotate D.B a),
      D.boundary.owner (finRotate D.B (finRotate D.B a))} := by
    simpa only [DiskCovering.N23.Lower.Classification.B15ShortEars.advance,Function.iterate_succ_apply',
      Function.iterate_zero_apply] using hf
  exact D.outer_ear_tip_no_inner_neighbor a f hf'
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i))
    (voronoiDualGraph_symmetric D.center hadj)

theorem four_fan_meets_short_ear (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=4)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    ¬Disjoint (D.fanOwners hq i) (DiskCovering.N23.Lower.Classification.B15ShortEars.window a) := by
  intro hdis
  obtain ⟨f,hf,hidx⟩:=(D.mem_shortEarStarts a).mp ha
  rw [←hidx] at hdis
  apply D.b15_no_five_triple_clusters hB _ _
    (by rw [D.fanOwners_card,hi]) (D.outerIndices_card f hf) hdis
    (D.center (D.centralBoundary.vertex i)) (D.witness f)
  · exact D.fanOwners_close hq i
  · exact fun _ hj=>D.outerIndices_witness f hj

theorem four_fan_ear_compatible (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=4)
    (a : Fin D.B) (hwin : D.fanOwners hq i=DiskCovering.N23.Lower.Classification.B15FourFansCaps.window5 a)
    {j : Fin D.B} (hj : j∈D.shortEarStarts) : DiskCovering.N23.Lower.Classification.B15FourFansCaps.Compatible a j := by
  refine ⟨?_,?_⟩
  · rw [←hwin]
    exact D.short_ear_tip_not_in_fan hq i hj
  · rw [←hwin]
    exact D.four_fan_meets_short_ear hB hq i hi hj

theorem four_fan_short_ears_at_most_two (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=4) :
    D.shortEarStarts.card≤2 := by
  obtain ⟨a,ha⟩:=D.four_fan_original_window hB hq i hi
  have hsub : D.shortEarStarts⊆Finset.univ.filter (DiskCovering.N23.Lower.Classification.B15FourFansCaps.Compatible a) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.four_fan_ear_compatible hB hq i hi a ha hj⟩
  exact (Finset.card_le_card hsub).trans (DiskCovering.N23.Lower.Classification.B15FourFansCaps.compatible_ear_count_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a)

/-- This sharp restriction applies to any two real ears, without assuming
they form all the caps or that their intervening outer faces are known. -/
theorem four_fan_two_ear_span (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=4)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) (hab : a≠b) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b=6 := by
  obtain ⟨s,hs⟩:=D.four_fan_original_window hB hq i hi
  exact DiskCovering.N23.Lower.Classification.B15FourFansCaps.two_ear_span_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB s a b hab
    (D.four_fan_ear_compatible hB hq i hi s hs ha)
    (D.four_fan_ear_compatible hB hq i hi s hs hb)

theorem long_cap_short_start {a : Fin D.B} (P : D.LongCap a) :
    DiskCovering.N23.Lower.Classification.B15FourFansCaps.longShortStart a P.diagonal∈D.shortEarStarts := by
  apply (D.mem_shortEarStarts _).mpr
  refine ⟨P.ear,P.face_outer 0,?_⟩
  have h := P.face_indices 0
  change D.outerIndices P.ear = _ at h
  by_cases hd : P.diagonal=0
  · simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,DiskCovering.N23.Lower.Classification.B15FourFansCaps.longShortStart,ite_true,ite_eq_left hd] using h
  · simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,DiskCovering.N23.Lower.Classification.B15FourFansCaps.longShortStart,ite_true,ite_eq_right hd] using h

theorem four_fan_long_cap_second_ear_false (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size)
    (hi : D.fanLength i=4) {a : Fin D.B} (ha : a∈D.longChordStarts)
    (hshort : 2≤D.shortEarStarts.card) : False := by
  obtain ⟨P⟩:=D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
  let s:=DiskCovering.N23.Lower.Classification.B15FourFansCaps.longShortStart a P.diagonal
  have hs : s∈D.shortEarStarts := D.long_cap_short_start P
  have hex : ∃ b∈D.shortEarStarts,b≠s := by
    by_contra hn
    have hall (b : Fin D.B) (hb : b∈D.shortEarStarts) : b=s := by
      by_contra hbs
      exact hn ⟨b,hb,hbs⟩
    have hle : D.shortEarStarts.card≤1 := Finset.card_le_one.mpr
      (fun b hb c hc=>(hall b hb).trans (hall c hc).symm)
    omega
  obtain ⟨b,hb,hbs⟩:=hex
  have hspan:=D.four_fan_two_ear_span hB hq i hi hs hb hbs.symm
  have hdis:=DiskCovering.N23.Lower.Classification.B15FourFansCaps.long_disjoint_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b P.diagonal hspan
  have h4:=D.ownerArcBlock_card hB a 4 (by omega)
  obtain ⟨f,hf,hfb⟩:=(D.mem_shortEarStarts b).mp hb
  have h3 : (DiskCovering.N23.Lower.Classification.B15ShortEars.window b).card=3 := by
    rw [←hfb]
    exact D.outerIndices_card f hf
  have hu : (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4∪DiskCovering.N23.Lower.Classification.B15ShortEars.window b).card=7 := by
    rw [Finset.card_union_of_disjoint hdis,h4,h3]
  exact D.b15_no_seven_owner_blocks hB _ _ (by omega)
    (D.b15_owner_block_short hB a 4 (Or.inr rfl) ((D.mem_longChordStarts a).mp ha))
    (D.short_ear_block_short hB hb)

/-- The entire actual h=3 family has outer fan length at most three.
The proof covers three short ears and a long cap with another short ear. -/
theorem b15_three_caps_fan_le_three (hB : D.B=15) (hc : D.capCount=3)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size) :
    D.fanLength i≤3 := by
  by_contra h
  have hb:=D.fanLength_bound hq i
  have hi : D.fanLength i=4 := by rw [hB] at hb;omega
  have hcount:=D.b15_cap_count_eq hB
  have hlong:=D.b15_long_chord_count_le_one hB
  have hshort:=D.four_fan_short_ears_at_most_two hB hq i hi
  have hlpos : 0<D.longChordStarts.card := by omega
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hlpos
  exact D.four_fan_long_cap_second_ear_false hB hq i hi ha (by omega)

/-- The complete B15 family, including every positive-cap branch, has
at least three genuine fans with two or more original OOI faces. -/
theorem b15_at_least_three_two_fans (hB : D.B=15) :
    3≤((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>2≤D.fanLength i)).card := by
  have hq:=(D.fifteen_owner_central_counts hB).2.2
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum:=D.fanLength_sum_add_caps hq
  rw [hB] at hsum
  have hcaps:=D.b15_capCount_le_three hB
  by_cases hc : D.capCount=3
  · have hp (i : Fin D.centralBoundary.size) :
        D.fanLength i≤1+(if 2≤D.fanLength i then 2 else 0) := by
      have h:=D.b15_three_caps_fan_le_three hB hc hq i
      split_ifs <;> omega
    have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hp i)
    have he : (∑ i : Fin D.centralBoundary.size,(1+(if 2≤D.fanLength i then 2 else 0)))=
        7+2*((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
          (fun i=>2≤D.fanLength i)).card := by
      simp [Finset.sum_add_distrib,Finset.sum_ite,hsize,Nat.mul_comm]
    rw [he] at hs
    omega
  · have hp (i : Fin D.centralBoundary.size) :
        D.fanLength i≤1+(if 2≤D.fanLength i then 2 else 0)+
          (if D.fanLength i=4 then 1 else 0) := by
      have h:=D.fanLength_bound hq i
      rw [hB] at h
      split_ifs <;> omega
    have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hp i)
    have he : (∑ i : Fin D.centralBoundary.size,(1+(if 2≤D.fanLength i then 2 else 0)+
          (if D.fanLength i=4 then 1 else 0)))=
        7+2*((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
          (fun i=>2≤D.fanLength i)).card+
          ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
            (fun i=>D.fanLength i=4)).card := by
      simp [Finset.sum_add_distrib,Finset.sum_ite,hsize,Nat.mul_comm]
    rw [he] at hs
    have hfour:=D.b15_at_most_one_four_fan_any_cap hB hq
    omega

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
