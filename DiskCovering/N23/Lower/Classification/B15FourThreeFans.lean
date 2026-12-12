module

public import DiskCovering.N23.Lower.Classification.B15TwoCapOwners
public import DiskCovering.N23.Lower.Geometry.SharpRadialCluster
public import DiskCovering.N23.Lower.Geometry.CloseRadialClusters

@[expose] public section

/-! Actual two-cap configurations with four three-face fans. The fan
census leaves exactly one face outside those four fans. Its two endpoints
and the zero fans are therefore already present among the selected fan
owners. This is proved on the original rim using its first/last support
identities, without constructing a new cap collar.

Two separated pairs of adjacent three-fans are excluded by the sharp
two-radial-cluster budget. A run of three consecutive three-fans is
excluded by the close-witness budget. The possible 2+1+1 arrangement of
four three-fans is deliberately not identified with either subdomain.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (b15_no_close_radial_clusters no_two_radial_clusters)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

structure FourThreeFrame (D : StrictVoronoiCover) where
  boundary : D.B=15
  caps : D.capCount=2
  selected : Finset (Fin D.centralBoundary.size)
  selected_card : selected.card=4
  selected_length : ∀ i∈selected,D.fanLength i=3

namespace FourThreeFrame
variable {D : StrictVoronoiCover} (F : FourThreeFrame D)

abbrev outside : D.outsideCentral.card=0 := (D.fifteen_owner_central_counts F.boundary).2.2

include F in
theorem rim_size : D.centralBoundary.size=7 :=
  D.centralBoundary_size.trans (D.fifteen_owner_central_counts F.boundary).1

def rest : Finset (Fin D.centralBoundary.size):=Finset.univ\F.selected

theorem mem_rest (i : Fin D.centralBoundary.size) : i∈F.rest ↔ i∉F.selected := by
  simp only [rest,Finset.mem_sdiff,Finset.mem_univ,true_and]

include F in
theorem fan_sum : (∑ i : Fin D.centralBoundary.size,D.fanLength i)=13 := by
  have h:=D.fanLength_sum_add_caps F.outside
  rw [F.boundary,F.caps] at h
  omega

theorem selected_sum : (∑ i∈F.selected,D.fanLength i)=12 := by
  calc
    _=∑ i∈F.selected,(3 : ℕ) := Finset.sum_congr rfl (fun i hi=>F.selected_length i hi)
    _=12 := by simp [F.selected_card]

theorem rest_sum : (∑ i∈F.rest,D.fanLength i)=1 := by
  have hdis : Disjoint F.selected F.rest := by
    apply Finset.disjoint_left.mpr
    intro i hi hr
    exact (F.mem_rest i).mp hr hi
  have hunion : F.selected∪F.rest=Finset.univ := by
    ext i
    simp only [rest,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    tauto
  have he : (∑ i : Fin D.centralBoundary.size,D.fanLength i)=
      (∑ i∈F.selected,D.fanLength i)+(∑ i∈F.rest,D.fanLength i) := by
    rw [←hunion,Finset.sum_union hdis]
  rw [F.fan_sum,F.selected_sum] at he
  omega

theorem rest_length_le_one {i : Fin D.centralBoundary.size} (hi : i∉F.selected) :
    D.fanLength i≤1 := by
  have h:=Finset.single_le_sum (f:=D.fanLength) (fun j _=>Nat.zero_le (D.fanLength j))
    ((F.mem_rest i).mpr hi)
  exact h.trans_eq F.rest_sum

theorem rest_positive_exists : ∃ p∈F.rest,0<D.fanLength p := by
  by_contra hn
  push Not at hn
  have hz : ∑ i∈F.rest,D.fanLength i=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h:=hn i hi
    omega
  have h:=F.rest_sum
  omega

def oneIndex : Fin D.centralBoundary.size:=Classical.choose F.rest_positive_exists

theorem one_not_selected : F.oneIndex∉F.selected :=
  (F.mem_rest _).mp (Classical.choose_spec F.rest_positive_exists).1

theorem one_length : D.fanLength F.oneIndex=1 := by
  have hp : 0 < D.fanLength F.oneIndex := (Classical.choose_spec F.rest_positive_exists).2
  have hu:=F.rest_length_le_one F.one_not_selected
  omega

theorem rest_zero {i : Fin D.centralBoundary.size} (hi : i∉F.selected)
    (hne : i≠F.oneIndex) : D.fanLength i=0 := by
  have hsub : ({i,F.oneIndex} : Finset (Fin D.centralBoundary.size))⊆F.rest := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (F.mem_rest _).mpr hi
    · exact (F.mem_rest _).mpr F.one_not_selected
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _=>Nat.zero_le (D.fanLength j))
  rw [F.rest_sum] at h
  simp only [Finset.sum_pair hne,F.one_length] at h
  omega

theorem rest_nonzero_eq_one {i : Fin D.centralBoundary.size} (hi : i∉F.selected)
    (hn : D.fanLength i≠0) : i=F.oneIndex := by
  by_contra hne
  exact hn (F.rest_zero hi hne)

def previous (_F : FourThreeFrame D) (i : Fin D.centralBoundary.size) : Fin D.centralBoundary.size:=
  (finRotate D.centralBoundary.size).symm i

theorem previous_next (i : Fin D.centralBoundary.size) :
    finRotate D.centralBoundary.size (F.previous i)=i :=
  (finRotate D.centralBoundary.size).apply_symm_apply i

theorem next_previous (i : Fin D.centralBoundary.size) :
    F.previous (finRotate D.centralBoundary.size i)=i :=
  (finRotate D.centralBoundary.size).symm_apply_apply i

include F in
theorem next_ne (i : Fin D.centralBoundary.size) : finRotate D.centralBoundary.size i≠i :=
  DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by rw [F.rim_size];decide) i

include F in
theorem next_next_ne (i : Fin D.centralBoundary.size) :
    finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)≠i :=
  DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne (by rw [F.rim_size];decide) i

include F in
private theorem next_three_ne (i : Fin D.centralBoundary.size) :
    finRotate D.centralBoundary.size (finRotate D.centralBoundary.size
      (finRotate D.centralBoundary.size i))≠i := by
  intro he
  have hv:=congrArg Fin.val he
  simp only [finRotate_val,Nat.mod_add_mod,F.rim_size] at hv
  have hi : i.val < 7 := i.isLt.trans_le F.rim_size.le
  omega

include F in
private theorem next_four_ne (i : Fin D.centralBoundary.size) :
    finRotate D.centralBoundary.size (finRotate D.centralBoundary.size
      (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)))≠i := by
  intro he
  have hv:=congrArg Fin.val he
  simp only [finRotate_val,Nat.mod_add_mod,F.rim_size] at hv
  have hi : i.val < 7 := i.isLt.trans_le F.rim_size.le
  omega

theorem previous_ne_next (i : Fin D.centralBoundary.size) :
    F.previous i≠finRotate D.centralBoundary.size i := by
  intro he
  have h:=congrArg (finRotate D.centralBoundary.size) he
  rw [F.previous_next] at h
  exact F.next_next_ne i h.symm

theorem previous_ne_next_next (i : Fin D.centralBoundary.size) :
    F.previous i≠finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i) := by
  intro he
  have h:=congrArg (finRotate D.centralBoundary.size) he
  rw [F.previous_next] at h
  exact F.next_three_ne i h.symm

theorem previous_previous_ne_next (i : Fin D.centralBoundary.size) :
    F.previous (F.previous i)≠finRotate D.centralBoundary.size i := by
  intro he
  have h:=congrArg (fun j=>finRotate D.centralBoundary.size (finRotate D.centralBoundary.size j)) he
  rw [F.previous_next,F.previous_next] at h
  exact F.next_three_ne i h.symm

theorem previous_previous_ne_next_next (i : Fin D.centralBoundary.size) :
    F.previous (F.previous i)≠finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i) := by
  intro he
  have h:=congrArg (fun j=>finRotate D.centralBoundary.size (finRotate D.centralBoundary.size j)) he
  rw [F.previous_next,F.previous_next] at h
  exact F.next_four_ne i h.symm

def selectedOwners : Finset (Fin D.B):=F.selected.biUnion (D.fanOwners F.outside)

theorem selected_owner {i : Fin D.centralBoundary.size} (hi : i∈F.selected)
    {o : Fin D.B} (ho : o∈D.fanOwners F.outside i) : o∈F.selectedOwners :=
  Finset.mem_biUnion.mpr ⟨i,hi,ho⟩

theorem zero_support (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    D.supportOwner (F.previous i)=D.supportOwner i :=
  (D.fan_zero_iff_support_repeat F.outside i).mp hi

theorem zero_previous_nonzero (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    D.fanLength (F.previous i)≠0 := by
  intro hp
  have hn:=D.no_adjacent_zero_fans F.outside (F.previous i) hp
  rw [F.previous_next] at hn
  exact hn hi

/-- Even a support adjacent to the exceptional one-face fan is an
endpoint of a selected original fan. The two zero fans only repeat
endpoints; they cannot create an additional circle owner. -/
theorem support_selected (i : Fin D.centralBoundary.size) : D.supportOwner i∈F.selectedOwners := by
  by_cases hi : i∈F.selected
  · exact F.selected_owner hi (D.support_mem_left_fan F.outside i)
  let n:=finRotate D.centralBoundary.size i
  by_cases hn : n∈F.selected
  · exact F.selected_owner hn (D.support_mem_right_fan F.outside i)
  have left (hz : D.fanLength i=0) (hp : F.previous i∈F.selected) :
      D.supportOwner i∈F.selectedOwners := by
    rw [←F.zero_support i hz]
    exact F.selected_owner hp (D.support_mem_left_fan F.outside (F.previous i))
  by_cases hn0 : D.fanLength n=0
  · let nn:=finRotate D.centralBoundary.size n
    have hnn0 : D.fanLength nn≠0:=D.no_adjacent_zero_fans F.outside n hn0
    by_cases hnn : nn∈F.selected
    · have hs : D.supportOwner i=D.supportOwner n := by
        have h:=F.zero_support n hn0
        rw [F.next_previous] at h
        exact h
      rw [hs]
      exact F.selected_owner hnn (D.support_mem_right_fan F.outside n)
    · have hnnp : nn=F.oneIndex:=F.rest_nonzero_eq_one hnn hnn0
      have hip : i≠F.oneIndex := by
        intro he
        exact F.next_next_ne i (hnnp.trans he.symm)
      have hiz:=F.rest_zero hi hip
      have hp0:=F.zero_previous_nonzero i hiz
      have hp : F.previous i∈F.selected := by
        by_contra hp
        have hpp:=F.rest_nonzero_eq_one hp hp0
        exact F.previous_ne_next_next i (hpp.trans hnnp.symm)
      exact left hiz hp
  · have hnp : n=F.oneIndex:=F.rest_nonzero_eq_one hn hn0
    have hip : i≠F.oneIndex := by
      intro he
      exact F.next_ne i (hnp.trans he.symm)
    have hiz:=F.rest_zero hi hip
    have hp0:=F.zero_previous_nonzero i hiz
    have hp : F.previous i∈F.selected := by
      by_contra hp
      have hpp:=F.rest_nonzero_eq_one hp hp0
      exact F.previous_ne_next i (hpp.trans hnp.symm)
    exact left hiz hp

theorem rest_fanOwners_subset {i : Fin D.centralBoundary.size} (hi : i∉F.selected) :
    D.fanOwners F.outside i⊆F.selectedOwners := by
  intro o ho
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
  have hlen:=F.rest_length_le_one hi
  by_cases hk : k.val=0
  · have he : k=0:=Fin.ext hk
    rw [he,D.fanOwner_first]
    exact F.support_selected (F.previous i)
  · have he : k=Fin.last (D.fanLength i) := by
      apply Fin.ext
      have hb:=k.isLt
      simp only [Fin.val_last]
      omega
    rw [he,D.fanOwner_last]
    exact F.support_selected i

theorem fanOwnerUnion_eq : D.fanOwnerUnion F.outside=F.selectedOwners := by
  ext o
  constructor
  · intro ho
    obtain ⟨i,hi⟩:=(D.mem_fanOwnerUnion F.outside o).mp ho
    by_cases hs : i∈F.selected
    · exact F.selected_owner hs hi
    · exact F.rest_fanOwners_subset hs hi
  · intro ho
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp ho
    exact (D.mem_fanOwnerUnion F.outside o).mpr ⟨i,hi⟩

theorem selectedOwners_card : 13≤F.selectedOwners.card := by
  rw [←F.fanOwnerUnion_eq]
  exact D.b15_two_cap_fanOwnerUnion_card F.boundary F.caps F.outside

theorem overlap_next (i : Fin D.centralBoundary.size) :
    ∃ o,o∈D.fanOwners F.outside i ∧
      o∈D.fanOwners F.outside (finRotate D.centralBoundary.size i) :=
  ⟨D.supportOwner i,D.support_mem_left_fan F.outside i,D.support_mem_right_fan F.outside i⟩

theorem overlap_after_zero (i : Fin D.centralBoundary.size)
    (hz : D.fanLength (finRotate D.centralBoundary.size i)=0) :
    ∃ o,o∈D.fanOwners F.outside i ∧ o∈D.fanOwners F.outside
      (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)) := by
  refine ⟨D.supportOwner i,D.support_mem_left_fan F.outside i,?_⟩
  have hs:=F.zero_support (finRotate D.centralBoundary.size i) hz
  rw [F.next_previous] at hs
  rw [hs]
  exact D.support_mem_right_fan F.outside (finRotate D.centralBoundary.size i)

/-- Every selected fan meets another selected fan, possibly across
one zero fan. The single unselected positive fan cannot block both
directions of the original seven-cycle. -/
theorem selected_neighbor_overlap (i : Fin D.centralBoundary.size) (_hi : i∈F.selected) :
    ∃ j∈F.selected,j≠i ∧ ∃ o,o∈D.fanOwners F.outside i ∧ o∈D.fanOwners F.outside j := by
  let n:=finRotate D.centralBoundary.size i
  let p:=F.previous i
  by_cases hn : n∈F.selected
  · exact ⟨n,hn,F.next_ne i,F.overlap_next i⟩
  by_cases hp : p∈F.selected
  · have hpi : p≠i := by
      intro he
      have hh : finRotate D.centralBoundary.size p = i := F.previous_next i
      rw [he] at hh
      exact F.next_ne i hh
    obtain ⟨o,ho,hni⟩:=F.overlap_next p
    rw [F.previous_next] at hni
    exact ⟨p,hp,hpi,o,hni,ho⟩
  have backward (hpz : D.fanLength p=0)
      (hpp : F.previous p∈F.selected) :
      ∃ j∈F.selected,j≠i ∧ ∃ o,o∈D.fanOwners F.outside i ∧ o∈D.fanOwners F.outside j := by
    have hppi : F.previous p≠i := by
      intro he
      have hh:=congrArg (fun j=>finRotate D.centralBoundary.size
        (finRotate D.centralBoundary.size j)) he
      rw [F.previous_next,F.previous_next] at hh
      exact F.next_next_ne i hh.symm
    have hzero : D.fanLength (finRotate D.centralBoundary.size (F.previous p))=0 := by
      rw [F.previous_next]
      exact hpz
    obtain ⟨o,ho,hni⟩:=F.overlap_after_zero (F.previous p) hzero
    rw [F.previous_next,F.previous_next] at hni
    exact ⟨F.previous p,hpp,hppi,o,hni,ho⟩
  by_cases hn0 : D.fanLength n=0
  · let nn:=finRotate D.centralBoundary.size n
    have hnn0 : D.fanLength nn≠0:=D.no_adjacent_zero_fans F.outside n hn0
    by_cases hnn : nn∈F.selected
    · exact ⟨nn,hnn,F.next_next_ne i,F.overlap_after_zero i hn0⟩
    · have hnnp : nn=F.oneIndex:=F.rest_nonzero_eq_one hnn hnn0
      have hpone : p≠F.oneIndex := by
        intro he
        exact F.previous_ne_next_next i (he.trans hnnp.symm)
      have hpz:=F.rest_zero hp hpone
      have hpp0:=F.zero_previous_nonzero p hpz
      have hpp : F.previous p∈F.selected := by
        by_contra hpp
        have hh:=F.rest_nonzero_eq_one hpp hpp0
        exact F.previous_previous_ne_next_next i (hh.trans hnnp.symm)
      exact backward hpz hpp
  · have hnp : n=F.oneIndex:=F.rest_nonzero_eq_one hn hn0
    have hpone : p≠F.oneIndex := by
      intro he
      exact F.previous_ne_next i (he.trans hnp.symm)
    have hpz:=F.rest_zero hp hpone
    have hpp0:=F.zero_previous_nonzero p hpz
    have hpp : F.previous p∈F.selected := by
      by_contra hpp
      have hh:=F.rest_nonzero_eq_one hpp hpp0
      exact F.previous_previous_ne_next i (hh.trans hnp.symm)
    exact backward hpz hpp

theorem two_pairs_false (a b : Fin D.centralBoundary.size)
    (hselected : F.selected={a,finRotate D.centralBoundary.size a,
      b,finRotate D.centralBoundary.size b}) : False := by
  have hunion : F.selectedOwners=D.adjacentFanOwners F.outside a∪D.adjacentFanOwners F.outside b := by
    ext o
    simp only [selectedOwners,hselected,Finset.mem_biUnion,Finset.mem_insert,
      Finset.mem_singleton,DiskCovering.N23.Lower.Classification.StrictVoronoiCover.adjacentFanOwners,Finset.mem_union]
    constructor
    · rintro ⟨i,hi,ho⟩
      rcases hi with rfl | rfl | rfl | rfl <;> tauto
    · rintro ((ho | ho) | (ho | ho))
      · exact ⟨a,Or.inl rfl,ho⟩
      · exact ⟨_,Or.inr (Or.inl rfl),ho⟩
      · exact ⟨b,Or.inr (Or.inr (Or.inl rfl)),ho⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),ho⟩
  have hcard:=F.selectedOwners_card
  rw [hunion] at hcard
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.no_two_radial_clusters D) _ _ ?_
    (D.adjacentFanWitness a) (D.adjacentFanWitness b)
    (D.adjacentFanWitness_radial a) (D.adjacentFanWitness_radial b)
    (D.adjacentFanOwners_close F.outside a) (D.adjacentFanOwners_close F.outside b)
  have hB := F.boundary
  omega

theorem three_run_false (a b : Fin D.centralBoundary.size)
    (hselected : F.selected={a,finRotate D.centralBoundary.size a,
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size a),b}) : False := by
  let n:=finRotate D.centralBoundary.size a
  let nn:=finRotate D.centralBoundary.size n
  let A:=D.adjacentFanOwners F.outside a
  let N:=D.adjacentFanOwners F.outside n
  let C:=D.fanOwners F.outside b
  have hunion : F.selectedOwners=(A∪N)∪C := by
    ext o
    simp only [selectedOwners,hselected,Finset.mem_biUnion,Finset.mem_insert,
      Finset.mem_singleton,A,N,C,n,DiskCovering.N23.Lower.Classification.StrictVoronoiCover.adjacentFanOwners,Finset.mem_union]
    constructor
    · rintro ⟨i,hi,ho⟩
      rcases hi with rfl | rfl | rfl | rfl <;> tauto
    · rintro (((ho | ho) | (ho | ho)) | ho)
      · exact ⟨a,Or.inl rfl,ho⟩
      · exact ⟨_,Or.inr (Or.inl rfl),ho⟩
      · exact ⟨_,Or.inr (Or.inl rfl),ho⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),ho⟩
      · exact ⟨b,Or.inr (Or.inr (Or.inr rfl)),ho⟩
  have hb : b∈F.selected := by rw [hselected];simp
  have hC : C.card=4 := by
    dsimp only [C]
    rw [D.fanOwners_card,F.selected_length b hb]
  obtain ⟨j,hj,hjb,o,hoB,hoJ⟩:=F.selected_neighbor_overlap b hb
  have hoA : o∈A∪N := by
    rw [hselected] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hoJ)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hoJ)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hoJ)
    · exact (hjb he).elim
  have hI : 1≤((A∪N)∩C).card := by
    exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨o,Finset.mem_inter.mpr ⟨hoA,hoB⟩⟩)
  have hcard:=F.selectedOwners_card
  rw [hunion] at hcard
  have hsplit:=Finset.card_union_add_card_inter (A∪N) C
  have hten : 10≤(A∪N).card := by omega
  have hleft : length (vsub (D.adjacentFanWitness a)
      (D.center (D.centralBoundary.vertex n)))≤D.rho := by
    apply D.witness_rod_length (D.centralBoundary.outsideFace a)
    rw [D.support_face_vertices]
    simp [n]
  have hright : length (vsub (D.center (D.centralBoundary.vertex n))
      (D.adjacentFanWitness n))≤D.rho := by
    rw [length_vsub_swap]
    apply D.witness_rod_length (D.centralBoundary.outsideFace n)
    rw [D.support_face_vertices]
    simp
  have hclose : length (vsub (D.adjacentFanWitness a) (D.adjacentFanWitness n))≤2*D.rho := by
    have h:=length_vsub_triangle (D.adjacentFanWitness a)
      (D.center (D.centralBoundary.vertex n)) (D.adjacentFanWitness n)
    linarith only [h,hleft,hright]
  exact (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b15_no_close_radial_clusters D) F.boundary A N hten
    (D.adjacentFanWitness a) (D.adjacentFanWitness n)
    (D.adjacentFanWitness_radial a) (D.adjacentFanWitness_radial n) hclose
    (D.adjacentFanOwners_close F.outside a) (D.adjacentFanOwners_close F.outside n)

end FourThreeFrame

variable (D : StrictVoronoiCover)

/-- Two actual disjoint pairs of adjacent three-face fans cannot occur
when there are two original outer cap faces. The distinctness hypothesis
only identifies this specific fan arrangement; no owner-set cardinality
or geometric containment is supplied by the caller. -/
theorem b15_two_caps_no_two_three_pairs (hB : D.B=15) (hc : D.capCount=2)
    (a b : Fin D.centralBoundary.size)
    (hcard : ({a,finRotate D.centralBoundary.size a,b,finRotate D.centralBoundary.size b} :
      Finset (Fin D.centralBoundary.size)).card=4)
    (hthree : ∀ i∈({a,finRotate D.centralBoundary.size a,b,finRotate D.centralBoundary.size b} :
      Finset (Fin D.centralBoundary.size)),D.fanLength i=3) : False := by
  let F : FourThreeFrame D:=⟨hB,hc,_,hcard,hthree⟩
  exact F.two_pairs_false a b rfl

/-- Three consecutive actual three-face fans and a fourth distinct
three-face fan cannot occur in the original two-cap diagram. -/
theorem b15_two_caps_no_three_run (hB : D.B=15) (hc : D.capCount=2)
    (a b : Fin D.centralBoundary.size)
    (hcard : ({a,finRotate D.centralBoundary.size a,
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size a),b} :
      Finset (Fin D.centralBoundary.size)).card=4)
    (hthree : ∀ i∈({a,finRotate D.centralBoundary.size a,
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size a),b} :
      Finset (Fin D.centralBoundary.size)),D.fanLength i=3) : False := by
  let F : FourThreeFrame D:=⟨hB,hc,_,hcard,hthree⟩
  exact F.three_run_false a b rfl

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
