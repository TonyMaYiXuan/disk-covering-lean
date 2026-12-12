module

public import DiskCovering.N23.Lower.Classification.B15TwoCapSupport
public import DiskCovering.N23.Lower.Classification.B15TwoCapOwners

@[expose] public section

/-! A short ear with at most one selected supporter is extracted from
the original two-cap diagram. If there is a long cap, its two middle
owners are exactly the two owners absent from the actual shallow fans.
If there are two independent short ears, their two different base edges
cannot both be the unique one-face shallow fan.

All short-ear starts, cap faces, fan endpoints and supporter labels below
are original labels. In particular no cap tip is removed from the cover.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem advance_three_ne (hB : D.B=15) (a : Fin D.B) : advance a 3≠a := by
  intro he
  have hv:=congrArg Fin.val he
  rw [advance,finRotate_iterate_val] at hv
  have ha:=a.isLt
  simp only [hB] at hv ha
  omega

theorem short_ear_tip_not_support (hq : D.outsideCentral.card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) (i : Fin D.centralBoundary.size) :
    D.supportOwner i≠advance a 1 := by
  intro he
  obtain ⟨f,hf⟩:=D.short_ear_vertices ha
  have hf' : f.val={D.boundary.owner a,D.boundary.owner (finRotate D.B a),
      D.boundary.owner (finRotate D.B (finRotate D.B a))} := by
    simpa only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply] using hf
  have hadj:=D.fanOwners_adjacent hq i (D.supportOwner i) (D.support_mem_left_fan hq i)
  rw [he] at hadj
  apply D.outer_ear_tip_no_inner_neighbor a f hf'
    (D.centralBlock_interior (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).1)
  exact voronoiDualGraph_symmetric D.center hadj

theorem short_ear_base_fan_of_no_long (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (hl : D.longChordStarts.card=0) {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),
      ({a,advance a 2} : Finset (Fin D.B))=
        {D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} := by
  obtain ⟨f,hf⟩:=D.short_ear_vertices ha
  have hne : a≠advance a 2:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a).1
  have h0 : D.boundary.owner a∈f.val := by rw [hf];simp
  have h2 : D.boundary.owner (advance a 2)∈f.val := by rw [hf];simp
  have hsecond : ∃ g : D.Face,g≠f ∧ D.boundary.owner a∈g.val ∧
      D.boundary.owner (advance a 2)∈g.val := by
    rcases DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second D.normalizedCover f h0 h2
      (D.owner_injective.ne hne) with hunit | hg
    · obtain ⟨p,hp,hp0,hp2⟩:=hunit
      rcases D.boundary.shared_unit_indices_adjacent D.normalizedCover D.rho_half
        a (advance a 2) hne hp hp0 hp2 with he | he
      · rw [D.boundary.next_eq_finRotate] at he
        have hh : a=finRotate D.B a := (finRotate D.B).injective he
        exact (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) a hh.symm).elim
      · have hh : advance a 3=a := by
          simpa only [D.boundary.next_eq_finRotate,advance,
            Function.iterate_succ_apply',Function.iterate_zero_apply] using he
        exact (D.advance_three_ne hB a hh).elim
    · exact hg
  obtain ⟨g,hgf,hg0,hg2⟩:=hsecond
  have hgouter : g∉D.outerFaces := by
    intro hg
    obtain ⟨b,hb,hgb⟩:=D.outer_face_short_of_no_long hB hl g hg
    have hab : a≠b := by
      intro he
      apply hgf
      apply Subtype.ext
      rw [←D.outerIndices_image g hg,hgb,←he,hf]
      simp only [window,Finset.image_insert,Finset.image_singleton,advance,
        Function.iterate_succ_apply',Function.iterate_zero_apply]
    have hsub : ({a,advance a 2} : Finset (Fin D.B))⊆window a∩window b := by
      intro o ho
      apply Finset.mem_inter.mpr
      constructor
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl <;>
          simp [window,advance,Function.iterate_succ_apply']
      · rw [←hgb,D.mem_outerIndices]
        simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl
        · exact hg0
        · exact hg2
    have hlo:=Finset.card_le_card hsub
    have hhi:=D.short_ear_inter_le_one hB ha hb hab
    have hc : ({a,advance a 2} : Finset (Fin D.B)).card=2 := by simp [hne]
    omega
  have hgext : g∈D.exteriorFaces := by
    apply (D.mem_exteriorFaces g).mpr
    intro hsub
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (D.centralBlock_interior (hsub hg0))
      (D.boundary.owner_boundary a)
  obtain ⟨i,k,hg⟩ | ⟨i,hg⟩ | hg:=D.exterior_face_fan_or_rim_or_cap hq g hgext
  · refine ⟨i,k,?_⟩
    have hsub : ({a,advance a 2} : Finset (Fin D.B))⊆
        {D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} := by
      intro o ho
      have hm : D.boundary.owner o∈(D.fanFace i k).val := by
        rw [hg]
        simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl
        · exact hg0
        · exact hg2
      rw [D.fanFace_vertices hq] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
      rcases hm with hm | hm | hm
      · exact (D.centralVertex_inner i (hm ▸ D.boundary.owner_boundary o)).elim
      · exact Or.inl (D.owner_injective hm)
      · exact Or.inr (D.owner_injective hm)
    apply Finset.eq_of_subset_of_card_le hsub
    have hcard : ({a,advance a 2} : Finset (Fin D.B)).card=2 := by simp [hne]
    rw [hcard]
    by_cases he : D.fanOwner hq i k.castSucc=D.fanOwner hq i k.succ <;> simp [he]
  · have he:=(D.rimFace_outer_member i (D.boundary.owner_boundary a)
      (hg.symm ▸ hg0)).trans
      (D.rimFace_outer_member i (D.boundary.owner_boundary _) (hg.symm ▸ hg2)).symm
    exact (hne (D.owner_injective he)).elim
  · exact (hgouter hg).elim

theorem short_ear_two_selected_endpoints (hq : D.outsideCentral.card=0)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) (hcard : 1<(T∩window a).card) :
    a∈T ∧ advance a 2∈T := by
  have htip : advance a 1∉T := by
    intro ht
    obtain ⟨i,hi⟩:=hT _ ht
    exact D.short_ear_tip_not_support hq ha i hi
  have single (x y : Fin D.B) (hy : y∉T)
      (hwindow : window a={y,advance a 1,x}) : (T∩window a).card≤1 := by
    have hsub : T∩window a⊆{x} := by
      intro o ho
      obtain ⟨hot,how⟩:=Finset.mem_inter.mp ho
      rw [hwindow] at how
      simp only [Finset.mem_insert,Finset.mem_singleton] at how
      rcases how with rfl | rfl | rfl
      · exact (hy hot).elim
      · exact (htip hot).elim
      · simp
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x)
  constructor
  · by_contra hn
    have hh:=single (advance a 2) a hn (by
      simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply])
    omega
  · by_contra hn
    have hh:=single a (advance a 2) hn (by
      ext o
      simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply,
        Finset.mem_insert,Finset.mem_singleton]
      tauto)
    omega

theorem short_ear_base_fan_one_of_two_selected (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) (hl : D.longChordStarts.card=0)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) (hcard : 1<(T∩window a).card) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanLength i=1 ∧
      ({a,advance a 2} : Finset (Fin D.B))=
        {D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} := by
  obtain ⟨i,k,hpair⟩:=D.short_ear_base_fan_of_no_long hB hq hl ha
  have hsel:=D.short_ear_two_selected_endpoints hq T hT ha hcard
  have hboth : ∀ o∈({D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} :
      Finset (Fin D.B)),o∈T := by
    intro o ho
    rw [←hpair] at ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact hsel.1
    · exact hsel.2
  refine ⟨i,k,?_,hpair⟩
  by_contra hlen
  have hlarge : 2≤D.fanLength i := by have hk:=k.isLt;omega
  have hinj:=D.b15_two_cap_fanPosition_injective hB hc hq
  by_cases hk : k.val=0
  · obtain ⟨j,hj⟩:=hT (D.fanOwner hq i k.succ)
      (hboth (D.fanOwner hq i k.succ) (by simp))
    have hn:=D.interior_fan_owner_not_support_of_injective hq hinj i k.succ
      (by simp) (by simp only [Fin.val_succ];omega) j
    exact hn hj.symm
  · obtain ⟨j,hj⟩:=hT _ (hboth _ (by simp : D.fanOwner hq i k.castSucc∈
      ({D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} : Finset (Fin D.B))))
    exact D.interior_fan_owner_not_support_of_injective hq hinj i k.castSucc
      (Nat.pos_of_ne_zero hk) k.isLt j hj.symm

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

include P in
/-- Equality concerns the complete original fan union, and hence proves
absence of original shallow neighbours, not just neighbours after peeling. -/
theorem two_cap_missed_owners_eq (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) :
    D.missedFanOwners hq={advance a 1,advance a 2} := by
  have hsub : D.missedFanOwners hq⊆{advance a 1,advance a 2} := by
    intro j hj
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      P.two_cap_missed_owner_middle hB hc hq hj
  apply Finset.eq_of_subset_of_card_le hsub
  rw [D.b15_two_cap_missed_owner_card_eq hB hc hq]
  by_cases he : advance a 1=advance a 2 <;> simp [he]

include P in
theorem two_cap_short_ear_selected_le_one (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0) (T : Finset (Fin D.B))
    (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    ∃ b∈D.shortEarStarts,(T∩window b).card≤1 := by
  have hn (j : Fin D.B) (hj : j∈({advance a 1,advance a 2} : Finset (Fin D.B))) : j∉T := by
    intro ht
    obtain ⟨i,hi⟩:=hT j ht
    have hm : j∈D.missedFanOwners hq := by rw [P.two_cap_missed_owners_eq hB hc hq];exact hj
    exact (Finset.mem_sdiff.mp hm).2 (hi ▸ D.support_mem_fanOwnerUnion hq i)
  have hn1 : advance a 1∉T:=hn _ (by simp)
  have hn2 : advance a 2∉T:=hn _ (by simp)
  have htwo : P.diagonal=0 ∨ P.diagonal=1 := by
    have h : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
    exact h P.diagonal
  rcases htwo with ht | ht
  · have ha : a∈D.shortEarStarts := by
      apply (D.mem_shortEarStarts a).mpr
      refine ⟨P.ear,P.face_outer 0,?_⟩
      change D.outerIndices (P.face 0)=window a
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,ht,ite_true] using P.face_indices 0
    refine ⟨a,ha,?_⟩
    have hsub : T∩window a⊆{a} := by
      intro o ho
      obtain ⟨hot,how⟩:=Finset.mem_inter.mp ho
      have hw : window a={a,advance a 1,advance a 2} := by
        simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hw] at how
      simp only [Finset.mem_insert,Finset.mem_singleton] at how
      rcases how with rfl | rfl | rfl
      · simp
      · exact (hn1 hot).elim
      · exact (hn2 hot).elim
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)
  · have ha : advance a 1∈D.shortEarStarts := by
      apply (D.mem_shortEarStarts _).mpr
      refine ⟨P.ear,P.face_outer 0,?_⟩
      change D.outerIndices (P.face 0)=window (advance a 1)
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,ht,ite_true,ite_eq_right (by decide : (1 : Fin 2)≠0)]
        using P.face_indices 0
    refine ⟨advance a 1,ha,?_⟩
    have hsub : T∩window (advance a 1)⊆{advance a 3} := by
      intro o ho
      obtain ⟨hot,how⟩:=Finset.mem_inter.mp ho
      have hw : window (advance a 1)={advance a 1,advance a 2,advance a 3} := by
        simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hw] at how
      simp only [Finset.mem_insert,Finset.mem_singleton] at how
      rcases how with rfl | rfl | rfl
      · exact (hn1 hot).elim
      · exact (hn2 hot).elim
      · simp
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

end LongCap

/-- Only uniqueness of a one-face fan is needed. Its existence is not
assumed here; two bad short ears would themselves force its existence. -/
theorem b15_two_cap_short_ear_selected_le_one (hB : D.B=15) (hc : D.capCount=2)
    (hq : D.outsideCentral.card=0)
    (hone : ∀ i j : Fin D.centralBoundary.size,D.fanLength i=1 → D.fanLength j=1 → i=j)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    ∃ a∈D.shortEarStarts,(T∩window a).card≤1 := by
  by_cases hl : D.longChordStarts.card=0
  · have hcount : D.shortEarStarts.card=2 := by
      have h:=D.b15_cap_count_eq hB
      rw [hc,hl,Nat.add_zero] at h
      exact h.symm
    let e : Fin 2↪o Fin D.B:=D.shortEarStarts.orderEmbOfFin hcount
    have he (i : Fin 2) : e i∈D.shortEarStarts:=D.shortEarStarts.orderEmbOfFin_mem hcount i
    have hne : e 0≠e 1:=e.injective.ne (by decide)
    by_cases h0 : (T∩window (e 0)).card≤1
    · exact ⟨e 0,he 0,h0⟩
    by_cases h1 : (T∩window (e 1)).card≤1
    · exact ⟨e 1,he 1,h1⟩
    obtain ⟨i,k,hi,hki⟩:=D.short_ear_base_fan_one_of_two_selected hB hc hq hl
      T hT (he 0) (by omega)
    obtain ⟨j,l,hj,hlj⟩:=D.short_ear_base_fan_one_of_two_selected hB hc hq hl
      T hT (he 1) (by omega)
    have hij:=hone i j hi hj
    subst j
    have hkl : k=l := by
      apply Fin.ext
      have hk:=k.isLt
      have hl:=l.isLt
      simp only [hi] at hk hl
      omega
    subst l
    have hp : ({e 0,advance (e 0) 2} : Finset (Fin D.B))=
        {e 1,advance (e 1) 2}:=hki.trans hlj.symm
    have hsub : ({e 0,advance (e 0) 2} : Finset (Fin D.B))⊆window (e 0)∩window (e 1) := by
      intro o ho
      apply Finset.mem_inter.mpr
      constructor
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
      · rw [hp] at ho
        simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
    have hpair : ({e 0,advance (e 0) 2} : Finset (Fin D.B)).card=2 := by
      have hn:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
        ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB (e 0)).1
      simp [hn]
    have hlo:=Finset.card_le_card hsub
    have hhi:=D.short_ear_inter_le_one hB (he 0) (he 1) hne
    omega
  · obtain ⟨a,ha⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hl)
    obtain ⟨P⟩:=D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
    exact P.two_cap_short_ear_selected_le_one hB hc hq T hT

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
