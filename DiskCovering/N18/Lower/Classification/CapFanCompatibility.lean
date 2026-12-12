module

public import DiskCovering.N18.Lower.Classification.CapFanDecoratedCaps

@[expose] public section

/-!
Pairwise compatibility is checked on the complete actual cap tables.
The unused incidence at each root belongs to its original BBI face.
Consequently two different BBI roots cannot give nested caps, and their
short original-owner arcs have disjoint interiors.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def outerNat (i : Nat) : Vertex P := P.boundary.owner (P.ownerIndex (i : ℤ))

theorem outerNat_fin (i : Fin P.boundary.count) : outerNat P i.val=P.boundary.owner i := by
  simp [outerNat]

theorem outerNat_mod (i : Nat) : outerNat P (i%P.boundary.count)=outerNat P i := by
  unfold outerNat
  congr 1
  apply Fin.ext
  have h := P.ownerIndex_val_int (i : ℤ)
  have hm := P.ownerIndex_val_int ((i%P.boundary.count : Nat) : ℤ)
  have hnat : ((i : ℤ)%(P.boundary.count : ℤ))=((i%P.boundary.count : Nat) : ℤ) := by
    simp
  rw [hnat] at h
  rw [Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast Nat.mod_lt i P.boundary.count_pos)] at hm
  exact_mod_cast hm.trans h.symm

theorem outerNat_injective_on :
    Set.InjOn (outerNat P) (Finset.range P.boundary.count : Set Nat) := by
  intro i hi j hj hij
  have hiB := Finset.mem_range.mp hi
  have hjB := Finset.mem_range.mp hj
  have he : (⟨i,hiB⟩ : Fin P.boundary.count)=⟨j,hjB⟩ := by
    apply P.boundary.owner_injective
    simpa only [← outerNat_fin P] using hij
  exact congrArg Fin.val he

theorem outerNat_image_injective {s t : Finset Nat}
    (hs : s⊆Finset.range P.boundary.count) (ht : t⊆Finset.range P.boundary.count)
    (he : s.image (outerNat P)=t.image (outerNat P)) : s=t := by
  apply Finset.Subset.antisymm
  · intro i hi
    have him : outerNat P i∈t.image (outerNat P) := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp him
    have hji' : j=i := outerNat_injective_on P (ht hj) (hs hi) hji
    exact hji' ▸ hj
  · intro j hj
    have hjm : outerNat P j∈s.image (outerNat P) := by
      rw [he]
      exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hjm
    have hij' : i=j := outerNat_injective_on P (hs hi) (ht hj) hij
    exact hij' ▸ hi

private theorem pair_set_of_sym2 {α : Type*} [DecidableEq α]
    {a b c d : α} (h : s(a,b)=s(c,d)) : ({a,b} : Finset α)={c,d} := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · simp [Finset.pair_comm]

private theorem sym2_of_pair_set {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a≠b) (h : ({a,b} : Finset α)={c,d}) : s(a,b)=s(c,d) := by
  have ha : a=c ∨ a=d := by
    have hm : a∈({c,d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hb : b=c ∨ b=d := by
    have hm : b∈({c,d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hab rfl)

theorem outer_pair_boundary {a b : Nat} (ha : a<P.boundary.count)
    (hb : b<P.boundary.count) (hab : a≠b) :
    boundaryEdge P s(outerNat P a,outerNat P b) ↔
      ({a,b} : Finset Nat)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet P.boundary.count := by
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi' : s(outerNat P i.val,outerNat P ((i.val+1)%P.boundary.count))=
        s(outerNat P a,outerNat P b) := by
      simpa only [outerNat_fin P,← finRotate_val,ActualDisk.next] using hi
    have hsets := pair_set_of_sym2 hi'
    have hnat : ({i.val,(i.val+1)%P.boundary.count} : Finset Nat)={a,b} := by
      apply outerNat_image_injective P
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_range.mpr i.isLt
        · exact Finset.mem_range.mpr (Nat.mod_lt _ P.boundary.count_pos)
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
      · simpa only [Finset.image_insert,Finset.image_singleton] using hsets
    exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,hnat⟩
  · intro he
    obtain ⟨i,hi,hset⟩ := Finset.mem_image.mp he
    have hiB := Finset.mem_range.mp hi
    have hsym := sym2_of_pair_set hab hset.symm
    have hp := congrArg (Sym2.map (outerNat P)) hsym
    apply Finset.mem_image.mpr
    refine ⟨⟨i,hiB⟩,Finset.mem_univ _,?_⟩
    have hf : outerNat P ((i+1)%P.boundary.count)=
        P.boundary.owner (next P ⟨i,hiB⟩) := by
      have hrot : (next P ⟨i,hiB⟩).val = (i+1)%P.boundary.count := by
        exact finRotate_val ⟨i,hiB⟩
      rw [← hrot]
      exact outerNat_fin P _
    change s(outerNat P a,outerNat P b) =
      s(outerNat P i,outerNat P ((i+1)%P.boundary.count)) at hp
    rw [outerNat_fin P ⟨i,hiB⟩,hf] at hp
    exact hp.symm

theorem DecoratedRootCap.faces_bounded {f : BBIFace P} (C : DecoratedRootCap P f)
    (s : Finset Nat) (hs : s∈(C.positioned P).faces P.boundary.count) :
    s⊆Finset.range P.boundary.count := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact Finset.mem_range.mpr (Nat.mod_lt _ P.boundary.count_pos)

theorem DecoratedRootCap.faces_literal {f : BBIFace P} (C : DecoratedRootCap P f) :
    ((C.positioned P).faces P.boundary.count).image (fun s => s.image (outerNat P))=
      (Finset.univ.filter (fun g : Face P => C.coeff g≠0)).image Subtype.val := by
  rw [C.literal_faces]
  simp only [Census.PositionedCap.faces,DecoratedRootCap.positioned,capActualFaces,
    DiskCovering.N18.Lower.Classification.Census.tableSets,DiskCovering.N18.Lower.Classification.Census.list_toFinset_map,Finset.image_image]
  apply Finset.image_congr
  intro s hs
  change (s.toFinset.image (fun j => (C.first.val+j)%P.boundary.count)).image (outerNat P) =
    s.toFinset.image (fun j : Nat => P.boundary.owner (P.ownerIndex ((C.first.val : ℤ)+(j : ℤ))))
  rw [Finset.image_image]
  apply Finset.image_congr
  intro j hj
  change outerNat P ((C.first.val+j)%P.boundary.count) =
    P.boundary.owner (P.ownerIndex ((C.first.val : ℤ)+(j : ℤ)))
  rw [outerNat_mod]
  simp only [outerNat,Nat.cast_add]

theorem DecoratedRootCap.faces_actual {f : BBIFace P} (C : DecoratedRootCap P f)
    (s : Finset Nat) (hs : s∈(C.positioned P).faces P.boundary.count) :
    ∃ g : Face P, BBB P g ∧ g.val=s.image (outerNat P) := by
  have hm : s.image (outerNat P)∈
      (Finset.univ.filter (fun g : Face P => C.coeff g≠0)).image Subtype.val := by
    rw [← C.faces_literal P]
    exact Finset.mem_image.mpr ⟨s,hs,rfl⟩
  obtain ⟨g,hg,hvalue⟩ := Finset.mem_image.mp hm
  exact ⟨g,C.onlyBBB g (Finset.mem_filter.mp hg).2,hvalue⟩

theorem DecoratedRootCap.root_literal {f : BBIFace P} (C : DecoratedRootCap P f) :
    ((C.positioned P).root P.boundary.count).image (outerNat P)=
      {P.boundary.owner (f.owner0 P),P.boundary.owner (f.owner1 P)} := by
  simp only [Census.PositionedCap.root,DecoratedRootCap.positioned,
    Finset.image_insert,Finset.image_singleton,outerNat_mod]
  exact pair_set_of_sym2 C.root_eq.symm

theorem DecoratedRootCap.root_card {f : BBIFace P} (C : DecoratedRootCap P f) :
    ((C.positioned P).root P.boundary.count).card=2 := by
  have hc := congrArg Finset.card (C.root_literal P)
  have hn := P.boundary.owner_injective.ne (f.owner_pair P).1
  have hle := Finset.card_image_le (s:=(C.positioned P).root P.boundary.count)
    (f:=outerNat P)
  have hup : ((C.positioned P).root P.boundary.count).card≤2 := by
    simp only [Census.PositionedCap.root]
    exact Finset.card_le_two
  simp only [Finset.card_pair hn] at hc
  omega

theorem DecoratedRootCap.root_bounded {f : BBIFace P} (C : DecoratedRootCap P f) :
    (C.positioned P).root P.boundary.count⊆Finset.range P.boundary.count := by
  intro j hj
  simp only [Census.PositionedCap.root,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;>
    exact Finset.mem_range.mpr (Nat.mod_lt _ P.boundary.count_pos)

theorem DecoratedRootCap.root_index_pair {f : BBIFace P} (C : DecoratedRootCap P f) :
    (C.positioned P).root P.boundary.count={(f.owner0 P).val,(f.owner1 P).val} := by
  apply outerNat_image_injective P (C.root_bounded P)
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      exact Finset.mem_range.mpr (Fin.isLt _)
  · simpa only [Finset.image_insert,Finset.image_singleton,outerNat_fin P]
      using C.root_literal P

/-- Transfer incidence of an arbitrary subset of literal outer triangles
to the same original actual faces.  There is no recomputed triangulation
or abstract disk in this transfer. -/
theorem outer_table_incidence (fs : Finset (Finset Nat))
    (hbounded : ∀ s∈fs, s⊆Finset.range P.boundary.count)
    (hactual : ∀ s∈fs, ∃ g : Face P, BBB P g ∧ g.val=s.image (outerNat P))
    {a b : Nat} (ha : a<P.boundary.count) (hb : b<P.boundary.count) (hab : a≠b) :
    DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity fs {a,b} ≤
      (Finset.univ.filter (fun g : Face P =>
        BBB P g ∧ incident P g s(outerNat P a,outerNat P b))).card := by
  obtain ⟨D⟩ := originFace_exists P
  let key (s : Finset Nat) : Face P :=
    if hs : s∈fs then Classical.choose (hactual s hs) else D.face
  have hkey (s : Finset Nat) (hs : s∈fs) :
      BBB P (key s) ∧ (key s).val=s.image (outerNat P) := by
    dsimp [key]
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hactual s hs)
  apply Finset.card_le_card_of_injOn key
  · intro s hs
    obtain ⟨hs,hpair⟩ := Finset.mem_filter.mp hs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(hkey s hs).1,?_⟩
    apply (pair_incident_iff P _ _ _).2
    refine ⟨?_,?_,?_⟩
    · exact fun h => hab (outerNat_injective_on P
        (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h)
    · rw [(hkey s hs).2]
      exact Finset.mem_image.mpr ⟨a,hpair (by simp),rfl⟩
    · rw [(hkey s hs).2]
      exact Finset.mem_image.mpr ⟨b,hpair (by simp),rfl⟩
  · intro s hs t ht he
    have hsf := (Finset.mem_filter.mp hs).1
    have htf := (Finset.mem_filter.mp ht).1
    apply outerNat_image_injective P (hbounded s hsf) (hbounded t htf)
    rw [← (hkey s hsf).2,← (hkey t htf).2,he]

theorem outer_table_incidence_bound (fs : Finset (Finset Nat))
    (hbounded : ∀ s∈fs, s⊆Finset.range P.boundary.count)
    (hactual : ∀ s∈fs, ∃ g : Face P, BBB P g ∧ g.val=s.image (outerNat P)) :
    DiskCovering.N18.Lower.Classification.Census.OuterIncidenceBound P.boundary.count fs := by
  intro e he
  obtain ⟨hesub,hecard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hecard
  have ha : a<P.boundary.count := Finset.mem_range.mp (hesub (by simp))
  have hb : b<P.boundary.count := Finset.mem_range.mp (hesub (by simp))
  have hcount := outer_table_incidence P fs hbounded hactual ha hb hab
  have hsub :
      (Finset.univ.filter (fun g : Face P => BBB P g ∧
        incident P g s(outerNat P a,outerNat P b))) ⊆
      incidentFaces (incident P) s(outerNat P a,outerNat P b) := by
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2.2⟩
  by_cases he : ({a,b} : Finset Nat)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet P.boundary.count
  · rw [ite_eq_left he]
    have hboundary := (outer_pair_boundary P ha hb hab).2 he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hboundary
    have hiFace := boundaryFace_incident P i
    have hone := (incidence_one_iff_boundary P _
      ⟨boundaryFace P i,by simpa only [hi] using hiFace⟩).2 hboundary
    exact hcount.trans ((Finset.card_le_card hsub).trans_eq hone)
  · rw [ite_eq_right he]
    exact hcount.trans ((Finset.card_le_card hsub).trans (incident_card_le_two P _))

theorem outer_table_active_root_bound (fs : Finset (Finset Nat))
    (hbounded : ∀ s∈fs, s⊆Finset.range P.boundary.count)
    (hactual : ∀ s∈fs, ∃ g : Face P, BBB P g ∧ g.val=s.image (outerNat P))
    (f : BBIFace P) (C : DecoratedRootCap P f) :
    DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity fs ((C.positioned P).root P.boundary.count) ≤
      (if (C.positioned P).root P.boundary.count∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet P.boundary.count
        then 0 else 1) := by
  rw [C.root_index_pair P]
  let a := f.owner0 P
  let b := f.owner1 P
  have hab : a.val≠b.val := fun h => (f.owner_pair P).1 (Fin.ext h)
  have hc := outer_table_incidence P fs hbounded hactual a.isLt b.isLt hab
  have hpair : s(outerNat P a.val,outerNat P b.val)=f.root P := by
    simp only [outerNat_fin P,BBIFace.root,a,b]
  have hsub :
      (Finset.univ.filter (fun g : Face P => BBB P g ∧ incident P g (f.root P))) ⊆
      (incidentFaces (incident P) (f.root P)).erase f.val.val := by
    intro g hg
    obtain ⟨_,hBBB,hge⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_erase.mpr ⟨(fun h => f.not_BBB P (h ▸ hBBB)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hge⟩⟩
  rw [hpair] at hc
  have hrootmem : f.val.val∈incidentFaces (incident P) (f.root P) := by
    simp only [incidentFaces,Finset.mem_filter,Finset.mem_univ,true_and]
    exact f.root_incident P
  have herase := Finset.card_erase_of_mem hrootmem
  have hadj : (graph P).Adj (P.boundary.owner a) (P.boundary.owner b) := by
    have he := incident_edge P f.val.val _ (f.root_incident P)
    simpa only [BBIFace.root,SimpleGraph.mem_edgeSet,a,b] using he
  have hglobal := edge_incidence P hadj
  change (incidentFaces (incident P) (f.root P)).card=_ at hglobal
  have hboundary : boundaryEdge P (f.root P) ↔
      ({a.val,b.val} : Finset Nat)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet P.boundary.count := by
    simpa only [hpair] using outer_pair_boundary P a.isLt b.isLt hab
  have hle := hc.trans (Finset.card_le_card hsub)
  rw [herase,hglobal] at hle
  change DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity fs {a.val,b.val} ≤
    (if boundaryEdge P (f.root P) then 1 else 2)-1 at hle
  change DiskCovering.N18.Lower.Classification.Census.edgeMultiplicity fs {a.val,b.val} ≤
    (if ({a.val,b.val} : Finset Nat)∈DiskCovering.N18.Lower.Classification.Census.cycleEdgeSet P.boundary.count then 0 else 1)
  by_cases hb : boundaryEdge P (f.root P)
  · simp only [ite_eq_left hb] at hle
    simp only [ite_eq_left (hboundary.mp hb)]
    omega
  · simp only [ite_eq_right hb] at hle
    simp only [ite_eq_right (fun h => hb (hboundary.mpr h))]
    omega

theorem decorated_caps_active_compatible {f g : BBIFace P}
    (C : DecoratedRootCap P f) (D : DecoratedRootCap P g) :
    DiskCovering.N18.Lower.Classification.Census.ActiveCapCompatible P.boundary.count (C.positioned P) (D.positioned P) := by
  let fs := (C.positioned P).faces P.boundary.count ∪ (D.positioned P).faces P.boundary.count
  have hv : ∀ s∈fs, s⊆Finset.range P.boundary.count := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact C.faces_bounded P s hs
    · exact D.faces_bounded P s hs
  have hf : ∀ s∈fs, ∃ q : Face P, BBB P q ∧ q.val=s.image (outerNat P) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact C.faces_actual P s hs
    · exact D.faces_actual P s hs
  exact ⟨outer_table_incidence_bound P fs hv hf,
    outer_table_active_root_bound P fs hv hf f C,
    outer_table_active_root_bound P fs hv hf g D⟩

theorem RootFilling.root_BBB_exists {f : BBIFace P} (C : RootFilling P f)
    (hb : ¬boundaryEdge P (f.root P)) :
    ∃ g : Face P, BBB P g ∧ incident P g (f.root P) := by
  by_contra! hn
  have hz : rawBoundary P C.coeff (f.root P)=0 := by
    change (∑ g : Face P, if incident P g (f.root P) then C.coeff g else 0) = 0
    apply Finset.sum_eq_zero
    intro g hg
    by_cases he : incident P g (f.root P)
    · rw [ite_eq_left he]
      by_contra hc
      exact hn g (C.onlyBBB g hc) he
    · exact ite_eq_right he
  have hone := C.root_nonzero hb
  rw [hz] at hone
  norm_num at hone

theorem BBI_root_injective (L : RawInnerLabeling P) :
    Function.Injective (fun f : BBIFace P => f.root P) := by
  intro f g hroot
  by_cases hfg : f=g
  · exact hfg
  have hfg' : f.val.val≠g.val.val := fun h => hfg (Subtype.ext (Subtype.ext h))
  change f.root P = g.root P at hroot
  have hge : incident P g.val.val (f.root P) := by rw [hroot]; exact g.root_incident P
  have hp := incidentFaces_eq_pair (incident P) hfg' (f.root_incident P) hge
    (incident_card_le_two P _)
  have hnob : ¬boundaryEdge P (f.root P) := by
    intro hb
    have hc := (incidence_one_iff_boundary P _ ⟨f.val.val,f.root_incident P⟩).2 hb
    change (incidentFaces (incident P) (f.root P)).card=1 at hc
    rw [hp] at hc
    simp [hfg'] at hc
  obtain ⟨q,hBBB,hqe⟩ :=
    (actualDecoratedRootCap P L f).toRootFilling.root_BBB_exists P hnob
  have hqm : q∈incidentFaces (incident P) (f.root P) := by
    simp [incidentFaces,hqe]
  rw [hp] at hqm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hqm
  rcases hqm with h | h
  · exact False.elim (f.not_BBB P (h ▸ hBBB))
  · exact False.elim (g.not_BBB P (h ▸ hBBB))

theorem decorated_caps_separate (L : RawInnerLabeling P) {f g : BBIFace P}
    (hfg : f≠g) (C : DecoratedRootCap P f) (D : DecoratedRootCap P g) :
    DiskCovering.N18.Lower.Classification.Census.SeparateBlocks P.boundary.count (C.positioned P) (D.positioned P) := by
  rcases DiskCovering.N18.Lower.Classification.Census.active_caps_equal_or_separate (L.boundary_branches P)
      (C.positioned_mem P) (D.positioned_mem P)
      (decorated_caps_active_compatible P C D) with h | h
  · have hr : f.root P=g.root P := by
      have he := congrArg (fun p : DiskCovering.N18.Lower.Classification.Census.PositionedCap =>
        (p.root P.boundary.count).image (outerNat P)) h
      rw [C.root_literal P,D.root_literal P] at he
      exact sym2_of_pair_set (P.boundary.owner_injective.ne (f.owner_pair P).1) he
    exact False.elim (hfg (BBI_root_injective P L hr))
  · exact h

end
end DiskCovering.N18.Lower.Classification.ActualDisk
