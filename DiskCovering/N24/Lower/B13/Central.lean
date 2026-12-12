module

public import DiskCovering.N24.Lower.B13.OuterEdges
public import DiskCovering.N24.Lower.Minimality.OriginalCapacity
public import DiskCovering.N24.Lower.B13.MultiStar
public import DiskCovering.N24.Lower.B14.M23Ledger
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
meta import DiskCovering.N24.Lower.Minimality.TangentData
meta import DiskCovering.N24.Lower.B13.OuterEdges
meta import DiskCovering.N24.Lower.B13.MultiStar
meta import DiskCovering.N24.Lower.B14.M23Ledger

@[expose] public section

namespace DiskCovering.N24.Lower.B13.Central
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
def capacityMatches (k t : Fin 10) (i : Fin 68) : Bool :=
  let row := Minimality.TangentData.SupportPrices.capacityRow i
  decide (13 ≤ row.B ∧ row.shells = k.val ∧ row.groups = t.val)

def capacityRequired (k t : Fin 10) : Bool :=
  decide (0 < t.val ∧ t.val ≤ k.val ∧ (k.val = 7 ∨ k.val = 8 ∨ (k.val = 9 ∧ t.val ≤ 7)))

private theorem capacity_checked :
    (List.finRange 10).all (fun k => (List.finRange 10).all (fun t =>
      !capacityRequired k t || (List.finRange 68).any (capacityMatches k t))) = true := by
  native_decide

private theorem capacity_table : ∀ k : Fin 10,∀ t : Fin 10,0<t.val → t.val≤k.val →
      (k.val=7 ∨ k.val=8 ∨ (k.val=9 ∧ t.val≤7)) →
      ∃ i : Fin 68, 13≤(Minimality.TangentData.SupportPrices.capacityRow i).B ∧
        (Minimality.TangentData.SupportPrices.capacityRow i).shells=k.val ∧ (Minimality.TangentData.SupportPrices.capacityRow i).groups=t.val := by
  intro k t pos le shape
  have outer := List.all_eq_true.mp capacity_checked k (List.mem_finRange k)
  have entry := List.all_eq_true.mp outer t (List.mem_finRange t)
  have needed : capacityRequired k t = true := decide_eq_true ⟨pos, le, shape⟩
  simp only [needed, Bool.not_true, Bool.false_or] at entry
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp entry
  exact ⟨i, of_decide_eq_true hi⟩

open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

structure Patch where
  root : InteriorVertex D.center
  origin : VoronoiCell D.center root.val (0,0)
  deep : root.val∉shellSites D.center
  allDeep : deepSites D.center⊆originalBlock root
  rim : Data D.center (originalBlock root)
  seven : 7≤rim.size
  ten : rim.size≤10
  winding : (∑ i : Fin rim.size,DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (rim.vertex i))
    (D.center (rim.vertex (finRotate rim.size i)))) = 1

theorem patch (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) : Nonempty (Patch D) := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hr := D.rho_lt.trans (hu.trans_lt comparison_lt_quarter)
  obtain ⟨j,hj,cell⟩ := deep_contains_origin (L:=1/2) D.covering hr (by norm_num) (by norm_num) (by linarith)
  let root : InteriorVertex D.center := ⟨j,(Finset.mem_sdiff.mp hj).1⟩
  have nr : root.val∉shellSites D.center := (Finset.mem_sdiff.mp hj).2
  let C:=cutData root cell (deep_bypass D.normalizedCover)
  have seven := DiskCovering.N24.Lower.B14.seven_rim D.center D.covering C hr
  change 7≤(originalBlock root ∩ shellSites D.center).card at seven
  have less : (originalBlock root ∩ shellSites D.center).card < (originalBlock root).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro e
    exact nr (Finset.mem_inter.mp (show root.val∈originalBlock root∩shellSites D.center by
      rw [e]; exact origin_mem root)).2
  have size := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at size
  have imax:=Finset.card_le_card (originalBlock_subset root)
  have all := all_deep_in_originalBlock D.normalizedCover D.prepared.private_points root (by omega)
  let S := of_normalizedCover D.normalizedCover root nr all (by omega)
  have hs := S.size_eq_shell_card
  refine ⟨⟨root,cell,nr,all,S,by omega,by omega,?_⟩⟩
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one D.normalizedCover D.rho_half D.boundary
    (originalBlock_subset root) S
  intro f hf i hi
  by_cases ho : i∈unitBoundaryCells D.center
  · linarith [boundary_center_far D.covering ho]
  by_cases sh : i∈shellSites D.center
  · linarith [shell_far D.covering sh]
  have hd := all (show i∈deepSites D.center from Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,sh⟩)
  exact False.elim ((Finset.mem_filter.mp hf).2 (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover root hd sh f hi))

def fives := (interiorSites D.center).filter (fun v => (neighbors D.center v).card=5)
def sevens := (interiorSites D.center).filter (fun v => (neighbors D.center v).card=7)

theorem five_card (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) : (fives D).card≤2 :=
  DiskCovering.N24.Lower.B13.MultiStar.at_most_two D hu hb hm _ (fun _ hv => mem_interiorSites.mp (Finset.mem_filter.mp hv).1)
    (fun _ hv => (Finset.mem_filter.mp hv).2)

theorem degree_sum (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    (∑ i∈interiorSites D.center,(neighbors D.center i).card)+(fives D).card=66+(sevens D).card := by
  let I := interiorSites D.center
  have size := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+I.card=D.m at size
  have ic : I.card=11 := by omega
  have eqn (i) (hi : i∈I) : (neighbors D.center i).card + (if (neighbors D.center i).card=5 then 1 else 0) =
      6 + (if (neighbors D.center i).card=7 then 1 else 0) := by
    have H := DiskCovering.N24.Lower.B13.Degree.range D hu hb hm i (mem_interiorSites.mp hi)
    split_ifs <;> omega
  have H := Finset.sum_congr (s₁:=I) rfl eqn
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,ic] at H
  exact H

theorem outer_injective (hu : R≤comparisonRadius) (hb : D.B=13) :
    Function.Injective (B14.M23Ledger.outer D) := by
  intro i j he
  by_contra ij
  obtain ⟨t,a,b,c⟩ := B14.M23Ear.collision D (B14.M23Ledger.ends D) ij he
  let F := B14.M23Ledger.outer D t
  obtain ⟨v,hv,hn⟩ := DiskCovering.N24.Lower.B13.OuterEdges.face_has_nonowner D hu hb F
  have xy := (B14.M23Ledger.distinct D t).1
  have yz := (B14.M23Ledger.distinct D (D.boundary.next t)).1
  have xz := (D.owner_injective.ne (D.boundary.next_next_ne_self (by omega : 3≤D.B) t)).symm
  have sub : ({D.boundary.owner t,D.boundary.owner (D.boundary.next t),
      D.boundary.owner (D.boundary.next (D.boundary.next t))} : Finset (Fin D.m))⊆F.val :=
    Finset.insert_subset a (Finset.insert_subset b (Finset.singleton_subset_iff.mpr c))
  have shape := (Finset.eq_of_subset_of_card_le sub (by rw [F.card]; simp [xy,yz,xz])).symm
  rw [shape] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> exact hn (D.boundary.owner_boundary _)

private def insideCount (f : VoronoiFace D.center) := (f.val∩interiorSites D.center).card

private theorem all_incidents : (∑ f : VoronoiFace D.center,insideCount D f)=
    ∑ i∈interiorSites D.center,(neighbors D.center i).card := by
  have e (f : VoronoiFace D.center) : insideCount D f=∑ i∈interiorSites D.center,if i∈f.val then 1 else 0 := by
    rw [←Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp [insideCount, Finset.inter_comm f.val]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have H := incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp hi)
  change Fintype.card {f : VoronoiFace D.center // i∈f.val} = _ at H
  rw [Fintype.card_subtype] at H
  simpa only [←Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using H

private theorem outer_one (i : Fin D.B) : insideCount D (B14.M23Ledger.outer D i)≤1 := by
  let F:=B14.M23Ledger.outer D i
  let o:=D.boundary.owner i
  let p:=D.boundary.owner (D.boundary.next i)
  let t:=B14.M23Ledger.third D i
  obtain ⟨op,pt,ot⟩ := B14.M23Ledger.distinct D i
  have sub : ({o,p,t} : Finset (Fin D.m))⊆F.val := Finset.insert_subset (B14.M23Ledger.ends D i).1
    (Finset.insert_subset (B14.M23Ledger.ends D i).2 (Finset.singleton_subset_iff.mpr (B14.M23Ledger.third_mem D i)))
  have shape : F.val={o,p,t} := (Finset.eq_of_subset_of_card_le sub (by rw [F.card]; simp [o,p,t,op,pt,ot])).symm
  have inc : F.val∩interiorSites D.center⊆{t} := by
    intro j hj
    obtain ⟨h₁,h₂⟩:=Finset.mem_inter.mp hj
    rw [shape] at h₁
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁
    rcases h₁ with rfl|rfl|rfl
    · exact False.elim (mem_interiorSites.mp h₂ (D.boundary.owner_boundary _))
    · exact False.elim (mem_interiorSites.mp h₂ (D.boundary.owner_boundary _))
    · exact Finset.mem_singleton_self _
  simpa only [insideCount,Finset.card_singleton] using Finset.card_le_card inc

private theorem rim_two (C : Patch D) (i : Fin C.rim.size) : insideCount D (C.rim.outsideFace i)≤2 := by
  let S:=C.rim
  have inc : (S.outsideFace i).val∩interiorSites D.center⊆{S.vertex i,S.vertex (finRotate S.size i)} := by
    intro j hj
    obtain ⟨h₁,h₂⟩:=Finset.mem_inter.mp hj
    rw [S.outside_vertices] at h₁
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ ⊢
    rcases h₁ with a|b|rfl
    · exact Or.inl a
    · exact Or.inr b
    · exact False.elim (mem_interiorSites.mp h₂ (S.support_outer _))
  simpa only [insideCount,Finset.card_pair (S.consecutive_ne D.normalizedCover i)] using Finset.card_le_card inc

/-- Count original vertex-face incidences. The 13 exterior faces contribute
at most 13 nonowner corners, and each distinct rim exterior face contributes
at most two. All remaining faces contribute at most three. -/
theorem incidence (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (C : Patch D) :
    (∑ i∈interiorSites D.center,(neighbors D.center i).card)+C.rim.size≤73 := by
  let E:=Finset.univ.image (B14.M23Ledger.outer D)
  let I:=Finset.univ.image C.rim.outsideFace
  let J:=Finset.univ\(E∪I)
  have nei : Disjoint E I := B14.M23Ledger.disjoint_images D C.rim (originalBlock_subset _)
  have nij : Disjoint (E∪I) J := Finset.disjoint_left.mpr (fun _ h hj => (Finset.mem_sdiff.mp hj).2 h)
  have all : (E∪I)∪J=Finset.univ := by
    ext f; simp only [J,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]; tauto
  have ce : E.card=13 := by simp [E,Finset.card_image_of_injective _ (outer_injective D hu hb),hb]
  have ci : I.card=C.rim.size := by simp [I,Finset.card_image_of_injective _ (B14.M23Ledger.rim_inj D C.rim (originalBlock_subset _))]
  have euler := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card + D.B + 2=2*D.m at euler
  have tot : Fintype.card (VoronoiFace D.center)=33 := by rw [Fintype.card_coe]; omega
  have size := congrArg Finset.card all
  rw [Finset.card_union_of_disjoint nij,Finset.card_union_of_disjoint nei,ce,ci,Finset.card_univ,tot] at size
  have edge := Finset.sum_le_sum (s:=E) (fun f hf => show insideCount D f≤1 from by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf; exact outer_one D i)
  have rim := Finset.sum_le_sum (s:=I) (fun f hf => show insideCount D f≤2 from by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf; exact rim_two D C i)
  have rest := Finset.sum_le_sum (s:=J) (fun f _ => show insideCount D f≤3 from
    (Finset.card_le_card Finset.inter_subset_left).trans_eq f.card)
  simp only [Finset.sum_const,smul_eq_mul,ce,ci,mul_one] at edge rim rest
  have g : (∑ f∈E,insideCount D f)+(∑ f∈I,insideCount D f)+(∑ f∈J,insideCount D f)=
      ∑ i∈interiorSites D.center,(neighbors D.center i).card := by
    rw [←Finset.sum_union nei,←Finset.sum_union nij,all,all_incidents D]
  omega

theorem degree_pattern (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (C : Patch D) :
    C.rim.size≤9 ∧ (9≤C.rim.size → C.rim.size=9 ∧ (fives D).card=2 ∧ (sevens D).card=0) := by
  have H := incidence D hu hb hm C
  have E := degree_sum D hu hb hm
  have F := five_card D hu hb hm
  omega

/-- For seven shells a B14 row applies because thirteen original owners
leave fewer omitted arcs. The eight-shell rows and the low-support
nine-shell rows belong to the original B13 table. -/
theorem nine_shells (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (C : Patch D) :
    C.rim.size=9 ∧ 8≤(B14.SupportCircle.used D C.rim).card ∧
      (fives D).card=2 ∧ (sevens D).card=0 := by
  have h7 := C.seven
  have hp := degree_pattern D hu hb hm C
  let g := (B14.SupportCircle.used D C.rim).card
  have hgc : 0<g := by
    let i : Fin C.rim.size:=⟨0,by omega⟩
    exact Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hg : g≤C.rim.size := Minimality.OriginalCapacity.groups_le_shells D C.rim

  have clear : ¬(C.rim.size=7 ∨ C.rim.size=8 ∨ (C.rim.size=9 ∧ g≤7)) := by
    intro bad
    let k : Fin 10:=⟨C.rim.size,by omega⟩
    let t : Fin 10:=⟨g,by omega⟩
    obtain ⟨i,hi,hk,ht⟩:=capacity_table k t hgc hg bad
    exact Minimality.OriginalCapacity.excludes_le D C.rim (D.rho_lt.le.trans hu) C.winding i
      (by rw [hb]; exact hi) hk ht
  obtain ⟨nine,five,sevens⟩ := hp.2 (by omega)
  exact ⟨nine,by omega,five,sevens⟩

/-- The two-edge outer span ensures at least two genuine interior neighbors
of every nonowner. Since the nine rim labels and the central root are in
the block, the remaining complement has size at most one. Its hypothetical
vertex therefore contradicts deletion-defined root-block closure. -/
theorem all_interior (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (C : Patch D) :
    originalBlock C.root=interiorSites D.center := by
  classical
  apply Finset.Subset.antisymm (originalBlock_subset _)
  intro j hj
  let v : InteriorVertex D.center:=⟨j,hj⟩
  let I := interiorSites D.center
  let N := neighbors D.center j
  let A : Finset (InteriorVertex D.center) := Finset.univ.filter (adj D.center v)
  have himage : A.image Subtype.val = N ∩ I := by
    ext i
    constructor
    · intro hi
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
      exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (Finset.mem_filter.mp hw).2,w.property⟩
    · intro hi
      obtain ⟨hn,hI⟩:=Finset.mem_inter.mp hi
      let w : InteriorVertex D.center:=⟨i,hI⟩
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_neighbors.mp hn⟩,rfl⟩
  have hca : (N∩I).card=A.card := by rw [←himage,Finset.card_image_of_injective _ Subtype.val_injective]
  have comp : N\I=N∩unitBoundaryCells D.center := by
    ext i
    simp only [I,Finset.mem_sdiff,Finset.mem_inter,mem_interiorSites,not_not]
  have howner:=DiskCovering.N24.Lower.B13.OuterEdges.owner_neighbors D hu hb j
  have hdeg := (DiskCovering.N24.Lower.B13.Degree.range D hu hb hm j (mem_interiorSites.mp hj)).1
  have parts := Finset.card_sdiff_add_card_inter N I
  rw [comp,hca] at parts
  have atLeast : 2≤A.card := by
    change (N∩unitBoundaryCells D.center).card≤3 at howner
    change 5≤N.card at hdeg
    omega
  have size := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at size
  have nine:=(nine_shells D hu hb hm C).1
  have shell:=C.rim.size_eq_shell_card
  have small : (originalBlock C.root ∩ shellSites D.center).card < (originalBlock C.root).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro e
    apply C.deep
    exact (Finset.mem_inter.mp (show C.root.val∈originalBlock C.root∩shellSites D.center by
      rw [e]; exact origin_mem _)).2
  apply (mem_originalBlock C.root v).mpr
  apply Combinatorics.RootBlock.mem_of_card_add_degree (adj D.center) (fun w hw=>hw.1 rfl) (adj_symm D.center)
  rw [interior_vertex_card,←originalBlock_card]
  change (interiorSites D.center).card < (originalBlock C.root).card + A.card
  omega

/-- The physical central patch on the actual eleven nonowners has exactly
nine shell labels, two deep labels and eleven original triangles. -/
theorem dimensions (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (C : Patch D) :
    (shellSites D.center).card=9 ∧ (deepSites D.center).card=2 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock C.root)).card=11 := by
  have eq:=all_interior D hu hb hm C
  have nine:=(nine_shells D hu hb hm C).1
  have hI:=(Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at hI
  have card : (originalBlock C.root).card=11 := by rw [eq]; omega
  have hS:=C.rim.size_eq_shell_card
  have shellSubset : shellSites D.center ⊆ interiorSites D.center := Finset.filter_subset _ _
  have inter : originalBlock C.root ∩ shellSites D.center = shellSites D.center := by
    rw [eq, Finset.inter_eq_right.mpr shellSubset]
  rw [inter] at hS
  have hD:=shell_card_add_deep_card D.center
  have hF:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover C.root C.deep C.allDeep (by omega) C.rim
  exact ⟨by omega,by omega,by omega⟩

end
end DiskCovering.N24.Lower.B13.Central
