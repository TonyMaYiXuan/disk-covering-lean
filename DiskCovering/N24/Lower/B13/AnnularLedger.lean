module

public import DiskCovering.N24.Lower.B13.CoreCatalogue
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete

@[expose] public section

namespace DiskCovering.N24.Lower.B13.AnnularLedger
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N24.Lower.B13.CoreLabels DiskCovering.N24.Lower.B13.CoreBounds DiskCovering.N24.Lower.B13.CoreExtension DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget B14.M23Ledger
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D) (L : Labels D C)

def exterior := Finset.univ.image (outer D)
def insideRim := Finset.univ.image C.rim.outsideFace
def fans (i : Fin 9) := Finset.univ.filter (fun j : Fin D.B=>third D j = L.site (Fin.castAdd 2 i))

private theorem notCentral {f : VoronoiFace D.center} {j : Fin D.m} (hj : j∈f.val)
    (ho : j∈unitBoundaryCells D.center) : f∉original D C := by
  intro h
  exact mem_interiorSites.mp (originalBlock_subset C.root ((Finset.mem_filter.mp h).2 hj)) ho

theorem separate : Disjoint (exterior D∪insideRim D C) (original D C) := by
  apply Finset.disjoint_left.mpr
  intro f hf
  rcases Finset.mem_union.mp hf with he|he
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    exact notCentral D C (ends D i).1 (D.boundary.owner_boundary _)
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    exact notCentral D C (show C.rim.support i∈(C.rim.outsideFace i).val by rw [C.rim.outside_vertices]; simp)
      (C.rim.support_outer _)

include L in
theorem partition (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    (exterior D∪insideRim D C)∪original D C=Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have n:=family_card D C L hu hb hm
  rw [family,Finset.card_image_of_injOn (DiskCovering.N24.Lower.B13.CoreLabels.injOn D C L)] at n
  have eu:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at eu
  have all : Fintype.card (VoronoiFace D.center)=33 := by rw [Fintype.card_coe]; omega
  have nine:=(DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C).1
  rw [Finset.card_union_of_disjoint (separate D C),exterior,insideRim,Finset.card_union_of_disjoint
    (disjoint_images D C.rim (originalBlock_subset _)),Finset.card_univ,all,n]
  simp only [Finset.card_image_of_injective _ (DiskCovering.N24.Lower.B13.Central.outer_injective D hu hb),
    Finset.card_image_of_injective _ (rim_inj D C.rim (originalBlock_subset _)),
    Finset.card_univ,Fintype.card_fin,hb,nine]
  decide

theorem outer_shape (j : Fin D.B) : (outer D j).val =
    {D.boundary.owner j,D.boundary.owner (D.boundary.next j),third D j} := by
  obtain ⟨a,b,c⟩:=distinct D j
  exact shape D (ends D j).1 (ends D j).2 (third_mem D j) a c b

theorem third_shell (hu : R≤comparisonRadius) (hb : D.B=13) (j : Fin D.B) : third D j∈shellSites D.center := by
  obtain ⟨v,hv,hn⟩:=DiskCovering.N24.Lower.B13.OuterEdges.face_has_nonowner D hu hb (outer D j)
  rw [outer_shape D j] at hv
  have eq : v=third D j := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    exact (hv.resolve_left (fun e=>hn (e.symm ▸ D.boundary.owner_boundary _))).resolve_left
      (fun e=>hn (e.symm ▸ D.boundary.owner_boundary _))
  subst v
  refine Finset.mem_filter.mpr ⟨mem_interiorSites.mpr hn,D.boundary.owner j,D.boundary.owner_boundary j,?_⟩
  exact ⟨(distinct D j).2.2.symm,D.witness (outer D j),D.witness_nearest _ (third_mem D j),D.witness_nearest _ (ends D j).1⟩

theorem has_index (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (j : Fin D.B) :
    ∃ i : Fin 9,third D j=L.site (Fin.castAdd 2 i) := by
  have nine:=(DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C).1
  have hs:=third_shell D hu hb j
  have hi : third D j∈originalBlock C.root := by rw [DiskCovering.N24.Lower.B13.Central.all_interior D hu hb hm C]; exact (Finset.mem_filter.mp hs).1
  have h := Finset.mem_inter.mpr ⟨hi,hs⟩
  rw [←C.rim.vertex_image] at h
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp h
  let i:=Fin.cast nine k
  exact ⟨i,hk.symm.trans (by simpa [i] using (shell_cast D C L nine i).symm)⟩

theorem fan_sum (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    ∑ i : Fin 9,(fans D C L i).card=13 := by
  let idx (j : Fin D.B) := Classical.choose (has_index D C L hu hb hm j)
  have hit j : third D j=L.site (Fin.castAdd 2 (idx j)) := Classical.choose_spec (has_index D C L hu hb hm j)
  have each i : fans D C L i=Finset.univ.filter (fun j=>idx j=i) := by
    ext j
    simp only [fans,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hit]
    constructor
    · intro eq
      have values := congrArg (fun x : Fin 11 => x.val) (L.site.injective eq)
      exact Fin.ext values
    · intro eq; rw [eq]
  simp_rw [each]
  have h:=Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=idx)
    (fun _ _=>Finset.mem_univ _)
  simpa [hb] using h.symm

/-- Three distinct exterior edges of the original thirteen-cycle require
at least four distinct incident owner labels. -/
private theorem three_edges : ∀ a b c : Fin 13,a≠b→a≠c→b≠c→
    4≤({a,finRotate 13 a,b,finRotate 13 b,c,finRotate 13 c} : Finset (Fin 13)).card := by decide +kernel

theorem fan_le_two (hu : R≤comparisonRadius) (hb : D.B=13) (i : Fin 9) :
    (fans D C L i).card≤2 := by
  let v:=L.site (Fin.castAdd 2 i)
  let X:=neighbors D.center v∩unitBoundaryCells D.center
  have bound:=(DiskCovering.N24.Lower.B13.OuterEdges.owner_neighbors D hu hb v)
  let embed : Fin 13 → Fin D.m:=fun a=>D.boundary.owner (Fin.cast hb.symm a)
  have inj : Function.Injective embed := fun a b eq=>Fin.ext (congrArg (fun x : Fin D.B => x.val) (D.owner_injective eq))
  have hit {j : Fin D.B} (hj : j∈fans D C L i) :
      embed (Fin.cast hb j)∈X ∧ embed (finRotate 13 (Fin.cast hb j))∈X := by
    have ft : third D j=v := (Finset.mem_filter.mp hj).2
    have ve : v∈(outer D j).val := ft ▸ third_mem D j
    have incl {o} (ho : o∈(outer D j).val) (outer_o : o∈unitBoundaryCells D.center) (ne : v≠o) : o∈X :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr ⟨ne,D.witness (outer D j),D.witness_nearest _ ve,D.witness_nearest _ ho⟩,outer_o⟩
    have a:=incl (ends D j).1 (D.boundary.owner_boundary _) (ft ▸ (distinct D j).2.2.symm)
    have b:=incl (ends D j).2 (D.boundary.owner_boundary _) (ft ▸ (distinct D j).2.1.symm)
    have e : Fin.cast hb.symm (finRotate 13 (Fin.cast hb j))=D.boundary.next j := by
      apply Fin.ext
      change (finRotate 13 (Fin.cast hb j)).val = (j.val+1)%D.B
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact (congrArg (fun n => (j.val+1)%n) hb).symm
    change D.boundary.owner (Fin.cast hb.symm (Fin.cast hb j)) ∈ X ∧
      D.boundary.owner (Fin.cast hb.symm (finRotate 13 (Fin.cast hb j))) ∈ X
    rw [e, show Fin.cast hb.symm (Fin.cast hb j) = j from Fin.ext rfl]
    exact ⟨a, b⟩
  by_contra! big
  obtain ⟨a,b,c,ia,ib,ic,ab,ac,bc⟩:=Finset.two_lt_card_iff.mp big
  let A:=Fin.cast hb a
  let B:=Fin.cast hb b
  let G:=Fin.cast hb c
  let T : Finset (Fin 13):={A,finRotate 13 A,B,finRotate 13 B,G,finRotate 13 G}
  have tab:=three_edges A B G (fun z=>ab (Fin.ext (congrArg (fun i : Fin 13 => i.val) z)))
    (fun z=>ac (Fin.ext (congrArg (fun i : Fin 13 => i.val) z)))
    (fun z=>bc (Fin.ext (congrArg (fun i : Fin 13 => i.val) z)))
  have sub:T.image embed⊆X := by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hit ia).1
    · exact (hit ia).2
    · exact (hit ib).1
    · exact (hit ib).2
    · exact (hit ic).1
    · exact (hit ic).2
  have bnd:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at bnd
  change X.card≤3 at bound
  change 4≤T.card at tab
  omega

theorem nonowner_at_outer {v : Fin D.m} (hi : v∈interiorSites D.center) (j : Fin D.B) :
    v∈(outer D j).val ↔ third D j=v := by
  rw [outer_shape]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have a : v≠D.boundary.owner j := fun e=>mem_interiorSites.mp hi (e.symm ▸ D.boundary.owner_boundary _)
  have b : v≠D.boundary.owner (D.boundary.next j) := fun e=>mem_interiorSites.mp hi (e.symm ▸ D.boundary.owner_boundary _)
  simp only [a,b,false_or]
  exact eq_comm

theorem nonowner_at_rim {v : Fin D.m} (hi : v∈interiorSites D.center) (j : Fin C.rim.size) :
    v∈(C.rim.outsideFace j).val ↔ v=C.rim.vertex j ∨ v=C.rim.vertex (finRotate _ j) := by
  rw [C.rim.outside_vertices]
  have h : v≠C.rim.support j := fun z=>mem_interiorSites.mp hi (z.symm ▸ C.rim.support_outer j)
  simp [h]

include L in
theorem partition_sum {M : Type*} [AddCommMonoid M] (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24)
    (cost : VoronoiFace D.center→M) : (∑ f,cost f)=
      (∑ j : Fin D.B,cost (outer D j))+(∑ j : Fin C.rim.size,cost (C.rim.outsideFace j))+
        ∑ f∈original D C,cost f := by
  rw [←partition D C L hu hb hm,Finset.sum_union (separate D C),exterior,insideRim,
    Finset.sum_union (disjoint_images D C.rim (originalBlock_subset _))]
  rw [Finset.sum_image (DiskCovering.N24.Lower.B13.Central.outer_injective D hu hb).injOn,
    Finset.sum_image (rim_inj D C.rim (originalBlock_subset _)).injOn]

theorem full_degree (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (i : Fin 9) :
    (neighbors D.center (L.site (Fin.castAdd 2 i))).card=
      (incident (family D C L) (Fin.castAdd 2 i)).card+(fans D C L i).card+2 := by
  let v:=Fin.castAdd 2 i
  have hi : L.site v ∈ interiorSites D.center := originalBlock_subset C.root (site_mem D C L v)
  have nine:=(DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C).1
  let k:=Fin.cast nine.symm i
  let prev:=(finRotate C.rim.size).symm k
  have site : L.site v=C.rim.vertex k := shell_cast D C L nine i
  have prev_ne : prev≠k := by
    intro h
    have e : finRotate C.rim.size k=k := by
      calc
        _=finRotate C.rim.size prev := congrArg _ h.symm
        _=k := Equiv.apply_symm_apply _ _
    exact (C.rim.consecutive_ne D.normalizedCover k) (congrArg C.rim.vertex e.symm)
  have rimSet : Finset.univ.filter (fun j=>L.site v∈(C.rim.outsideFace j).val)={prev,k} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rw [nonowner_at_rim D C hi j, site]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (a|a)
      · exact Or.inr a.symm
      · exact Or.inl ((Equiv.eq_symm_apply _).mpr a.symm)
    · rintro (rfl|rfl)
      · exact Or.inr (Equiv.apply_symm_apply _ _).symm
      · exact Or.inl rfl
  have outerSet : Finset.univ.filter (fun j=>L.site v∈(outer D j).val)=fans D C L i := by
    ext j; simp only [v,fans,Finset.mem_filter,Finset.mem_univ,true_and,nonowner_at_outer D hi]
  have H:=partition_sum D C L hu hb hm (fun f=>if L.site v∈f.val then (1:ℕ) else 0)
  simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,outerSet,rimSet,Finset.card_pair prev_ne] at H
  have wc:=whole_card D C L v
  have phy:=incidence_card D C L v
  change (whole D C L v).card=(fans D C L i).card+2+(physical D C L v).card at H
  change (neighbors D.center (L.site v)).card =
    (incident (family D C L) v).card + (fans D C L i).card + 2
  rw [←wc,phy,H]
  omega

theorem deep_degree (_hu : R≤comparisonRadius) (_hb : D.B=13) (_hm : D.m=24) (i : Fin 2) :
    (neighbors D.center (L.site (Fin.natAdd 9 i))).card=
      (incident (family D C L) (Fin.natAdd 9 i)).card := by
  let v:=Fin.natAdd 9 i
  have dep:=Finset.mem_sdiff.mp (L.deep i)
  have all : whole D C L v=physical D C L v := by
    ext f
    simp only [whole,physical,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      have w:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (site_mem D C L v) dep.2 f h
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩,h⟩
    · exact And.right
  rw [←whole_card D C L,incidence_card,all]

private theorem zero_guard (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24)
    (j : Fin C.rim.size) (nine : C.rim.size=9)
    (zero : (fans D C L (Fin.cast nine j)).card=0) :
    C.rim.support j=C.rim.support ((finRotate C.rim.size).symm j) := by
  let f:=C.rim.outsideFace j
  let v:=C.rim.vertex j
  let o:=C.rim.support j
  have actual : L.site (Fin.castAdd 2 (Fin.cast nine j))=v := by simpa [v] using shell_cast D C L nine (Fin.cast nine j)
  have inside : v ∈ interiorSites D.center := originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem j)).1
  have owner:=C.rim.support_outer j
  have ne : v≠o := fun e=>mem_interiorSites.mp inside (e.symm ▸ owner)
  have vf : v∈f.val := by change C.rim.vertex j∈(C.rim.outsideFace j).val; rw [C.rim.outside_vertices]; simp
  have of' : o∈f.val := by change C.rim.support j∈(C.rim.outsideFace j).val; rw [C.rim.outside_vertices]; simp
  obtain ⟨g,diff,vg,og⟩:=interior_edge_second_face D.normalizedCover (mem_interiorSites.mp inside) f vf of' ne
  have part : g∈(exterior D∪insideRim D C)∪original D C := by rw [partition D C L hu hb hm]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp part with e|q
  · rcases Finset.mem_union.mp e with e|e
    · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp e
      have inc:=(nonowner_at_outer D inside k).mp vg
      have F : k∈fans D C L (Fin.cast nine j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc.trans actual.symm⟩
      exact False.elim ((Finset.card_pos.mpr ⟨k,F⟩ : 0<(fans D C L (Fin.cast nine j)).card).ne' zero)
    · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp e
      obtain vv|vv:=(nonowner_at_rim D C inside k).mp vg
      · exact False.elim (diff (congrArg C.rim.outsideFace (C.rim.vertex.injective vv).symm))
      · have eq : j=finRotate C.rim.size k:=C.rim.vertex.injective vv
        have supp:=one_outer D C.rim (originalBlock_subset _) k og owner
        change o = C.rim.support ((finRotate C.rim.size).symm j)
        rw [eq,Equiv.symm_apply_apply]
        exact supp
  · exact False.elim (notCentral D C og owner q)

theorem positive_fans (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    8≤(Finset.univ.filter (fun i : Fin 9=>0<(fans D C L i).card)).card := by
  let S:=C.rim
  have data:=DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C
  let nine:=data.1
  let owner:=B14.SupportCircle.owner D S
  let K:=Finset.univ.filter (fun j : Fin S.size=>0<(fans D C L (Fin.cast nine j)).card)
  have mapEq : K.image owner=B14.SupportCircle.used D S := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _))
    intro a ha
    obtain ⟨first,_,hit⟩:=Finset.mem_image.mp ha
    by_contra no
    have every (j : Fin S.size) (h : owner j=a) : owner ((finRotate S.size).symm j)=a := by
      have notpos : ¬ 0<(fans D C L (Fin.cast nine j)).card := fun pos=>
        no (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,h⟩)
      have eq:=zero_guard D C L hu hb hm j nine (by omega)
      have same : owner j=owner ((finRotate S.size).symm j) := by
        dsimp only [owner,B14.SupportCircle.owner]
        exact congrArg (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) (Subtype.ext eq)
      exact same.symm.trans h
    have constant : ∀ j,owner j=a := by
      by_contra! other
      obtain ⟨j,hj⟩:=other
      have all := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotate_predicate_complete (fun k=>owner k≠a)
        (fun k hk step=>hk (by simpa only [Equiv.symm_apply_apply] using every (finRotate S.size k) step)) j hj
      exact all first hit
    have le : (B14.SupportCircle.used D S).card≤1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
      exact (constant i).trans (constant j).symm)
    have lo : 8 ≤ (B14.SupportCircle.used D S).card := data.2.1
    omega
  have eq : K.image (Fin.cast nine)=Finset.univ.filter (fun i : Fin 9=>0<(fans D C L i).card) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro h
      exact Finset.mem_image.mpr ⟨Fin.cast nine.symm i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp h).2⟩,by simp⟩
  have castInj : Function.Injective (Fin.cast nine) := fun i j h =>
    Fin.ext (congrArg (fun k : Fin 9 => k.val) h)
  rw [←eq,Finset.card_image_of_injective _ castInj]
  have bound := Finset.card_image_le (s:=K) (f:=owner)
  rw [mapEq] at bound
  exact data.2.1.trans bound

end
end DiskCovering.N24.Lower.B13.AnnularLedger
