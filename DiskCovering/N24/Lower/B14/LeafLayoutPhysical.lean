module

public import DiskCovering.N24.Lower.B14.LeafLayoutData
meta import DiskCovering.N24.Lower.B14.LeafLayoutData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLayouts
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.Footprint DiskCovering.N24.Lower.B14.PlacedStress
open scoped Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
variable (P : Placement D C) (site : Fin 24 ↪ Fin D.m) {fs : List ℕ}

private theorem original_vertices {t : ℕ} (h : HasOriginalFace D site t) :
    ∃ f : D.Face,∀ v,has t v=true → site (siteLabel v)∈f.val := by
  obtain ⟨a,b,c,f,_,_,rfl,eq⟩ := h
  refine ⟨f,?_⟩
  intro v occurs
  obtain lo|mi|hi := of_decide_eq_true occurs
  all_goals
    have xa := a.isLt
    have xb := b.isLt
    have xc := c.isLt
    unfold tripleCode at *
  · have e : siteLabel v=a := Fin.ext (by dsimp [siteLabel]; omega)
    rw [e,eq]; simp
  · have e : siteLabel v=b := Fin.ext (by dsimp [siteLabel]; omega)
    rw [e,eq]; simp
  · have e : siteLabel v=c := Fin.ext (by dsimp [siteLabel]; omega)
    rw [e,eq]; simp

private theorem actual_adjacent (whole : ∀ t∈fs,HasOriginalFace D site t) {a b : ℕ}
    (ha : a<24) (hb : b<24) (ok : adjacent fs a b=true) :
    VoronoiAdjacent D.center (site (siteLabel a)) (site (siteLabel b)) := by
  obtain ⟨ne,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,mem,H⟩ := List.any_eq_true.mp h
  obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨f,F⟩ := original_vertices site (whole t mem)
  have sep : siteLabel a≠siteLabel b := by
    intro e
    have vals := congrArg Fin.val e
    exact (of_decide_eq_true ne) (by simpa [siteLabel,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using vals)
  exact ⟨site.injective.ne sep,D.witness f,D.witness_nearest f (F _ A),D.witness_nearest f (F _ B)⟩

private theorem step_slot (s : ℕ) : finRotate 14 (ringLabel s)=ringLabel (s+1) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (s % 14 + 1) % 14 = (s+1) % 14
  exact Nat.mod_add_mod _ _ _

/-- The two endpoints are actual owner neighbors. The intermediate
responsibilities remain covered in either orientation of the owner cycle. -/
private theorem along_span (hR : R≤comparisonRadius) (v : Fin D.m) (s d : ℕ) (hd : d≤3)
    (a : VoronoiAdjacent D.center v (D.boundary.owner (P.O (ringLabel s))))
    (b : VoronoiAdjacent D.center v (D.boundary.owner (P.O (ringLabel (s+d)))))
    (k : ℕ) (hk : k≤d) :
    Covers D {P.O (ringLabel (s+k))} (D.center v) (3*comparisonRadius) := by
  cases hh : P.rev with
  | false =>
    have next (n : ℕ) : D.boundary.next (P.O (ringLabel n))=P.O (ringLabel (n+1)) := by
      simpa only [hh,Bool.false_eq_true,ite_false,step_slot] using P.owner_next (ringLabel n)
    have go (u : ℕ) : run D (P.O (ringLabel s)) u=P.O (ringLabel (s+u)) := by
      induction u with
      | zero => simp [run]
      | succ u ih =>
        change (finRotate D.B)^[u+1] _=_
        rw [Function.iterate_succ_apply']
        rw [←(DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
        change D.boundary.next (run D (P.O (ringLabel s)) u)=_
        rw [ih,next,Nat.add_assoc]
    refine of_subset D ?_ (block_cover D hR v (P.O (ringLabel s)) d hd a (by rw [go]; exact b))
    exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),go k⟩)
  | true =>
    have prev (n : ℕ) : D.boundary.next (P.O (ringLabel (n+1)))=P.O (ringLabel n) := by
      simpa only [hh,ite_true,step_slot] using P.owner_next (ringLabel n)
    have go (n u : ℕ) : run D (P.O (ringLabel (n+u))) u=P.O (ringLabel n) := by
      induction u with
      | zero => simp [run]
      | succ u ih =>
        change (finRotate D.B)^[u+1] _=_
        rw [Function.iterate_succ_apply]
        rw [←(DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),←Nat.add_assoc,prev]
        exact ih
    refine of_subset D ?_ (block_cover D hR v (P.O (ringLabel (s+d))) d hd b (by rw [go]; exact a))
    apply Finset.singleton_subset_iff.mpr
    refine Finset.mem_image.mpr ⟨d-k,Finset.mem_range.mpr (by omega),?_⟩
    have id : s+k+(d-k)=s+d := by omega
    simpa only [id] using go (s+k) (d-k)

private theorem paid (hR : R≤comparisonRadius)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (whole : ∀ t∈fs,HasOriginalFace D site t) (m : Mark) (ok : m.check fs=true) :
    Covers D {P.O (ringLabel m.owner)} (D.center (site (siteLabel m.site))) (3*comparisonRadius) := by
  obtain ⟨good,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v24,s14,short,off⟩ := of_decide_eq_true good
  have label (n : ℕ) (hn : n<14) : site (siteLabel n)=D.boundary.owner (P.O (ringLabel n)) := by
    have eq : siteLabel n=ownerId (ringLabel n) :=
      Fin.ext (by dsimp [siteLabel,ownerId,ringLabel]; omega)
    rw [eq,owners]
  by_cases own : m.site<14
  · rw [ite_eq_left own] at test
    obtain ⟨s,w⟩ := of_decide_eq_true test
    have o : m.offset=0 := by omega
    have e : ringLabel m.owner=ringLabel m.site := by simp [Mark.owner,s,o,ringLabel]
    rw [e,label _ own]; exact directly_owned D hR _
  · rw [ite_eq_right own] at test
    obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp test
    have a := actual_adjacent site whole v24 (by omega) before
    have b := actual_adjacent site whole v24 (by omega) after
    rw [label _ s14] at a
    rw [label _ (Nat.mod_lt _ (by decide))] at b
    have e (n : ℕ) : ringLabel (n%14)=ringLabel n := Fin.ext (Nat.mod_mod _ _)
    rw [e] at b
    change Covers D {P.O (ringLabel ((m.start+m.offset)%14))} _ _
    rw [e]
    exact along_span P hR _ _ _ short a b _ off

private theorem center_chunk (hR : R≤comparisonRadius)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (whole : ∀ t∈fs,HasOriginalFace D site t) {v s : ℕ} (h : (Mark.mk v s 3 0).check fs=true) :
    Covers D ((chunk s).map P.O.toEmbedding) (D.center (site (siteLabel v))) (3*comparisonRadius) := by
  intro j mem t ht
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp mem
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
  have d4 := Finset.mem_range.mp hd
  obtain ⟨domain,tag⟩ := Bool.and_eq_true_iff.mp h
  have bound := of_decide_eq_true domain
  have ok : (Mark.mk v s 3 d).check fs=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ?_,tag⟩
    dsimp at bound ⊢; omega
  have H := paid P site hR owners whole ⟨v,s,3,d⟩ ok
  have jEq : ringLabel (Mark.mk v s 3 d).owner=ringLabel (s+d) := by
    apply Fin.ext; exact Nat.mod_mod _ _
  rw [jEq] at H
  exact H _ (Finset.mem_singleton_self _) t ht

private theorem card_chunk (s : ℕ) : (chunk s).card=4 := by
  have inj : Set.InjOn (fun k=>ringLabel (s+k)) (↑(Finset.range 4)) := by
    intro i hi j hj e
    have eq := congrArg Fin.val e
    have a := Finset.mem_range.mp hi
    have b := Finset.mem_range.mp hj
    change (s+i)%14=(s+j)%14 at eq
    omega
  exact (Finset.card_image_iff.mpr inj).trans (Finset.card_range _)

private theorem eliminate_centers (hR : R≤comparisonRadius) (hb : D.B=14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (whole : ∀ t∈fs,HasOriginalFace D site t) {a i b j : ℕ}
    (first : (Mark.mk a i 3 0).check fs=true) (second : (Mark.mk b j 3 0).check fs=true)
    (separate : Disjoint (chunk i) (chunk j)) : False := by
  have F := center_chunk P site hR owners whole first
  have S := center_chunk P site hR owners whole second
  have card (s : ℕ) : ((chunk s).map P.O.toEmbedding).card=4 := by rw [Finset.card_map,card_chunk]
  apply (two_four_intersect D hR hb (card i) (card j) F S)
  apply Finset.disjoint_left.mpr
  intro k km lm
  obtain ⟨x,hx,xe⟩ := Finset.mem_map.mp km
  obtain ⟨y,hy,ye⟩ := Finset.mem_map.mp lm
  exact Finset.disjoint_left.mp separate hx ((P.O.injective (xe.trans ye.symm)).symm ▸ hy)

private theorem eliminate_face (hR : R≤comparisonRadius) (hb : D.B=14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (whole : ∀ t∈fs,HasOriginalFace D site t) {t : ℕ} (tm : t∈fs) (ms : List Mark)
    (all : ms.all (fun m=>has t m.site && m.check fs)=true) (wide : 7≤(markSet ms).card) : False := by
  obtain ⟨f,vert⟩ := original_vertices site (whole t tm)
  have on : OnFace D f ((markSet ms).map P.O.toEmbedding) := by
    intro j jm
    obtain ⟨k,km,rfl⟩ := Finset.mem_map.mp jm
    obtain ⟨m,mm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp km)
    obtain ⟨v,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all m mm)
    exact ⟨_,vert m.site v,paid P site hR owners whole m ok⟩
  have no := no_face_seven D hR hb on
  rw [Finset.card_map] at no
  omega

/-- The original labelled incidence lists and the marked compressed rows
alone discharge both physical footprint alternatives. The last exit carries
the exact realized face list and a single simultaneous ring relabeling. -/
theorem terminal_of_layout (hR : R≤comparisonRadius) (hb : D.B=14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (l : Layout) (bound : l∈routes)
    (whole : ∀ t∈core l.group++outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left,HasOriginalFace D site t) :
    ∃ (i : Fin 573) (rev : Bool) (offset shell : ℕ),offset<14 ∧ shell<8 ∧
      refFaces[i.val]?=some
        (((core l.group++outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left).map (move rev offset shell)).mergeSort (·≤·)) := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid l bound)
  cases er : l.result with
  | twoCenters a i b j =>
    rw [er] at ok
    obtain ⟨both,dis⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fa,fb⟩ := Bool.and_eq_true_iff.mp both
    exact False.elim (eliminate_centers P site hR hb owners whole fa fb (of_decide_eq_true dis))
  | face t marks =>
    rw [er] at ok
    obtain ⟨both,wide⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨m,all⟩ := Bool.and_eq_true_iff.mp both
    exact False.elim (eliminate_face P site hR hb owners whole (List.contains_iff_mem.mp m) marks all (of_decide_eq_true wide))
  | terminal i rev offset shell =>
    rw [er] at ok
    obtain ⟨ranges,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hi,ho,hs⟩ := of_decide_eq_true ranges
    exact ⟨⟨i,hi⟩,rev,offset,shell,ho,hs,beq_iff_eq.mp eq⟩

private def invSlot (rev : Bool) (o : Fin 14) (j : Fin 14) : Fin 14 :=
  ringLabel (if rev then o.val+14-j.val else j.val+14-o.val)

private def fromSlot (rev : Bool) (o : Fin 14) (j : Fin 14) : Fin 14 :=
  ringLabel (o.val+(if rev then 14-j.val else j.val))

private def inverseOwners (rev : Bool) (o : Fin 14) : Fin 14 ≃ Fin 14 where
  toFun := invSlot rev o
  invFun := fromSlot rev o
  left_inv i := by
    have io := i.isLt
    have oo := o.isLt
    apply Fin.ext
    cases rev <;> dsimp [invSlot,fromSlot,ringLabel] <;> omega
  right_inv i := by
    have io := i.isLt
    have oo := o.isLt
    apply Fin.ext
    cases rev <;> dsimp [invSlot,fromSlot,ringLabel] <;> omega

private def inverseFrame (rev : Bool) (o : Fin 14) (hb : D.B=14) : Placement D C := by
  let dir := xor rev P.rev
  let dummy : Fin C.rim.size := ⟨0,by have := C.rim.size_ge_three; omega⟩
  let Q := placement D C hb 0 dummy dir
  refine {Q with O := (inverseOwners rev o).trans P.O, owner_next := ?_}
  intro i
  let j := invSlot rev o i
  let k := invSlot rev o (finRotate 14 i)
  have a := P.owner_next j
  have b := P.owner_next k
  change if dir then D.boundary.next (P.O k)=P.O j else D.boundary.next (P.O j)=P.O k
  have bound := i.isLt
  have ob := o.isLt
  cases er : rev
  · have kEq : k=finRotate 14 j := by
      apply Fin.ext
      simp only [j,k,invSlot,er,Bool.false_eq_true,ite_false,ringLabel,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      omega
    rw [kEq]
    cases hr : P.rev <;> simpa [dir,er,hr] using a
  · have jEq : j=finRotate 14 k := by
      apply Fin.ext
      simp only [j,k,invSlot,er,ite_true,ringLabel,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      omega
    rw [jEq]
    cases hr : P.rev <;> simpa [dir,er,hr] using b

private def permuted (rev : Bool) (o : Fin 14) (s : Fin 8) : Fin 24 ≃ Fin 24 := by
  let f (i : Fin 24) := siteLabel (translate rev o.val s.val i.val)
  have inj : Function.Injective f := by
    intro i j e
    have h := congrArg Fin.val e
    have ib := i.isLt
    have jb := j.isLt
    have ob := o.isLt
    have sb := s.isLt
    change (translate rev o.val s.val i.val)%24=(translate rev o.val s.val j.val)%24 at h
    apply Fin.ext
    cases rev <;> unfold translate at h <;> split_ifs at h <;> omega
  exact Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem physical_code {a b c : Fin 24} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {f : D.Face} (F : f.val={site a,site b,site c}) :
    HasOriginalFace D site (tri a.val b.val c.val) := by
  have step {x y z : Fin 24} (xy : x<y) (yz : y<z)
      (names : {site a,site b,site c}=({site x,site y,site z} : Finset (Fin D.m)))
      (small : min a.val (min b.val c.val)=x.val) (large : max a.val (max b.val c.val)=z.val)
      (sum : a.val+b.val+c.val=x.val+y.val+z.val) :
      HasOriginalFace D site (tri a.val b.val c.val) := by
    refine ⟨x,y,z,f,xy,yz,?_,F.trans names⟩
    unfold tri tripleCode
    rw [small,large,sum]
    dsimp only
    omega
  rcases lt_or_gt_of_ne ab with hab|hab <;> rcases lt_or_gt_of_ne ac with hac|hac <;>
    rcases lt_or_gt_of_ne bc with hbc|hbc
  all_goals first
    | exact False.elim (by omega)
    | apply step hab hbc <;> first | rfl | omega
    | apply step hac hbc <;> first | omega | (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    | apply step hab hac <;> first | omega | (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    | apply step hbc hac <;> first | omega | (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    | apply step hac hab <;> first | omega | (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    | apply step hbc hab <;> first | omega | (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)

theorem coded {x y z : ℕ} (hx : x<24) (hy : y<24) (hz : z<24)
    (f : D.Face) (F : f.val={site (siteLabel x),site (siteLabel y),site (siteLabel z)}) :
    HasOriginalFace D site (tri x y z) := by
  have sizes := f.card
  rw [F] at sizes
  let a := siteLabel x
  let b := siteLabel y
  let c := siteLabel z
  have ab : a≠b := by
    intro e
    change ({site a,site b,site c} : Finset _).card=3 at sizes
    rw [e] at sizes; by_cases h : b=c <;> simp [h,site.injective.ne] at sizes
  have ac : a≠c := by
    intro e
    change ({site a,site b,site c} : Finset _).card=3 at sizes
    rw [←e] at sizes; simp [site.injective.ne ab,Ne.symm (site.injective.ne ab)] at sizes
  have bc : b≠c := by
    intro e
    change ({site a,site b,site c} : Finset _).card=3 at sizes
    rw [←e] at sizes; simp [site.injective.ne ab] at sizes
  simpa only [a,b,c,siteLabel,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz]
    using physical_code site ab ac bc F

private theorem strip_checks : routes.all (fun l=>
    (outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left).mergeSort (·≤·)==
    (strips (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left).mergeSort (·≤·))=true := by native_decide

theorem via_strips (l : Layout) (found : l∈routes) {v : ℕ}
    (m : v∈outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left) :
    ∃ j<8,v∈strip (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left j := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp strip_checks l found)
  have mem := (List.mem_mergeSort (le := fun a b : ℕ => decide (a≤b))).mpr m
  rw [eq] at mem
  obtain ⟨j,jm,ok⟩ := List.mem_flatMap.mp (List.mem_mergeSort.mp mem)
  exact ⟨j,List.mem_range.mp jm,ok⟩

private theorem carry_face {u : ℕ} (src : HasOriginalFace D site u)
    (rev : Bool) (o : Fin 14) (s : Fin 8) :
    HasOriginalFace D ((permuted rev o s).symm.toEmbedding.trans site) (move rev o.val s.val u) := by
  let σ := permuted rev o s
  let site' := σ.symm.toEmbedding.trans site
  obtain ⟨a,b,c,f,ab,bc,rfl,F⟩ := src
  have ib := a.isLt
  have jb := b.isLt
  have kb := c.isLt
  have e₁ : tripleCode a b c/576=a.val := by dsimp [tripleCode]; omega
  have e₂ : tripleCode a b c/24%24=b.val := by dsimp [tripleCode]; omega
  have e₃ : tripleCode a b c%24=c.val := by dsimp [tripleCode]; omega
  have val (i : Fin 24) : (σ i).val=translate rev o.val s.val i.val := by
    change _%24=_
    apply Nat.mod_eq_of_lt
    have is := i.isLt
    unfold translate
    split_ifs <;> omega
  rw [move,e₁,e₂,e₃,←val,←val,←val]
  apply physical_code site' (σ.injective.ne ab.ne) (σ.injective.ne (ab.trans bc).ne) (σ.injective.ne bc.ne)
  simpa only [site',Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using F

/-- A checked priced residual uses one simultaneous frame change. The original
centers, all 32 faces and every boundary responsibility stay attached to
their actual vertices under the transported embedding. -/
theorem refute_layout (hR : R≤comparisonRadius) (hb : D.B=14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (l : Layout) (bound : l∈routes)
    (whole : ∀ t∈core l.group++outer (DiskCovering.N24.Lower.B14.LeafRoutes.root l.group) l.sig l.left,HasOriginalFace D site t) :
    False := by
  obtain ⟨i,rev,o,s,ob,sb,rows⟩ := terminal_of_layout P site hR hb owners l bound whole
  let oo : Fin 14 := ⟨o,ob⟩
  let ss : Fin 8 := ⟨s,sb⟩
  let σ := permuted rev oo ss
  let site' := σ.symm.toEmbedding.trans site
  let Q := inverseFrame P rev oo hb
  have stored : 573≤DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size := by native_decide
  have ib : i.val<DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size := i.isLt.trans_le stored
  rw [refFaces_get i ib] at rows
  refine DiskCovering.N24.Lower.B14.PositiveTerminal.at_index Q site' ⟨i.val,ib⟩ ?_ ?_ (D.rho_lt.le.trans hR)
  · intro j
    have mapped : σ (ownerId (invSlot rev oo j))=ownerId j := by
      have jj := j.isLt
      change siteLabel (translate rev o s (invSlot rev oo j).val)=ownerId j
      apply Fin.ext
      cases rev <;> dsimp [invSlot,translate,ringLabel,siteLabel,ownerId,oo] <;> split_ifs <;> omega
    have id := (σ.symm_apply_eq.mpr mapped.symm)
    change site (σ.symm (ownerId j))=D.boundary.owner (P.O (invSlot rev oo j))
    rw [id]; exact owners _
  · intro p hp
    rw [Option.some.inj rows] at hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hp)
    exact carry_face site (whole t ht) rev oo ss

/-- Recover the checked decoration for the exact canonical group,
profile signature, and left root-fan count. -/
theorem find_layout {g : Fin 40} {sig left : ℕ} (missing : sig∈DiskCovering.N24.Lower.B14.LeafRoutes.missed g)
    (size : sig<16777216) (small : left<2) (split : left≤fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)) :
    ∃ l∈routes,l.group=g ∧ l.sig=sig ∧ l.left=left := by
  have k : key g sig left∈(List.finRange 40).flatMap layoutKeys := by
    refine List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨sig,missing,List.mem_map.mpr ⟨left,List.mem_range.mpr (by omega),rfl⟩⟩⟩
  have ord : key g sig left∈DiskCovering.N24.Lower.B14.LeafDomain.sorted ((List.finRange 40).flatMap layoutKeys) :=
    List.mem_mergeSort.mpr k
  rw [complete] at ord
  obtain ⟨l,mem,e⟩ := List.mem_map.mp (List.mem_mergeSort.mp ord)
  have checked := List.all_eq_true.mp valid l mem
  obtain ⟨ls,ll⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  unfold key at e
  exact ⟨l,mem,Fin.ext (by omega),by omega,by omega⟩

end
end DiskCovering.N24.Lower.B14.LeafLayouts
