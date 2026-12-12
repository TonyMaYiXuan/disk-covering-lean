module

public import DiskCovering.N24.Lower.B14.LeafArc
public import DiskCovering.N24.Lower.B14.LeafBillSum
public import DiskCovering.N24.Lower.B14.LeafBoundary
public import DiskCovering.N24.Lower.B14.FanEars
public import DiskCovering.N24.Lower.B14.LeafStrip
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafGeometry
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

/-- A complete positive star cannot consist exclusively of owners in
the four-site cyclic window. Its rightmost neighbor would have a still
larger forward lift at the next original face. -/
theorem interior_neighbor (hR : R≤comparisonRadius) (hb : D.B=14) (v : Fin D.m)
    (hi : v∈interiorSites D.center) :
    ∃ w,w∈interiorSites D.center ∧ VoronoiAdjacent D.center v w := by
  have h0 := mem_interiorSites.mp hi
  by_contra! no
  have own (x : Neighbor D.center v) : x.val∈unitBoundaryCells D.center := by
    by_contra outside
    exact no x.val (mem_interiorSites.mpr outside) x.property
  let index (x : Neighbor D.center v) := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨x.val,own x⟩
  have eq (x : Neighbor D.center v) : D.boundary.owner (index x)=x.val := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb v
  have bound (x : Neighbor D.center v) : forward b (index x)≤3 := win _ (by rw [eq]; exact x.property)
  obtain ⟨n,mem⟩ := neighbors_nonempty D.prepared.private_points v h0
  let : Nonempty (Neighbor D.center v) := ⟨⟨n,mem_neighbors.mp mem⟩⟩
  obtain ⟨a,_,max⟩ := Finset.exists_max_image (Finset.univ : Finset (Neighbor D.center v))
    (fun x=>forward b (index x)) Finset.univ_nonempty
  let st := step D.normalizedCover h0 a
  have arrow : (D.boundary.owner (index a),D.boundary.owner (index st.next))∈directedEdges (positiveTriangle st.face.val) := by
    rw [eq,eq,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges]; simp [st]
  have inc := directed_step D hR hb v h0 st.face.val st.face.property arrow
  have lt := (lift_next D hb (bound a) (bound st.next) (inc.imp id And.left)).1
  exact (not_lt_of_ge (max st.next (Finset.mem_univ _))) lt

private theorem two_bypass {V : Type*} [Fintype V] [DecidableEq V] (E : V→V→Prop)
    (root x y z : V) (xz : E x z) (yz : E y z) (ne : x≠y)
    (hx : x∈Combinatorics.RootBlock.block E root) (hy : y∈Combinatorics.RootBlock.block E root) : z∈Combinatorics.RootBlock.block E root := by
  obtain ⟨rx,ax⟩ := (Combinatorics.RootBlock.mem_block E).mp hx
  obtain ⟨_,ay⟩ := (Combinatorics.RootBlock.mem_block E).mp hy
  apply (Combinatorics.RootBlock.mem_block E).mpr
  refine ⟨rx.tail xz,?_⟩
  intro s sr sz
  by_cases sx : s=x
  · exact Combinatorics.RootBlock.Avoid.tail E (ay s sr (by rwa [sx])) sz.symm yz
  · exact Combinatorics.RootBlock.Avoid.tail E (ax s sr sx) sz.symm xz

/-- The exceptional original site attaches by exactly one original
interior edge. Its endpoint belongs to the genuine shell, since a deep
block vertex has all of its neighbors inside the central block. -/
theorem unique_attachment (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (one : (outerNonowners C).card=1) :
    ∃ a : Fin D.m,outerNonowners C={a} ∧ ∃ s : Fin C.rim.size,
      VoronoiAdjacent D.center a (C.rim.vertex s) ∧
      ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=C.rim.vertex s := by
  obtain ⟨a,Q⟩ := Finset.card_eq_one.mp one
  have mem : a∈outerNonowners C := by rw [Q]; simp
  obtain ⟨ai,ao⟩ := Finset.mem_sdiff.mp mem
  have inQ (w : Fin D.m) (hi : w∈interiorSites D.center) (ad : VoronoiAdjacent D.center a w) :
      w∈originalBlock C.root := by
    by_contra wo
    have outside : w∈outerNonowners C := Finset.mem_sdiff.mpr ⟨hi,wo⟩
    have e : w=a := by simpa [Q] using outside
    exact ad.1 e.symm
  obtain ⟨x,xi,ax⟩ := interior_neighbor D hR hb a ai
  have bit := inQ x xi ax
  have shell : x∈shellSites D.center := by
    by_contra non
    exact ao (block_deep_neighbors C.root (deep_bypass D.normalizedCover) bit non
      ((siteGraph D.center).adj_symm ax))
  have img : x∈Finset.univ.image C.rim.vertex := by rw [C.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨bit,shell⟩
  obtain ⟨s,_,sx⟩ := Finset.mem_image.mp img
  refine ⟨a,Q,s,sx.symm ▸ ax,?_⟩
  intro w wi aw
  rw [sx]
  by_contra neq
  let u : InteriorVertex D.center := ⟨w,wi⟩
  let v : InteriorVertex D.center := ⟨x,xi⟩
  let z : InteriorVertex D.center := ⟨a,ai⟩
  apply ao ((mem_originalBlock C.root z).mpr ?_)
  apply two_bypass (adj D.center) C.root u v z
    ((siteGraph D.center).adj_symm aw) ((siteGraph D.center).adj_symm ax)
    (fun h=>neq (congrArg Subtype.val h))
  · exact (mem_originalBlock C.root u).mp (inQ w wi aw)
  · exact (mem_originalBlock C.root v).mp bit

/-- Both original faces of the attachment edge have a different owner
as their third vertex. All other faces incident to the leaf are SOO. -/
theorem bridge_faces {a v : Fin D.m} (ai : a∈interiorSites D.center) (av : VoronoiAdjacent D.center a v)
    (only : ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=v) :
    ∃ (f g : VoronoiFace D.center) (i j : Fin D.B), f≠g ∧ i≠j ∧
      f.val={a,v,D.boundary.owner i} ∧ g.val={a,v,D.boundary.owner j} ∧
      ∀ q : VoronoiFace D.center,a∈q.val → q≠f → q≠g →
        ∀ w∈q.val,w≠a → w∈unitBoundaryCells D.center := by
  let F := Finset.univ.filter (fun f : VoronoiFace D.center=>a∈f.val ∧ v∈f.val)
  have card : F.card=2 := interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp ai) av
  obtain ⟨f,g,fg,E⟩ := Finset.card_eq_two.mp card
  have adjF (q : VoronoiFace D.center) (aq : a∈q.val) (w : Fin D.m) (wq : w∈q.val) (wa : w≠a) :
      VoronoiAdjacent D.center a w := ⟨wa.symm,D.witness q,D.witness_nearest q aq,D.witness_nearest q wq⟩
  have tag (q : VoronoiFace D.center) (hq : q∈F) : ∃ i : Fin D.B,q.val={a,v,D.boundary.owner i} := by
    obtain ⟨aq,vq⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨w,wq,wa,wv⟩ := face_exists_third_label q a v
    have own : w∈unitBoundaryCells D.center := by
      by_contra non
      exact wv (only w (mem_interiorSites.mpr non) (adjF q aq w wq wa))
    obtain ⟨i,oi⟩ := (D.owner_iff w).mp own
    refine ⟨i,?_⟩
    rw [oi]
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro aq (And.intro vq wq)
    · rw [q.card]; simp [av.1,wa.symm,wv.symm]
  obtain ⟨i,Fi⟩ := tag f (by rw [E]; simp)
  obtain ⟨j,Gj⟩ := tag g (by rw [E]; simp)
  have ij : i≠j := by
    intro eq; apply fg; apply Subtype.ext; rw [Fi,Gj,eq]
  refine ⟨f,g,i,j,fg,ij,Fi,Gj,?_⟩
  intro q aq qf qg w wq wa
  by_contra bad
  have e := only w (mem_interiorSites.mpr bad) (adjF q aq w wq wa)
  have m : q∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,aq,e ▸ wq⟩
  simp [E,qf,qg] at m

/-- The unique attachment has at most four original owner-neighbors and
at most one nonowner neighbor. Together with the physical private-point
minimum degree this forces its star to have four or five faces. -/
theorem leaf_degree (hR : R≤comparisonRadius) (hb : D.B=14) {a r : Fin D.m}
    (ai : a∈interiorSites D.center) (only : ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=r) :
    4≤(neighbors D.center a).card ∧ (neighbors D.center a).card≤5 := by
  refine ⟨interior_degree_at_least_four D.normalizedCover D.prepared.private_points a (mem_interiorSites.mp ai),?_⟩
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb a
  let block := DiskCovering.N24.Lower.B14.Footprint.chunk D b 3
  let sites := block.image D.boundary.owner
  have le : block.card≤4 := by
    exact (Finset.card_image_le.trans (by norm_num : (Finset.range (3+1)).card≤4))
  have sub : neighbors D.center a⊆insert r sites := by
    intro w m
    have adj := mem_neighbors.mp m
    by_cases ri : w∈interiorSites D.center
    · rw [only w ri adj]; simp
    have o : w∈unitBoundaryCells D.center := by
      by_contra ow; exact ri (mem_interiorSites.mpr ow)
    obtain ⟨i,oi⟩ := (D.owner_iff w).mp o
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr ⟨i,?_,oi⟩
    apply Finset.mem_image.mpr ⟨forward b i,?_,DiskCovering.N24.Lower.B14.NoAttachment.run_forward D b i⟩
    have bd := win i (oi.symm ▸ adj); exact Finset.mem_range.mpr (by omega)
  calc
    (neighbors D.center a).card ≤ (insert r sites).card := Finset.card_le_card sub
    _ ≤ sites.card+1 := Finset.card_insert_le _ _
    _ ≤ 5 := by have h : sites.card≤block.card := Finset.card_image_le; omega

/-- The fan multiplicity used by the leaf price ledger is the actual
number of faces at the leaf excluding its two bridge faces. -/
theorem fan_count (hR : R≤comparisonRadius) (hb : D.B=14) {a v : Fin D.m}
    (ai : a∈interiorSites D.center) (av : VoronoiAdjacent D.center a v)
    (only : ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=v) :
    let I := Finset.univ.filter (fun f : VoronoiFace D.center=>a∈f.val ∧ v∉f.val)
    I.card=2 ∨ I.card=3 := by
  let T := Finset.univ.filter (fun f : VoronoiFace D.center=>a∈f.val)
  let J := T.filter (fun f=>v∈f.val)
  let I := T.filter (fun f=>v∉f.val)
  have j : J.card=2 := by simpa [J,T,Finset.filter_filter] using interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp ai) av
  have t : T.card=(neighbors D.center a).card := by
    have H := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp ai)
    rwa [Fintype.card_subtype] at H
  have add : J.card+I.card=T.card := Finset.card_filter_add_card_filter_not (s:=T) (fun f=>v∈f.val)
  have ⟨lower,upper⟩ := leaf_degree D hR hb ai only
  have count : I.card=2 ∨ I.card=3 := by omega
  simpa [I,T,Finset.filter_filter] using count

/-- Actual leaf faces in positive cyclic order. The single missing owner
label is the root of the attachment. Every step between owners uses the same
lift and keeps its original face and any intervening three-owner ear. -/
def OrderedLeaf (a r : Fin D.m) : Prop :=
  ∃ (k : ℕ) (v : Fin k → Neighbor D.center a)
    (F : Fin k ≃ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center a) (rootAt : Fin k)
    (o : (i : Fin k) → i≠rootAt → Fin D.B) (b : Fin D.B),
    (k=4 ∨ k=5) ∧ Function.Injective v ∧ (v rootAt).val=r ∧
    (∀ i hi,D.boundary.owner (o i hi)=(v i).val ∧ forward b (o i hi)≤3) ∧
    (∀ i,(F i).val.val={a,(v i).val,(v (finRotate k i)).val}) ∧
    (∀ i,directedEdges (positiveTriangle (F i).val)=
      {(a,(v i).val),((v i).val,(v (finRotate k i)).val),((v (finRotate k i)).val,a)}) ∧
    ∀ i (hi : i≠rootAt) (hj : finRotate k i≠rootAt),
      let x := o i hi
      let y := o (finRotate k i) hj
      forward b x<forward b y ∧ forward b y≤forward b x+2 ∧
      (D.boundary.next x=y ∨ (D.boundary.next (D.boundary.next x)=y ∧ Ear D x))

theorem ordered_leaf (hR : R≤comparisonRadius) (hb : D.B=14) {a r : Fin D.m}
    (ai : a∈interiorSites D.center) (ar : VoronoiAdjacent D.center a r)
    (only : ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=r) :
    OrderedLeaf D a r := by
  let k := (neighbors D.center a).card
  have hz := mem_interiorSites.mp ai
  have ⟨low,high⟩ := leaf_degree D hR hb ai only
  have counts : k=4 ∨ k=5 := by dsimp [k]; omega
  obtain ⟨v,F,cyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hz (k:=k) rfl
  have vinj : Function.Injective v := by
    intro i j he
    apply F.injective
    rw [(cyc i).2,(cyc j).2,he]
  let rootNeighbor : Neighbor D.center a := ⟨r,ar⟩
  obtain ⟨rootAt,hr⟩ := F.surjective (step D.normalizedCover hz rootNeighbor).face
  have rootEq : v rootAt = rootNeighbor := step_face_injective D.normalizedCover hz
    ((cyc rootAt).2.symm.trans hr)
  have owners (i : Fin k) (hi : i≠rootAt) : (v i).val∈unitBoundaryCells D.center := by
    by_contra absent
    have eq : (v i).val=r := only _ (mem_interiorSites.mpr absent) (v i).property
    exact hi (vinj ((Subtype.ext eq : v i=rootNeighbor).trans rootEq.symm))
  let o (i : Fin k) (hi : i≠rootAt) := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨(v i).val,owners i hi⟩
  have label (i : Fin k) (hi : i≠rootAt) :
      D.boundary.owner (o i hi)=(v i).val := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb a
  have bound (i : Fin k) (hi : i≠rootAt) : forward b (o i hi)≤3 :=
    win _ (by rw [label i hi]; exact (v i).property)
  refine ⟨k,v,F,rootAt,o,b,counts,vinj,congrArg Subtype.val rootEq,
    fun i hi=>⟨label i hi,bound i hi⟩,?_,?_,?_⟩
  · intro i
    rw [(cyc i).2,(step D.normalizedCover hz (v i)).complete_faces,(cyc i).1]
  · intro i
    rw [(cyc i).2,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges,(cyc i).1]
  · intro i hi hj
    have side : (D.boundary.owner (o i hi),D.boundary.owner (o (finRotate k i) hj))∈
        directedEdges (positiveTriangle (F i).val) := by
      rw [label i hi,label _ hj,(cyc i).2,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges,(cyc i).1]
      simp
    have inc := directed_step D hR hb a hz (F i).val (F i).property side
    have dist := lift_next D hb (bound i hi) (bound _ hj) (inc.imp id And.left)
    exact ⟨dist.1,dist.2,inc⟩

/-- Walking in the positive leaf star from one oriented bridge triangle to
the other charges every intervening owner step to the common bridge span. -/
theorem bridge_span (hb : D.B=14) {a r : Fin D.m} (ai : a∈interiorSites D.center)
    (ri : r∈interiorSites D.center) (ord : OrderedLeaf D a r)
    {u v : Fin D.B} (f g : VoronoiFace D.center)
    (fl : (a,r)∈directedEdges (positiveTriangle f)) (gr : (r,a)∈directedEdges (positiveTriangle g))
    (fu : D.boundary.owner u∈f.val) (gv : D.boundary.owner v∈g.val) :
    (neighbors D.center a).card-2≤forward u v ∧ forward u v≤3 ∧
      ((∀ t,¬Ear D t) → forward u v=(neighbors D.center a).card-2 ∧
        ∀ p<(neighbors D.center a).card-2,∃ f : D.Face,f.val={a,
          D.boundary.owner (DiskCovering.N24.Lower.B14.Footprint.run D u p),D.boundary.owner (DiskCovering.N24.Lower.B14.Footprint.run D u (p+1))}) ∧
    Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Path D a u v ((neighbors D.center a).card-2)) := by
  obtain ⟨k,z,F,h,o,b,opts,_,root,lab,faces,edges,steps⟩ := ord
  have kdeg : k=(neighbors D.center a).card := by
    have eq := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp ai)
    have cc := Fintype.card_congr F
    rwa [Fintype.card_fin,eq] at cc
  let atN (i : ℕ) := (finRotate k)^[i] h
  have zero : atN 0=h := rfl
  have advance (n : ℕ) : finRotate k (atN n)=atN (n+1) := by
    dsimp only [atN]; rw [Function.iterate_succ_apply']
  have nz {i : ℕ} (ip : 0 < i) (ik : i<k) : atN i≠h := by
    intro eq
    have q := congrArg Fin.val eq
    change ((finRotate k)^[i] h).val=h.val at q
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val] at q
    have lim := h.isLt
    rcases opts with rfl|rfl <;> omega
  have lap : atN k=h := Fin.ext (by
    dsimp only [atN]; rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]; simp [Nat.mod_eq_of_lt h.isLt])
  have last : finRotate k (atN (k-1))=h := by
    rw [advance,show k-1+1=k by omega,lap]
  let tag (i : ℕ) (hi : 0 < i) (ik : i<k) := o (atN i) (nz hi ik)
  have nextTag (i : ℕ) (ok : finRotate k (atN i)≠h) (hi : i+1<k) :
      o (finRotate k (atN i)) ok=tag (i+1) (by omega) hi := by
    let I := {j : Fin k // j≠h}
    have endpoints : (⟨finRotate k (atN i),ok⟩ : I) = ⟨atN (i+1),nz (by omega) hi⟩ :=
      Subtype.ext (advance i)
    exact congrArg (fun j : I => o j.val j.property) endpoints
  have ltr : finRotate k h=atN 1 := advance 0
  have fa : (F h).val=f := directed_edge_unique D.normalizedCover _ _ _ (by rw [edges,root]; simp) fl
  have ga : (F (atN (k-1))).val=g :=
    directed_edge_unique D.normalizedCover _ _ _ (by rw [edges,last,root]; simp) gr
  have notA (j : Fin D.B) : D.boundary.owner j≠a := by
    intro eq; exact mem_interiorSites.mp ai (eq ▸ D.boundary.owner_boundary j)
  have notR (j : Fin D.B) : D.boundary.owner j≠r := by
    intro eq; exact mem_interiorSites.mp ri (eq ▸ D.boundary.owner_boundary j)
  rw [←fa,faces,root,ltr] at fu
  rw [←ga,faces,last,root] at gv
  have ue : D.boundary.owner u=(z (atN 1)).val := by simpa [notA u,notR u] using fu
  have ve : D.boundary.owner v=(z (atN (k-1))).val := by simpa [notA v,notR v] using gv
  have us : tag 1 (by omega) (by omega)=u :=
    D.owner_injective ((lab _ _).1.trans ue.symm)
  have vs : tag (k-1) (by omega) (by omega)=v :=
    D.owner_injective ((lab _ _).1.trans ve.symm)
  have walk (i : ℕ) (hi : i+1<k) :
      forward b u+i≤forward b (tag (i+1) (by omega) hi) := by
    induction i with
    | zero => simpa only [Nat.add_zero,us] using (Nat.le_refl (forward b u))
    | succ i ih =>
      have h := (steps (atN (i+1)) (nz (by omega) (by omega)) (by
        rw [advance]; exact nz (by omega) hi)).1
      rw [nextTag (i+1) _ hi] at h
      change forward b (tag (i+1) (by omega) (by omega))<forward b (tag ((i+1)+1) (by omega) hi) at h
      have prev := ih (by omega)
      omega
  have fin := walk (k-2) (by omega)
  have redu : k-2+1=k-1 := by omega
  have finish : tag (k-2+1) (by omega) (by omega)=v := by
    simpa only [redu] using vs
  rw [finish] at fin
  have ub : forward b u≤3 := us ▸ (lab (atN 1) (nz (by omega) (by omega))).2
  have vb : forward b v≤3 := vs ▸ (lab (atN (k-1)) (nz (by omega) (by omega))).2
  have e := lift_difference D hb ub vb (by omega)
  have path : Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Path D a u v (k-2)) := by
    let L := k-2
    let vertex (j : Fin (L+1)) := tag (j.val+1) (by omega) (by
      have hj : j.val < (k-2)+1 := j.isLt
      omega)
    refine ⟨⟨vertex,us,?_,?_⟩⟩
    · exact finish
    · intro j
      let idx := atN (j.val+1)
      have jl : j.val+2<k := by have hj : j.val < k-2 := j.isLt; omega
      have nr : finRotate k idx≠h := by dsimp [idx];rw [advance];exact nz (by omega) jl
      have nx := (steps idx (nz (by omega) (by omega)) nr).2.2
      dsimp only [idx] at nx
      rw [nextTag (j.val+1) nr jl] at nx
      refine ⟨nx,F idx,?_⟩
      have form := faces idx
      rw [show finRotate k idx=atN (j.val+2) from advance _] at form
      have l₁ := (lab idx (nz (by omega) (by omega))).1
      have l₂ := (lab (atN (j.val+2)) (nz (by omega) jl)).1
      apply form.trans
      change _ = {a,D.boundary.owner (o idx (nz (by omega) (by omega))),
        D.boundary.owner (o (atN (j.val+2)) (nz (by omega) jl))}
      rw [l₁,l₂]
  rw [←kdeg,e]
  refine ⟨by omega,by omega,?_,path⟩
  intro no
  have exactWalk (i : ℕ) (hi : i+1<k) :
      forward b (tag (i+1) (by omega) hi)=forward b u+i := by
    induction i with
    | zero => simp only [us,Nat.add_zero]
    | succ i ih =>
      let q := atN (i+1)
      have neq : q≠h := nz (by omega) (by omega)
      have nr : finRotate k q≠h := by dsimp [q]; rw [advance]; exact nz (by omega) hi
      have step := ((steps q neq nr).2.2).resolve_right (fun h=>no _ h.2)
      have one := lift_unit D hb (lab q neq).2 (lab _ nr).2 step
      dsimp only [q] at one
      rw [nextTag (i+1) nr hi] at one
      change forward b (tag ((i+1)+1) (by omega) hi)=forward b (tag (i+1) (by omega) (by omega))+1 at one
      rw [one,ih (by omega)]; omega
  have eq := exactWalk (k-2) (by omega)
  rw [finish] at eq
  refine ⟨by omega,?_⟩
  have lift (m : ℕ) (hm : m+1<k) : tag (m+1) (by omega) hm=DiskCovering.N24.Lower.B14.Footprint.run D u m := by
    have zt := exactWalk m hm
    have vbound := (lab (atN (m+1)) (nz (by omega) hm)).2
    change forward b (tag (m+1) (by omega) hm)≤3 at vbound
    have he : forward b u≤forward b (tag (m+1) (by omega) hm) := by rw [zt]; omega
    have len := lift_difference D hb ub vbound he
    have dst : forward u (tag (m+1) (by omega) hm)=m := by
      rw [len,zt]; omega
    exact (DiskCovering.N24.Lower.B14.NoAttachment.run_forward D u _).symm.trans (congrArg (DiskCovering.N24.Lower.B14.Footprint.run D u) dst)
  intro p range
  have qlt : p+2<k := by omega
  let idx := atN (p+1)
  have shape := faces idx
  rw [show finRotate k idx=atN (p+2) from advance (p+1)] at shape
  have e₁ : (z idx).val=D.boundary.owner (DiskCovering.N24.Lower.B14.Footprint.run D u p) :=
    ((lab idx (nz (by omega) (by omega))).1).symm.trans (congrArg D.boundary.owner (lift p (by omega)))
  have e₂ : (z (atN (p+2))).val=D.boundary.owner (DiskCovering.N24.Lower.B14.Footprint.run D u (p+1)) :=
    ((lab _ (nz (by omega) qlt)).1).symm.trans (congrArg D.boundary.owner (lift (p+1) qlt))
  exact ⟨(F idx).val,by simpa only [e₁,e₂] using shape⟩

/-- The real root star has exactly one leaf occurrence. Its two adjacent
faces are the bridge faces. Both ordinary sides lift into one root window
and each length-two advance is backed by the original ear. -/
def RootFan (C : CentralGeometry D) (a : Fin D.m) (r : Fin C.rim.size) : Prop :=
  let P := star D C r
  ∃ (cut : Fin P.length) (b : Fin D.B),
    P.vertex cut=a ∧ 1<cut.val ∧ cut.val+2<P.length ∧
    (∀ (j : Fin P.length),0<j.val → j.val+1<P.length → j≠cut →
      ∃ i : Fin D.B,D.boundary.owner i=P.vertex j ∧ forward b i≤3) ∧
    ∀ (t : Fin (P.length-1)) (i j : Fin D.B),
      D.boundary.owner i=P.vertex ⟨t.val,by have ht:=t.isLt; omega⟩ →
      D.boundary.owner j=P.vertex ⟨t.val+1,by have ht:=t.isLt; omega⟩ →
      forward b i<forward b j ∧ forward b j≤forward b i+2 ∧
      (D.boundary.next i=j ∨ (D.boundary.next (D.boundary.next i)=j ∧ Ear D i))

theorem root_fan (C : CentralGeometry D) (hR : R≤comparisonRadius) (hb : D.B=14)
    {a : Fin D.m} {r : Fin C.rim.size} (one : (outerNonowners C).card=1)
    (leaf : outerNonowners C={a}) (f : VoronoiFace D.center)
    (af : a∈f.val) (rf : C.rim.vertex r∈f.val) : RootFan D C a r := by
  let P := star D C r
  have aleaf : a∈outerNonowners C := by rw [leaf]; simp
  obtain ⟨ai,out⟩ := Finset.mem_sdiff.mp aleaf
  have ar : a≠C.rim.vertex r := fun h => out (h.symm ▸ (Finset.mem_inter.mp (C.rim.vertex_mem r)).1)
  obtain ⟨t,ht⟩ := P.face_complete f (fun sub=>out (sub af)) rf
  have atFace : a∈(P.face t).val := ht.symm ▸ af
  rw [P.face_vertices] at atFace
  simp only [Finset.mem_insert, Finset.mem_singleton] at atFace
  have occurs : ∃ cut : Fin P.length,P.vertex cut=a := by
    rcases atFace.resolve_left ar with h|h
    · exact ⟨_,h.symm⟩
    · exact ⟨_,h.symm⟩
  obtain ⟨cut,cutEq⟩ := occurs
  have outside (u : Fin C.rim.size) : a≠C.rim.vertex u :=
    fun h => out (h.symm ▸ (Finset.mem_inter.mp (C.rim.vertex_mem u)).1)
  have notGuard (u : Fin C.rim.size) : a≠C.rim.support u :=
    fun h => mem_interiorSites.mp ai (h.symm ▸ C.rim.support_outer u)
  obtain ⟨plen,leftGuard,rightGuard⟩ := end_supports D C r
  have interior : 1<cut.val ∧ cut.val+2<P.length := by
    have lp : 3 ≤ P.length := plen
    have hc : cut.val < P.length := cut.isLt
    have fst (e : cut.val=0) : False := by
      have he : cut=⟨0,by omega⟩ := Fin.ext e
      exact outside _ (cutEq.symm.trans ((congrArg P.vertex he).trans P.first_eq))
    have lst (e : cut.val=P.length-1) : False := by
      have he : cut=⟨P.length-1,by omega⟩ := Fin.ext e
      exact outside _ (cutEq.symm.trans ((congrArg P.vertex he).trans P.last_eq))
    have lg (e : cut.val=1) : False := by
      have he : cut=⟨1,by omega⟩ := Fin.ext e
      exact notGuard _ (cutEq.symm.trans ((congrArg P.vertex he).trans leftGuard))
    have rg (e : cut.val=P.length-2) : False := by
      have he : cut=⟨P.length-2,by omega⟩ := Fin.ext e
      exact notGuard _ (cutEq.symm.trans ((congrArg P.vertex he).trans rightGuard))
    refine ⟨?_,?_⟩
    · by_contra! h
      by_cases zero : cut.val=0
      · exact fst zero
      · exact lg (by omega)
    · by_contra! h
      by_cases final : cut.val=P.length-1
      · exact lst final
      · exact rg (by omega)
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb (C.rim.vertex r)
  have bound (j : Fin P.length) (i : Fin D.B) (eq : D.boundary.owner i=P.vertex j) :
      forward b i≤3 := by
    have nonfirst : 0<j.val := by
      have lp : 3 ≤ P.length := plen
      by_contra! h
      let initial : Fin P.length := ⟨0,by omega⟩
      have ej : j=initial := Fin.ext (by change j.val=0; omega)
      have m := D.boundary.owner_boundary i
      rw [eq,ej,P.first_eq] at m
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim _ m
    apply win
    rw [eq]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.adjacent_original D.normalizedCover
      (adjacent_star D C r j nonfirst)
  obtain ⟨x,hx,positions⟩ := attachment_positions D C one
  have xa : x=a := Finset.mem_singleton.mp (leaf ▸ hx)
  refine ⟨cut,b,cutEq,interior.1,interior.2,?_,?_⟩
  · intro j jf jl ne
    rcases positions r j jf jl with exceptional | ⟨i,hi⟩
    · exact False.elim (ne (P.vertex.injective (exceptional.trans (xa.trans cutEq.symm))))
    · exact ⟨i,hi,bound j i hi⟩
  · intro t i j hi hj
    have inc := star_step D hR hb C r t hi.symm hj.symm
    have dist := lift_next D hb (bound _ i hi) (bound _ j hj) (inc.imp id And.left)
    exact ⟨dist.1,dist.2,inc⟩

/-- In a four-owner window a forward bridge of length at most three
keeps its increasing lift. -/
private theorem same_window (hb : D.B=14) {b u v : Fin D.B}
    (su : forward b u≤3) (sv : forward b v≤3) (uv : forward u v≤3) :
    forward b u+forward u v=forward b v := by
  have B : b.val < 14 := hb ▸ b.isLt
  have U : u.val < 14 := hb ▸ u.isLt
  have V : v.val < 14 := hb ▸ v.isLt
  have depth (x y : Fin D.B) : forward x y =
      if x.val≤y.val then y.val-x.val else 14-x.val+y.val := by
    unfold forward
    exact congrArg (fun n : ℕ => if x.val≤y.val then y.val-x.val else n-x.val+y.val) hb
  rw [depth b u] at su
  rw [depth b v] at sv
  rw [depth u v] at uv
  rw [depth b u,depth u v,depth b v]
  split_ifs at * <;> omega

private theorem climb (L : ℕ → ℕ) {lo hi : ℕ} (range : lo≤hi)
    (up : ∀ n,lo≤n → n<hi → L n<L (n+1)) : L lo+(hi-lo)≤L hi := by
  induction hi,range using Nat.le_induction with
  | base => simp
  | succ m lm ih =>
    have l := ih (fun n ln nm=>up n ln (by omega))
    have h := up m lm (by omega)
    omega

private theorem climb_eq (L : ℕ → ℕ) {lo hi : ℕ} (range : lo≤hi)
    (one : ∀ n,lo≤n → n<hi → L (n+1)=L n+1) : L hi=L lo+(hi-lo) := by
  induction hi,range using Nat.le_induction with
  | base => simp
  | succ m lm ih =>
    have w := ih (fun n hn hm=>one n hn (by omega))
    rw [one m lm (by omega),w]; omega

abbrev RootFaces (C : CentralGeometry D) (a : Fin D.m) (s : Fin C.rim.size) := DiskCovering.N24.Lower.B14.LeafChart.RootFaces D C a s

/-- Each of the root SOO faces and the leaf SOO faces advances along
one shared four-owner interval. Both side lengths and the whole leaf
advance refer to the roots of the same two original bridge triangles. -/
theorem root_leaf_budget (hb : D.B=14) (C : CentralGeometry D)
    {a : Fin D.m} {r : Fin C.rim.size} (ai : a∈interiorSites D.center)
    (root : RootFan D C a r) (leaf : OrderedLeaf D a (C.rim.vertex r)) :
    ((star D C r).length-5) + ((neighbors D.center a).card-2) ≤ span D C r ∧
      span D C r≤3 ∧ ((∀ t,¬Ear D t) →
        span D C r=((star D C r).length-5)+((neighbors D.center a).card-2) ∧ RootFaces D C a r) ∧
        Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Split D (C.rim.vertex r) a (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r)) (guard D C r)
          ((star D C r).length-5) ((neighbors D.center a).card-2)) := by
  let P := star D C r
  obtain ⟨cut,b,ce,cl,cr,tags,steps⟩ := root
  change cut.val+2<P.length at cr
  have plen : 5≤P.length := by omega
  let interior (j : Fin P.length) := 0<j.val ∧ j.val+1<P.length ∧ j≠cut
  let tag (j : Fin P.length) := if h : interior j then Classical.choose (tags j h.1 h.2.1 h.2.2) else b
  have data (j : Fin P.length) (h : interior j) :
      D.boundary.owner (tag j)=P.vertex j ∧ forward b (tag j)≤3 := by
    simpa only [tag,dite_eq_left h] using Classical.choose_spec (tags j h.1 h.2.1 h.2.2)
  let L (t : ℕ) := if h : t<P.length then forward b (tag ⟨t,h⟩) else 0
  have lv (i : Fin P.length) : L i.val=forward b (tag i) := dite_eq_left i.isLt
  have intg (n : ℕ) (p : 0<n) (q : n+1<P.length) (m : n≠cut.val) :
      interior (⟨n,by omega⟩ : Fin P.length) :=
    ⟨p,q,fun h=>m (congrArg Fin.val h)⟩
  have climbStep (i : ℕ) (p : 0 < i) (q : i+2<P.length) (m : i≠cut.val) (n : i+1≠cut.val) :
      L i<L (i+1) ∧ ((∀ t,¬Ear D t) → L (i+1)=L i+1) := by
    let j : Fin P.length := ⟨i,by omega⟩
    let k : Fin P.length := ⟨i+1,by omega⟩
    let i' : Fin (P.length-1) := ⟨i,by omega⟩
    have z := (steps i' (tag j) (tag k) (data j (intg _ p (by omega) m)).1
      (data k (intg _ (by omega) (by omega) n)).1)
    refine ⟨by simpa only [←lv j,←lv k] using z.1,?_⟩
    intro no
    have unit := z.2.2.resolve_right (fun h=>no _ h.2)
    simpa only [←lv j,←lv k] using lift_unit D hb (data j (intg _ p (by omega) m)).2
      (data k (intg _ (by omega) (by omega) n)).2 unit
  let l : Fin P.length := ⟨cut.val-1,by omega⟩
  let u : Fin P.length := ⟨cut.val+1,by omega⟩
  let left : Fin (P.length-1) := ⟨cut.val-1,by omega⟩
  let right : Fin (P.length-1) := ⟨cut.val,by omega⟩
  have lcut : (⟨left.val+1,by have := left.isLt; omega⟩ : Fin P.length)=cut :=
    Fin.ext (by dsimp [left]; omega)
  have il' : interior l := intg (cut.val-1) (by omega) (by omega) (by omega)
  have iu' : interior u := intg (cut.val+1) (by omega) (by omega) (by omega)
  have il := data l il'
  have iu := data u iu' 
  have fl := P.face_direction left
  change (C.rim.vertex r,P.vertex l)∈_ at fl
  have fr := P.face_direction right
  change (C.rim.vertex r,P.vertex cut)∈_ at fr
  rw [ce] at fr
  have am : a∈(positiveTriangle (P.face left)).vertices := by
    rw [positiveTriangle_vertices,P.face_vertices,lcut,ce]; simp
  have ra : a≠C.rim.vertex r := ce ▸ P.vertex_ne cut
  have al : a≠P.vertex l := by
    rw [←ce]; exact P.vertex.injective.ne (fun h=>by have := congrArg Fin.val h; dsimp [l] at this; omega)
  have back := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _)
    fl am ra al).2
  have gm : D.boundary.owner (tag u)∈(P.face right).val := by
    rw [iu.1,P.face_vertices]; simp [u,right]
  have fm : D.boundary.owner (tag l)∈(P.face left).val := by
    rw [il.1,P.face_vertices]; simp [l,left]
  have ri := originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem r)).1
  have jump := bridge_span D hb ai ri leaf (P.face left) (P.face right) back fr fm gm
  have win := same_window D hb il.2 iu.2 jump.2.1
  rw [←lv l,←lv u] at win
  change L (cut.val-1)+forward (tag l) (tag u)=L (cut.val+1) at win
  have before := climb L (show 1≤cut.val-1 by omega) (fun n lo hi=>(climbStep n (by omega) (by omega) (by omega) (by omega)).1)
  have after := climb L (show cut.val+1≤P.length-2 by omega) (fun n lo hi=>(climbStep n (by omega) (by omega) (by omega) (by omega)).1)
  let z : Fin P.length := ⟨1,by omega⟩
  let e : Fin P.length := ⟨P.length-2,by omega⟩
  have zdata := data z (intg _ (by decide) (by omega) (by omega))
  have edata := data e (intg (P.length-2) (by omega) (by omega) (by omega))
  have ends := end_supports D C r
  have ze : tag z=guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r) :=
    D.owner_injective (zdata.1.trans (ends.2.1.trans (guard_label D C _).symm))
  have ee : tag e=guard D C r :=
    D.owner_injective (edata.1.trans (ends.2.2.trans (guard_label D C _).symm))
  have low := jump.1
  have hz : forward b (tag z)≤forward b (tag e) := by
    rw [←lv z,←lv e]; change L 1≤L (P.length-2); omega
  have size := lift_difference D hb zdata.2 edata.2 hz
  rw [←lv z,←lv e] at size
  change forward (tag z) (tag e)=L (P.length-2)-L 1 at size
  have segment (k n : ℕ) (pos : 0<k) (endFit : k+n+1<P.length)
      (avoids : ∀ j≤n,k+j≠cut.val) :
      Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Path D (C.rim.vertex r) (tag ⟨k,by omega⟩) (tag ⟨k+n,by omega⟩) n) := by
    let loc (j : Fin (n+1)) : Fin P.length := ⟨k+j.val,by have:=j.isLt;omega⟩
    let tag' (j : Fin (n+1)) := tag (loc j)
    have mid (j : Fin (n+1)) : interior (loc j) :=
      intg (k+j.val) (by omega) (by have := j.isLt; omega) (avoids _ (by have:=j.isLt;omega))
    refine ⟨⟨tag',by simp [tag',loc],rfl,?_⟩⟩
    intro j
    let t : Fin (P.length-1) := ⟨k+j.val,by have:=j.isLt;omega⟩
    have ltag := (data _ (mid j.castSucc)).1
    have rtag := (data _ (mid j.succ)).1
    have ident : (⟨t.val+1,by have:=t.isLt;omega⟩ : Fin P.length)=loc j.succ := Fin.ext (by dsimp [t,loc];omega)
    have rr : D.boundary.owner (tag' j.succ)=P.vertex ⟨t.val+1,by have:=t.isLt;omega⟩ := ident.symm ▸ rtag
    have leftV : D.boundary.owner (tag' j.castSucc) = P.vertex ⟨t.val,by have := t.isLt; omega⟩ := ltag
    exact ⟨(steps t _ _ leftV rr).2.2,P.face t,by rw [P.face_vertices,←leftV,←rr]⟩
  obtain ⟨detour⟩ := jump.2.2.2
  let x := cut.val-2
  let y := P.length-cut.val-3
  obtain ⟨ls⟩ := segment 1 x (by decide) (by dsimp [x];omega) (fun j hj=>by dsimp [x] at hj;omega)
  obtain ⟨rs⟩ := segment (cut.val+1) y (by omega) (by dsimp [y];omega) (fun j _=>by omega)
  have Lend : (⟨1+x,by dsimp [x];omega⟩ : Fin P.length)=l := Fin.ext (by dsimp [x,l];omega)
  have Rend : (⟨cut.val+1+y,by dsimp [y];omega⟩ : Fin P.length)=e := Fin.ext (by dsimp [y,e];omega)
  rw [Lend] at ls
  rw [Rend] at rs
  have B1 : (P.face left).val={a,C.rim.vertex r,D.boundary.owner (tag l)} := by
    rw [P.face_vertices,lcut,ce]
    change {C.rim.vertex r,P.vertex l,a}=_
    rw [←il.1]
    calc
      _ = {C.rim.vertex r,a,D.boundary.owner (tag l)} :=
        congrArg (insert (C.rim.vertex r)) (Finset.pair_comm _ _)
      _ = _ := Finset.insert_comm _ _ _
  have B2 : (P.face right).val={a,C.rim.vertex r,D.boundary.owner (tag u)} := by
    rw [P.face_vertices];change {C.rim.vertex r,P.vertex cut,P.vertex u}=_
    rw [ce,←iu.1]; exact Finset.insert_comm _ _ _
  have splitting : Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Split D (C.rim.vertex r) a (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r))
      (guard D C r) (P.length-5) ((neighbors D.center a).card-2)) := by
    rw [←ze,←ee]
    exact ⟨⟨x,y,by dsimp [x,y];omega,tag l,tag u,ls,detour,rs,⟨_,B1⟩,⟨_,B2⟩⟩⟩
  refine ⟨?_,?_,?_,splitting⟩
  · change P.length-5+((neighbors D.center a).card-2)≤forward (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r)) (guard D C r)
    rw [←ze,←ee,size];omega
  · have endpoint := edata.2
    rw [←lv e] at endpoint
    change L (P.length-2)≤3 at endpoint
    change forward _ _≤3
    rw [←ze,←ee,size];omega
  intro no
  have pre := climb_eq L (show 1≤cut.val-1 by omega)
    (fun n lo hi=>(climbStep n (by omega) (by omega) (by omega) (by omega)).2 no)
  have post := climb_eq L (show cut.val+1≤P.length-2 by omega)
    (fun n lo hi=>(climbStep n (by omega) (by omega) (by omega) (by omega)).2 no)
  obtain ⟨fee,leafFaces⟩ := jump.2.2.1 no
  have full : L (P.length-2)-L 1=P.length-5+((neighbors D.center a).card-2) := by omega
  refine ⟨by change forward _ _=_;rw [←ze,←ee,size];exact full,?_⟩
  let front := cut.val-2
  let leafCount := (neighbors D.center a).card-2
  let st := guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r)
  let atOwner (n : ℕ) := DiskCovering.N24.Lower.B14.Footprint.run D st n
  have preAt {j : ℕ} (hj : 1≤j) (lo : j<cut.val) : L j=L 1+(j-1) :=
    climb_eq L hj (fun n _ _=>(climbStep n (by omega) (by omega) (by omega) (by omega)).2 no)
  have postAt {j : ℕ} (lo : cut.val<j) (hj : j≤P.length-2) :
      L j=L 1+front+leafCount+(j-(cut.val+1)) := by
    have w := climb_eq L (show cut.val+1≤j by omega)
      (fun n _ _=>(climbStep n (by omega) (by omega) (by omega) (by omega)).2 no)
    dsimp [front,leafCount]; omega
  have locate (j : Fin P.length) (mj : interior j) (p : ℕ) (hp : L j.val=L 1+p) :
      tag j=atOwner p := by
    have w := lift_difference D hb zdata.2 (data j mj).2
      (by rw [←lv z,←lv j]; change L 1≤_; omega)
    rw [←lv z,←lv j,ze] at w
    have eq : forward st (tag j)=p := by
      change forward st (tag j)=L j.val-L 1 at w
      omega
    change tag j=DiskCovering.N24.Lower.B14.Footprint.run D st p
    rw [←eq,DiskCovering.N24.Lower.B14.NoAttachment.run_forward]
  have L₁ : tag l=atOwner front := locate l il' _ (by change L (cut.val-1)=L 1+front; dsimp [front]; omega)
  have L₂ : tag u=atOwner (front+leafCount) := locate u iu' _ (by change L (cut.val+1)=L 1+(front+leafCount); dsimp [front,leafCount]; omega)
  have atSite (i p : ℕ) (h : i<P.length) (m : interior (⟨i,h⟩ : Fin P.length)) (w : L i=L 1+p) :
      P.vertex ⟨i,h⟩=D.boundary.owner (atOwner p) :=
    (data _ m).1.symm.trans (congrArg D.boundary.owner (locate _ m p w))
  have shellStep (i p : ℕ) (pos : 0 < i) (hi : i+2<P.length) (ne : i≠cut.val) (nxt : i+1≠cut.val)
      (w : L i=L 1+p) (z : L (i+1)=L 1+(p+1)) :
      ∃ f : D.Face,f.val={C.rim.vertex r,D.boundary.owner (atOwner p),D.boundary.owner (atOwner (p+1))} := by
    let q : Fin (P.length-1) := ⟨i,by omega⟩
    have x := atSite i p (by omega) (intg _ pos (by omega) ne) w
    have y := atSite (i+1) (p+1) (by omega) (intg _ (by omega) (by omega) nxt) z
    exact ⟨P.face q,by simpa only [q,x,y] using P.face_vertices q⟩
  have rotate (u v : ℕ) : DiskCovering.N24.Lower.B14.Footprint.run D (atOwner u) v=atOwner (u+v) := by
    change (finRotate D.B)^[v] ((finRotate D.B)^[u] st)=(finRotate D.B)^[u+v] st
    rw [Nat.add_comm u v,Function.iterate_add_apply]
  change ∃ left≤P.length-5,_
  refine ⟨front,by dsimp [front]; omega,?_,?_,?_⟩
  · intro p hp
    have spanEq : span D C r=P.length-5+leafCount := by
      change forward (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim r)) (guard D C r)=_
      rw [←ze,←ee,size]; exact full
    change ∃ f : D.Face,f.val={if front≤p ∧ p<front+leafCount then a else C.rim.vertex r,
      D.boundary.owner (atOwner p),D.boundary.owner (atOwner (p+1))}
    by_cases mid : front≤p ∧ p<front+leafCount
    · rw [ite_eq_left mid]
      obtain ⟨f,shape⟩ := leafFaces (p-front) (by dsimp [leafCount] at mid; omega)
      rw [L₁,rotate,rotate,show front+(p-front)=p by omega,show front+(p-front+1)=p+1 by omega] at shape
      exact ⟨f,shape⟩
    · rw [ite_eq_right mid]
      by_cases first : p<front
      · have pri := preAt (j:=p+1) (by omega) (by dsimp [front] at first; omega)
        have nxt := preAt (j:=p+2) (by omega) (by dsimp [front] at first; omega)
        exact shellStep (p+1) p (by omega) (by dsimp [front] at first; omega) (by dsimp [front] at first; omega)
          (by dsimp [front] at first; omega) (by rw [pri]; omega)
          (by rw [show p+1+1=p+2 by omega,nxt]; omega)
      · let i := cut.val+1+(p-(front+leafCount))
        have tail : front+leafCount≤p := by omega
        have lo : cut.val < i := by dsimp [i]; omega
        have hi : i+1≤P.length-2 := by dsimp [i,front] at *; omega
        have cur := postAt (j:=i) lo (by omega)
        have nxt := postAt (j:=i+1) (by omega) hi
        exact shellStep i p (by omega) (by omega) (by omega) (by omega)
          (by dsimp [i] at *; omega) (by dsimp [i] at *; omega)
  · refine ⟨P.face left,?_⟩
    have owner := il.1.symm.trans (congrArg D.boundary.owner L₁)
    rw [P.face_vertices,lcut,ce]
    change {C.rim.vertex r,P.vertex l,a}={a,C.rim.vertex r,D.boundary.owner (atOwner front)}
    rw [owner]; ext x; simp [or_comm,or_assoc]
  · refine ⟨P.face right,?_⟩
    have owner := iu.1.symm.trans (congrArg D.boundary.owner L₂)
    change (P.face right).val={a,C.rim.vertex r,D.boundary.owner (atOwner (front+leafCount))}
    rw [P.face_vertices]
    change {C.rim.vertex r,P.vertex cut,P.vertex u}=_
    rw [ce,owner]; ext x; simp [or_comm,or_assoc]

/-- The unique attachment affects only the fan at its own shell root.
At every other shell vertex the entire outside star is read in the original
owner order, with consistent lifts, actual end guards and actual skipped ears. -/
theorem regular_fans (C : CentralGeometry D) (hR : R≤comparisonRadius) (hb : D.B=14)
    {a : Fin D.m} {r : Fin C.rim.size} (one : (outerNonowners C).card=1)
    (leaf : outerNonowners C={a})
    (only : ∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=C.rim.vertex r)
    (s : Fin C.rim.size) (other : s≠r) :
    ∃ o : Fin ((star D C s).length-2) → Fin D.B,
      (∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j)) ∧
      OrderedFan D C s o ∧ span D C s≤3 := by
  obtain ⟨x,hx,positions⟩ := attachment_positions D C one
  have xa : x=a := Finset.mem_singleton.mp (leaf ▸ hx)
  have each (j : Fin ((star D C s).length-2)) :
      ∃ i : Fin D.B,D.boundary.owner i=(star D C s).vertex (midIndex D C s j) := by
    let k := midIndex D C s j
    have first : 0<k.val := by dsimp [k,midIndex]; omega
    have last : k.val+1<(star D C s).length := by
      have hj := j.isLt
      dsimp [k,midIndex]; omega
    rcases positions s k first last with special | owned
    · have adj := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.adjacent_original D.normalizedCover (adjacent_star D C s k first)
      rw [special,xa] at adj
      have inside := originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem s)).1
      exact False.elim (other (C.rim.vertex.injective
        (only _ inside ((siteGraph D.center).adj_symm adj))))
    · exact owned
  let o := fun j => Classical.choose (each j)
  have label (j) : D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j) :=
    Classical.choose_spec (each j)
  have ordered := increasing_fan_of_labels D hR hb C s o label
  exact ⟨o,label,ordered,span_le_of_ordered D hb C s ordered⟩

abbrev RegularFaces (C : CentralGeometry D) (s : Fin C.rim.size) := DiskCovering.N24.Lower.B14.LeafChart.RegularFaces D C s

/-- The actual fan counts in canonical shell order. The seven ordinary
entries are the numbers of original SOO faces in the original shell stars. -/
def ordinaryWord (C : CentralGeometry D) (hk : C.rim.size=8) (F : DiskCovering.N24.Lower.B14.LeafCoreFrame.Frame) : List ℕ :=
  List.ofFn fun i : Fin 7=>
    (star D C ((F.shell ((DiskCovering.N24.Lower.B14.LeafOriginalCore.rootSlot F).succAbove i)).cast hk.symm)).length-3

def noEarCode (C : CentralGeometry D) (hk : C.rim.size=8) (a : Fin D.m)
    (s : Fin C.rim.size) (F : DiskCovering.N24.Lower.B14.LeafCoreFrame.Frame) : ℕ :=
  DiskCovering.N24.Lower.B14.LeafDomain.fanCode (DiskCovering.N24.Lower.B14.LeafRoutes.root (F.group false)) (ordinaryWord D C hk F)
    ((star D C s).length-5) ((neighbors D.center a).card-2)

/-- With no three-owner ear, the original fourteen edges all contribute.
Both the root digits and all ordinary digits come from actual star sizes.
The selected catalogued row or residual key belongs to this exact word. -/
def NoEarReading (C : CentralGeometry D) (hb : D.B=14) (hk : C.rim.size=8) (a : Fin D.m) (s : Fin C.rim.size) : Prop :=
  ∃ F : DiskCovering.N24.Lower.B14.LeafCoreFrame.Frame,F.shell (DiskCovering.N24.Lower.B14.LeafOriginalCore.rootSlot F)=s.cast hk ∧
    let g := F.group false
    let code := noEarCode D C hk a s F
    let key := DiskCovering.N24.Lower.B14.LeafDomain.signature code 0
    DiskCovering.N24.Lower.B14.NoAttachment.Chart (DiskCovering.N24.Lower.B14.LeafChart.ticket D C hb hk F) (DiskCovering.N24.Lower.B14.LeafChart.placementOf D C hb hk F) ∧
      key∈DiskCovering.N24.Lower.B14.LeafDomain.keys (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g) ∧
      (∃ i,DiskCovering.N24.Lower.B14.LeafDomain.rowKey ((DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i)=key ∧
        DiskCovering.N24.Lower.B14.LeafRounding.Pays (((DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i).toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g)) ∧
        DiskCovering.N24.Lower.B14.LeafFaceCharge.Prices D (((DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i).toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g))) ∧
      (let P := DiskCovering.N24.Lower.B14.LeafChart.placementOf D C hb hk F
       ∃ (site : Fin 24 ↪ Fin D.m) (left : ℕ),left≤DiskCovering.N24.Lower.B14.LeafLayouts.fan key (DiskCovering.N24.Lower.B14.LeafRoutes.root g) ∧ DiskCovering.N24.Lower.B14.LeafBill.noEar g key left=true ∧
         DiskCovering.N24.Lower.B14.LeafOriginalCore.Named D C hk F site ∧ site 23=a ∧
         (∀ i : Fin 14,site (DiskCovering.N24.Lower.B14.PlacedStress.ownerId i)=D.boundary.owner (P.O i)) ∧
         (∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center) ∧
         (∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.core g,HasOriginalFace D site t) ∧
         ∀ j : Fin 8,∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.strip (DiskCovering.N24.Lower.B14.LeafRoutes.root g) key left j.val,HasOriginalFace D site t) ∧
      (∀ P : DiskCovering.N24.Lower.B14.PlacedStress.Placement D C,∃ site : Fin 24 ↪ Fin D.m,
        DiskCovering.N24.Lower.B14.LeafOriginalCore.Named D C hk F site ∧
        (∀ i : Fin 14,site (DiskCovering.N24.Lower.B14.PlacedStress.ownerId i)=D.boundary.owner (P.O i)) ∧
        site 23=a ∧ (∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center) ∧
        ∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.core g,HasOriginalFace D site t)

set_option maxHeartbeats 600000 in
theorem no_ear_reading (C : CentralGeometry D) (hR : R≤comparisonRadius) (hb : D.B=14)
    (hk : C.rim.size=8) (hd : (deepSites D.center).card=1) {a : Fin D.m} {s : Fin C.rim.size}
    (complete : DiskCovering.N24.Lower.B14.LeafOriginalCore.Completion D C hk s a) (total : (∑ t,span D C t)=14)
    (degree : 4≤(neighbors D.center a).card ∧ (neighbors D.center a).card≤5)
    (root : span D C s≤3 ∧ span D C s=((star D C s).length-5)+((neighbors D.center a).card-2))
    (reg : ∀ t,t≠s → span D C t=(star D C t).length-3 ∧ span D C t≤3)
    (rootFs : RootFaces D C a s) (regFs : RegularFaces D C s) (no : ∀ t,¬Ear D t) : NoEarReading D C hb hk a s := by
  obtain ⟨F,cut,faces,prices,names⟩ := complete
  let g := F.group false
  let r := DiskCovering.N24.Lower.B14.LeafOriginalCore.rootSlot F
  let sh : Fin 8 ≃ Fin C.rim.size :=
    (Equiv.ofBijective F.shell ⟨DiskCovering.N24.Lower.B14.LeafOriginalCore.shell_injective F,
      Finite.injective_iff_surjective.mp (DiskCovering.N24.Lower.B14.LeafOriginalCore.shell_injective F)⟩).trans (finCongr hk.symm)
  have rs : sh r=s := Fin.ext (congrArg (fun i : Fin 8 => i.val) cut)
  have ord (i : Fin 7) : sh (r.succAbove i)≠s :=
    fun e=>Fin.succAbove_ne r i (sh.injective (e.trans rs.symm))
  let W := ordinaryWord D C hk F
  let spanAt (i : Fin 8) := span D C (sh i)
  have data (j : Fin 7) : spanAt (r.succAbove j)=(star D C (sh (r.succAbove j))).length-3 :=
    (reg _ (ord j)).1
  have sum : W.sum+span D C s=14 := by
    have reindexed : (∑ i,spanAt i)=14 := (Equiv.sum_comp sh (span D C)).trans total
    rw [Fin.sum_univ_succAbove spanAt r] at reindexed
    have word : W.sum=∑ i : Fin 7,spanAt (r.succAbove i) := by
      change (List.ofFn (fun i : Fin 7=>(star D C (sh (r.succAbove i))).length-3)).sum=_
      rw [Fin.sum_ofFn]
      exact Finset.sum_congr rfl (fun j _=>(data j).symm)
    rw [word]
    have rsum : spanAt r=span D C s := congrArg (span D C) rs
    omega
  have guarded := (DiskCovering.N24.Lower.B14.LeafCore.guards_and_degree D C hR hb hk hd).1
  have pos := positive_spans D hR hb C (Or.inl hk)
  rw [guarded] at pos
  have all : (Finset.univ.filter (fun t=>0<span D C t))=(Finset.univ : Finset (Fin C.rim.size)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [hk] using pos
  have small : ∀ x∈W,1≤x ∧ x≤3 := by
    intro x mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    change 1≤(star D C (sh (r.succAbove j))).length-3 ∧
      (star D C (sh (r.succAbove j))).length-3≤3
    rw [←data]
    have m : sh (r.succAbove j)∈Finset.univ.filter (fun t=>0<span D C t) := by rw [all]; simp
    exact ⟨(Finset.mem_filter.mp m).2,(reg _ (ord j)).2⟩
  let rr := (star D C s).length-5
  let leaf := (neighbors D.center a).card-2
  have rsml : rr≤1 := by dsimp [rr]; omega
  have lsml : leaf=2 ∨ leaf=3 := by dsimp [leaf]; omega
  have n : W.length=7 := List.length_ofFn
  have ear : DiskCovering.N24.Lower.B14.LeafRoutes.ear g=0 := DiskCovering.N24.Lower.B14.LeafOriginalCore.group_ear F false
  have legal : DiskCovering.N24.Lower.B14.LeafDomain.allowed (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g) W rr leaf 0=true := by
    rw [ear]; apply decide_eq_true
    refine ⟨by dsimp [rr,leaf]; omega,by dsimp [rr,leaf]; omega,by simp⟩
  have listed := DiskCovering.N24.Lower.B14.LeafDomain.covers (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g) W rr leaf 0 n small rsml lsml (by decide) legal
  have chart := DiskCovering.N24.Lower.B14.LeafChart.read D C hR hb hk F (fun t=>by
    by_cases same : t=s
    · exact same.symm ▸ root.1
    · exact (reg t same).2)
  let P := DiskCovering.N24.Lower.B14.LeafChart.placementOf D C hb hk F
  let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature (DiskCovering.N24.Lower.B14.LeafDomain.fanCode (DiskCovering.N24.Lower.B14.LeafRoutes.root g) W rr leaf) 0
  have rid : r.val=DiskCovering.N24.Lower.B14.LeafRoutes.root g := Nat.mod_eq_of_lt (DiskCovering.N24.Lower.B14.LeafChart.group_root F)
  let V (i : Fin 7) := (star D C (sh (r.succAbove i))).length-3
  have bnd (i : Fin 7) : V i<4 := Nat.lt_succ_of_le (small _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
  have digits := DiskCovering.N24.Lower.B14.LeafChart.original_digits r V rr leaf bnd (by omega) (by omega)
  change DiskCovering.N24.Lower.B14.LeafLayouts.fan (DiskCovering.N24.Lower.B14.LeafDomain.signature (DiskCovering.N24.Lower.B14.LeafDomain.fanCode r.val W rr leaf) 0) 9=leaf ∧ _ at digits
  rw [rid] at digits
  obtain ⟨leafDig,rtDig,regDig⟩ := digits
  have rootDigit : DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)=rr := rtDig
  have regularDigit (j : Fin 7) : DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (r.succAbove j).val=V j := regDig j
  have cut' : P.S (r.cast hk.symm)=s := (DiskCovering.N24.Lower.B14.LeafChart.shell_of D C hb hk F r).trans rs
  have widths (i : Fin 8) : DiskCovering.N24.Lower.B14.LeafLayouts.widthAt r.val sig i.val=span D C (P.S (i.cast hk.symm)) := by
    rw [DiskCovering.N24.Lower.B14.LeafChart.shell_of D C hb hk F i]
    change DiskCovering.N24.Lower.B14.LeafLayouts.widthAt r.val sig i.val=spanAt i
    by_cases m : i=r
    · subst i
      change DiskCovering.N24.Lower.B14.LeafLayouts.fan sig r.val + (if r.val=r.val then DiskCovering.N24.Lower.B14.LeafLayouts.fan sig 9 else 0)=span D C (sh r)
      rw [ite_eq_left rfl,rs,leafDig,rid,rootDigit]; exact root.2.symm
    · obtain ⟨j,h⟩ := Fin.exists_succAbove_eq m
      have e : i.val≠r.val := fun h=>m (Fin.ext h)
      rw [DiskCovering.N24.Lower.B14.LeafLayouts.widthAt,ite_eq_right e,Nat.add_zero,←h,regularDigit j]
      exact (data j).symm
  obtain ⟨site,named,owners,leafSite,inside⟩ := names P
  have shell (i : Fin 8) :
      site (DiskCovering.N24.Lower.B14.LeafLayouts.siteLabel (14+i.val))=C.rim.vertex (P.S (i.cast hk.symm)) := by
    rw [DiskCovering.N24.Lower.B14.LeafChart.shell_of D C hb hk F i]
    have id : DiskCovering.N24.Lower.B14.LeafLayouts.siteLabel (14+i.val)=(⟨14+i.val,by have:=i.isLt;omega⟩ : Fin 24) :=
      Fin.ext (Nat.mod_eq_of_lt (by have:=i.isLt;omega))
    rw [id]; exact named.2 i
  obtain ⟨left,split,strips⟩ := DiskCovering.N24.Lower.B14.LeafChart.original chart hk r sig a s site cut' widths
    (by rw [rid];exact rtDig) leafDig owners shell leafSite rootFs regFs no
  refine ⟨F,cut,chart,listed,?_,?_,?_⟩
  · rcases DiskCovering.N24.Lower.B14.LeafRoutes.all_profiles g listed with ⟨i,matchKey⟩ | residual
    · exact ⟨i,matchKey,DiskCovering.N24.Lower.B14.LeafRounding.pays _ (DiskCovering.N24.Lower.B14.LeafRoutes.row_checked g i),DiskCovering.N24.Lower.B14.LeafFaceCharge.actual D hR (DiskCovering.N24.Lower.B14.LeafRoutes.row_checked g i)⟩
    · have b : DiskCovering.N24.Lower.B14.LeafLayouts.fan sig r.val=rr := by rw [rid]; exact rtDig
      have ss : left<2 := by omega
      have codeSize : sig<16777216 := by
        have positive := DiskCovering.N24.Lower.B14.LeafOriginalCore.missed_bound g residual
        exact positive
      rw [rid] at split
      obtain ⟨l,page,G,S,L⟩ := DiskCovering.N24.Lower.B14.LeafLayouts.find_layout residual codeSize ss split
      apply False.elim (DiskCovering.N24.Lower.B14.LeafLayouts.refute_layout P site hR hb owners l page ?_)
      intro t mt
      rcases List.mem_append.mp mt with core | outer
      · rw [G] at core
        exact faces site named false t core
      · obtain ⟨j,js,mem⟩ := DiskCovering.N24.Lower.B14.LeafLayouts.via_strips l page outer
        rw [G,S,L] at mem
        let index : Fin 8 := ⟨j,js⟩
        have checked : t ∈ DiskCovering.N24.Lower.B14.LeafLayouts.strip r.val sig left index.val := by
          change t ∈ DiskCovering.N24.Lower.B14.LeafLayouts.strip r.val sig left j
          rw [rid]
          exact mem
        have physical : HasOriginalFace D site t := strips index t checked
        exact physical
  · have gate : left ≤ DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g) := by
      simpa only [rid] using split
    refine ⟨site,left,?_,?_,named,leafSite,owners,inside,faces site named false,?_⟩
    · change left ≤ DiskCovering.N24.Lower.B14.LeafLayouts.fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)
      exact gate
    · change DiskCovering.N24.Lower.B14.LeafBill.noEar g sig left=true
      exact DiskCovering.N24.Lower.B14.LeafBill.matched g ear listed gate
    · intro j t mem
      change t∈DiskCovering.N24.Lower.B14.LeafLayouts.strip (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left j.val at mem
      exact strips j t (rid.symm ▸ mem)
  · intro P
    obtain ⟨site,named,owner,leafId,inside⟩ := names P
    exact ⟨site,named,owner,leafId,inside,faces site named false⟩

theorem no_ear_impossible (C : CentralGeometry D) (hR : R≤comparisonRadius) (hb : D.B=14)
    (hk : C.rim.size=8) {a : Fin D.m} {s : Fin C.rim.size} (reading : NoEarReading D C hb hk a s) : False := by
  obtain ⟨F,cut,chart,key,⟨i,eq,pays,prices⟩,⟨site,left,split,matched,named,leaf,owners,inside,central,outer⟩,_⟩ := reading
  let g := F.group false
  let q := (DiskCovering.N24.Lower.B14.LeafRoutes.table g).val.get i
  let code := noEarCode D C hk a s F
  let sig := DiskCovering.N24.Lower.B14.LeafDomain.signature code 0
  have row := (DiskCovering.N24.Lower.B14.LeafRoutes.table g).property i
  have capLim := (of_decide_eq_true (Bool.and_eq_true_iff.mp row).1).2
  change q.capId≤10 at capLim
  change 16*q.fanCode+q.capId=16*code+0 at eq
  have capId : q.capId=0 := by omega
  have fanCode : q.fanCode=code := by omega
  refine DiskCovering.N24.Lower.B14.LeafBill.excludes D (DiskCovering.N24.Lower.B14.LeafChart.placementOf D C hb hk F) site hb hR g sig left
    (q.toLeaf (DiskCovering.N24.Lower.B14.LeafRoutes.terms g)) (DiskCovering.N24.Lower.B14.LeafRoutes.row_checked g i) rfl ?_ ?_ matched owners inside ?_
  · intro j
    change q.fanCode / 4^j.val % 4 = (16*code+0) / 16 / 4^j.val % 4
    simp [fanCode]
  · simp [DiskCovering.N24.Lower.B14.PackedPrice.toLeaf,capId,q]
  · intro t tm
    rcases List.mem_append.mp tm with c|o
    · exact central t c
    · obtain ⟨j,jl,mem⟩ := List.mem_flatMap.mp o
      exact outer ⟨j,List.mem_range.mp jl⟩ t mem

/-- Actual geometric information available on every single-leaf cover.
The two IIO bridge faces have separate original owners. The remaining
two or three faces incident to the exceptional site are all SOO. -/
def Profile (C : CentralGeometry D) : Prop :=
  ∃ (a : Fin D.m) (s : Fin C.rim.size) (f g : VoronoiFace D.center) (i j : Fin D.B),
    outerNonowners C={a} ∧ VoronoiAdjacent D.center a (C.rim.vertex s) ∧
    (∀ w∈interiorSites D.center,VoronoiAdjacent D.center a w → w=C.rim.vertex s) ∧
    f≠g ∧ i≠j ∧ f.val={a,C.rim.vertex s,D.boundary.owner i} ∧
    g.val={a,C.rim.vertex s,D.boundary.owner j} ∧
    (∀ q : VoronoiFace D.center,a∈q.val → q≠f → q≠g →
      ∀ w∈q.val,w≠a → w∈unitBoundaryCells D.center) ∧
    (let I:=Finset.univ.filter (fun q : VoronoiFace D.center=>a∈q.val ∧ C.rim.vertex s∉q.val)
     I.card=2 ∨ I.card=3) ∧
    (C.rim.size=8 → (deepSites D.center).card=1 → (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card=8 ∧
      ∀ v∈deepSites D.center,(neighbors D.center v).card=6) ∧
    (∀ hk : C.rim.size=8,(deepSites D.center).card=1 → DiskCovering.N24.Lower.B14.LeafOriginalCore.Completion D C hk s a) ∧
    (∀ (hb : D.B=14) (hk : C.rim.size=8),(deepSites D.center).card=1 → (∀ t,¬Ear D t) → NoEarReading D C hb hk a s) ∧
    (C.rim.size=8 → (deepSites D.center).card=1 → ∃ t,Ear D t) ∧
    (C.rim.size=8 → (∑ t,span D C t)=14) ∧
    DiskCovering.N24.Lower.B14.LeafBoundary.Lines D ∧ RegularFaces D C s ∧ RootFan D C a s ∧ OrderedLeaf D a (C.rim.vertex s) ∧
    ((star D C s).length-5 + ((neighbors D.center a).card-2)≤span D C s ∧ span D C s≤3 ∧
      ((∀ t,¬Ear D t) → span D C s=((star D C s).length-5)+((neighbors D.center a).card-2) ∧ RootFaces D C a s) ∧
      Nonempty (DiskCovering.N24.Lower.B14.LeafArc.Split D (C.rim.vertex s) a (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)) (guard D C s)
        ((star D C s).length-5) ((neighbors D.center a).card-2))) ∧
    ∀ t : Fin C.rim.size,t≠s →
      ∃ o : Fin ((star D C t).length-2) → Fin D.B,
        (∀ j,D.boundary.owner (o j)=(star D C t).vertex (midIndex D C t j)) ∧
        OrderedFan D C t o ∧ span D C t≤3

theorem profile (C : CentralGeometry D) (hR : R≤comparisonRadius) (hb : D.B=14)
    (one : (outerNonowners C).card=1) : Profile D C := by
  obtain ⟨a,eq,s,av,only⟩ := unique_attachment D hR hb C one
  have ai : a∈interiorSites D.center := (Finset.mem_sdiff.mp (show a∈outerNonowners C by rw [eq]; simp)).1
  obtain ⟨f,g,i,j,fg,ij,F,G,rest⟩ := bridge_faces D ai av only
  have root := root_fan D C hR hb (r:=s) one eq f (by rw [F]; simp) (by rw [F]; simp)
  have leaf := ordered_leaf D hR hb ai av only
  have budget := root_leaf_budget D hb C ai root leaf
  have regular := regular_fans D C hR hb one eq only
  have total (hk : C.rim.size=8) : (∑ t,span D C t)=14 := by
    apply span_sum_of_bounds D hR hb C (Or.inl hk)
    intro t
    by_cases same : t=s
    · exact same.symm ▸ budget.2.1
    · obtain ⟨_,_,_,short⟩ := regular t same
      exact short
  have complete (hk : C.rim.size=8) (hd : (deepSites D.center).card=1) :=
    DiskCovering.N24.Lower.B14.LeafOriginalCore.completion D C hR hb hk hd s a (by rw [eq]; simp)
  have noEar (hk : C.rim.size=8) (hd : (deepSites D.center).card=1) (no : ∀ t,¬Ear D t) :
      NoEarReading D C hb hk a s := by
    apply no_ear_reading D C hR hb hk hd (complete hk hd) (total hk) (leaf_degree D hR hb ai only)
      ⟨budget.2.1,(budget.2.2.1 no).1⟩ _ (budget.2.2.1 no).2 _ no
    · intro t ne
      obtain ⟨o,_,seq,short⟩ := regular t ne
      exact ⟨regular_span D hb C t seq no,short⟩
    · intro t ne p hp
      obtain ⟨o,labels,seq,_⟩ := regular t ne
      exact DiskCovering.N24.Lower.B14.NoAttachment.exact_faces_of_ordered D C hR hb t o labels seq hp
  exact ⟨a,s,f,g,i,j,eq,av,only,fg,ij,F,G,rest,fan_count D hR hb ai av only,DiskCovering.N24.Lower.B14.LeafCore.guards_and_degree D C hR hb,
    complete,(fun _=>noEar),(fun hk hd=>by
      by_contra! none
      exact no_ear_impossible D C hR hb hk (noEar hk hd none)),total,DiskCovering.N24.Lower.B14.LeafBoundary.actual D hR hb,
    (fun t ne p hp=>by
      obtain ⟨o,labels,sequence,_⟩ := regular t ne
      exact DiskCovering.N24.Lower.B14.NoAttachment.exact_faces_of_ordered D C hR hb t o labels sequence hp),
    root,leaf,budget,regular⟩

/-- The eight-shell, one-deep, one-leaf branch must contain a genuine
three-owner Voronoi ear at an original boundary index. -/
theorem has_ear {C : CentralGeometry D} (reading : Profile D C) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) : ∃ t,Ear D t := by
  obtain ⟨a,s,f,g,i,j,_,_,_,_,_,_,_,_,_,_,_,_,existsEar,_⟩ := reading
  exact existsEar hk hd

end
end DiskCovering.N24.Lower.B14.LeafGeometry
