module

public import DiskCovering.N17.Lower.Classification.ActualTable
meta import DiskCovering.N17.Lower.Classification.ActualTable
public import DiskCovering.N17.Lower.Classification.MixedWordReindex
meta import DiskCovering.N17.Lower.Classification.MixedWordReindex
public import DiskCovering.N17.Lower.Classification.MixedKernelAlignment
meta import DiskCovering.N17.Lower.Classification.MixedKernelAlignment
public import DiskCovering.N17.Lower.Classification.WeakBareCertificate
meta import DiskCovering.N17.Lower.Classification.WeakBareCertificate

@[expose] public section

/-! An arbitrary actual bare collar is represented in the complete weak
B11/B13 domain.  Every formal face carries an original Voronoi face
of the same cover.  Zero fans and repeated guards remain admissible.

The inner kernel is aligned by a cyclic cut of the complete mixed word;
the exterior boundary always keeps its positive original order.  Four
rotation classes are required for the six-site kernel.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord DiskCovering.N17.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open DiskCovering.N17.Lower.Classification.MixedWordIndex
open scoped BigOperators

namespace BareOuterIndices

theorem no_triangle_eleven : ∀ a b c : Fin 11,
    a ≠ b → b ≠ c → a ≠ c →
    (finRotate 11 a=b ∨ finRotate 11 b=a) →
    (finRotate 11 b=c ∨ finRotate 11 c=b) →
    (finRotate 11 a=c ∨ finRotate 11 c=a) → False := by native_decide

theorem no_triangle_thirteen : ∀ a b c : Fin 13,
    a ≠ b → b ≠ c → a ≠ c →
    (finRotate 13 a=b ∨ finRotate 13 b=a) →
    (finRotate 13 b=c ∨ finRotate 13 c=b) →
    (finRotate 13 a=c ∨ finRotate 13 c=a) → False := by native_decide

theorem no_triangle {n : ℕ} (hn : n=11 ∨ n=13) (a b c : Fin n)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c)
    (hab' : finRotate n a=b ∨ finRotate n b=a)
    (hbc' : finRotate n b=c ∨ finRotate n c=b)
    (hac' : finRotate n a=c ∨ finRotate n c=a) : False := by
  rcases hn with rfl | rfl
  · exact no_triangle_eleven a b c hab hbc hac hab' hbc' hac'
  · exact no_triangle_thirteen a b c hab hbc hac hab' hbc' hac'

end BareOuterIndices

noncomputable section

open scoped Classical

namespace PreparedCover
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

def OuterEdgesAreBoundary : Prop :=
  ∀ i j : Fin G.boundary.count,
    VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j) →
      G.BoundaryPair (G.boundary.owner i) (G.boundary.owner j)

theorem boundary_owner_pair_neighbors (i j : Fin G.boundary.count) (hne : i≠j)
    (h : G.BoundaryPair (G.boundary.owner i) (G.boundary.owner j)) :
    finRotate G.boundary.count i=j ∨ finRotate G.boundary.count j=i := by
  obtain ⟨k,he | he⟩ := (G.boundaryPair_iff_neighbors (G.boundary.owner_injective.ne hne)).mp h
  · have hi := G.boundary.owner_injective he.1
    have hj := G.boundary.owner_injective he.2
    subst i
    exact Or.inl (by simpa only [← G.next_eq_finRotate] using hj.symm)
  · have hj := G.boundary.owner_injective he.1
    have hi := G.boundary.owner_injective he.2
    subst j
    exact Or.inr (by simpa only [← G.next_eq_finRotate] using hi.symm)

theorem bare_face_has_inner (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) (f : G.Face) :
    ∃ v ∈ f.val, G.InnerSite v := by
  by_contra hn
  have hout (k : Fin 3) : f.labels k ∈ unitBoundaryCells G.centers := by
    by_contra hk
    exact hn ⟨f.labels k,f.labels_mem k,hk⟩
  choose owner howner using fun k : Fin 3 => (G.boundary.owner_range _).mp (hout k)
  have hinj : Function.Injective owner := by
    intro i j he
    apply f.labels.injective
    rw [← howner i,← howner j,he]
  have hadj (i j : Fin 3) (hij : i≠j) :
      finRotate G.boundary.count (owner i)=owner j ∨
        finRotate G.boundary.count (owner j)=owner i := by
    apply G.boundary_owner_pair_neighbors (owner i) (owner j) (hinj.ne hij)
    apply hBB
    rw [howner i,howner j]
    exact ⟨f.labels.injective.ne hij,f.witness,
      G.face_witness_cell f _ (f.labels_mem i),G.face_witness_cell f _ (f.labels_mem j)⟩
  exact DiskCovering.N17.Lower.Classification.BareOuterIndices.no_triangle hB (owner 0) (owner 1) (owner 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hadj 0 1 (by decide)) (hadj 1 2 (by decide)) (hadj 0 2 (by decide))

/-- With no nonboundary BB edge, the original owner ring itself is the
complete mixed outer ring. -/
def bareOuterRing (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) : G.OuterRingData where
  count := G.boundary.count
  count_ge_three := by have := G.boundary_count_ge_eleven; exact le_trans (by norm_num) this
  site := G.boundary.owner
  site_injective := G.boundary.owner_injective
  outer := G.outer_owner_not_inner
  range := by
    intro f b hb hout
    have hboundary : b∈unitBoundaryCells G.centers := by
      simpa only [InnerSite,not_not] using hout
    exact (G.boundary.owner_range b).mp hboundary
  pair_adjacent := by
    intro f i j hij hi hj
    apply G.boundary_owner_pair_neighbors i j hij
    apply hBB
    exact ⟨G.boundary.owner_injective.ne hij,f.val.witness,
      G.face_witness_cell f.val _ hi,G.face_witness_cell f.val _ hj⟩
  edge_unique := by
    intro i
    obtain ⟨f,hi,hj⟩ := G.boundary_pair_face_exists (G.adjacent_owners_ne i) (G.boundaryPair_next i)
    let mf : G.MixedFace := ⟨f,G.bare_face_has_inner hB hBB f,
      ⟨G.boundary.owner i,hi,G.outer_owner_not_inner i⟩⟩
    refine ⟨mf,⟨hi,by simpa only [← G.next_eq_finRotate] using hj⟩,?_⟩
    intro g hg
    apply Subtype.ext
    exact G.boundary_pair_face_unique (G.adjacent_owners_ne i) (G.boundaryPair_next i)
      g.val f hg.1 (by simpa only [G.next_eq_finRotate] using hg.2) hi hj

theorem outerEdgesAreBoundary_eleven (hB : G.boundary.count=11) : G.OuterEdgesAreBoundary :=
  G.outer_edge_boundary_eleven hB

end PreparedCover

namespace SupportedCycle.NormalizedMixedWord.Reindexed
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G} {R : G.OuterRingData}
  {N : S.NormalizedMixedWord R} (D : N.Reindexed)

def innerIndex (_D : N.Reindexed) (j : ℕ) : Fin S.cycle.length :=
  ⟨j % S.cycle.length,Nat.mod_lt _ (by have := S.length_ge_three; omega)⟩

def tableSite (v : ℕ) : Fin 17 :=
  if v < G.boundary.count then D.outerSite v else D.innerSite (D.innerIndex (v-G.boundary.count))

theorem tableSite_outer (v : ℕ) (hv : v<G.boundary.count) :
    D.tableSite v=D.outerSite v := by simp only [tableSite,hv,ite_true]

theorem tableSite_inner (j : Fin S.cycle.length) :
    D.tableSite (G.boundary.count+j.val)=D.innerSite j := by
  have hi : D.innerIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [tableSite,show ¬G.boundary.count+j.val<G.boundary.count by omega,
    ite_false,Nat.add_sub_cancel_left,hi]

theorem length_eq_complement (_D : N.Reindexed) : S.cycle.length=17-G.boundary.count :=
  S.length_eq_inner

def bareParameter (core : ℕ) : DiskCovering.N17.Lower.Classification.BareRoles.Parameter :=
  ⟨G.boundary.count,core,D.word.fanList⟩

theorem bareParameter_complete (hcount : R.count=G.boundary.count)
    (hB : G.boundary.count=11 ∨ G.boundary.count=13) (core : ℕ)
    (hcore : if G.boundary.count=11 then core<4 else core=0) :
    D.bareParameter core∈DiskCovering.N17.Lower.Classification.BareRoles.weakDomain := by
  apply DiskCovering.N17.Lower.Classification.BareRoles.weakDomain_complete
  · exact hB
  · exact hcore
  · exact D.word.fanList_length.trans D.length_eq_complement
  · exact D.word.fanList_sum.trans hcount

/-- The original inner faces realize the canonical kernel rows after
the same reindexing used for the mixed collar. -/
def CoreRealized (core : ℕ) : Prop :=
  ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces (D.bareParameter core),
    (∀ v∈row,v<17) ∧
    ∃ f : G.Face,∀ v∈row,D.tableSite v∈f.val

theorem strip_rows_realized (hcount : R.count=G.boundary.count) (core : ℕ) :
    ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.stripFaces (D.bareParameter core),
      (∀ v∈row,v<17) ∧ ∃ f : G.Face,∀ v∈row,D.tableSite v∈f.val := by
  intro row hrow
  simp only [DiskCovering.N17.Lower.Classification.BareRoles.stripFaces,bareParameter,List.mem_flatMap,List.mem_append] at hrow
  obtain ⟨i,hi,hrow⟩ := hrow
  have hi' : i<S.cycle.length := by
    simpa only [← D.length_eq_complement] using List.mem_range.mp hi
  let j : Fin S.cycle.length := ⟨i,hi'⟩
  have hp : (D.word.fanList.take i).sum=D.word.fanPrefix i :=
    D.word.fanList_take_sum i hi'.le
  have hf : (D.word.fanList[i]?).getD 0=D.word.fan j := D.word.fanList_get i hi'
  have hboundOuter (k : ℕ) : k%G.boundary.count<17 :=
    lt_trans (Nat.mod_lt _ G.boundary.count_pos) G.boundary_count_lt_seventeen
  have hboundInner : G.boundary.count+i<17 := by
    have hi'' := hi'
    rw [D.length_eq_complement] at hi''
    omega
  have houter (k : ℕ) : D.tableSite (k%G.boundary.count)=D.outerSite k := by
    rw [D.tableSite_outer _ (Nat.mod_lt _ G.boundary.count_pos)]
    apply congrArg R.site
    apply congrArg D.outerLabel
    apply Fin.ext
    change (k%G.boundary.count)%R.count=k%R.count
    rw [hcount,Nat.mod_mod]
  have hinner : D.tableSite (G.boundary.count+i)=D.innerSite j := D.tableSite_inner j
  rcases hrow with hbbi | hbii
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hbbi
    have hh' : h<D.word.fan j := by simpa only [hf] using List.mem_range.mp hh
    refine ⟨?_,(D.face (D.word.runIndex j h hh'.le)).val,?_⟩
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hboundOuter _
      · exact hboundOuter _
      · exact hboundInner
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rw [D.bbi_face j h hh']
      rcases hv with rfl | rfl | rfl
      · rw [houter,hp]
        exact Finset.mem_insert_self _ _
      · rw [houter,hp]
        simp only [j,Finset.mem_insert,Finset.mem_singleton,true_or,or_true]
      · rw [hinner]
        simp only [Finset.mem_insert,Finset.mem_singleton,or_true]
  · have he : row=[((D.word.fanList.take i).sum+(D.word.fanList[i]?).getD 0)%G.boundary.count,
        G.boundary.count+i,G.boundary.count+(i+1)%(17-G.boundary.count)] :=
      List.mem_singleton.mp hbii
    subst row
    have hjnext : (i+1)%(17-G.boundary.count)=(finRotate S.cycle.length j).val := by
      rw [finRotate_val]
      change (i+1)%(17-G.boundary.count) = (i+1)%S.cycle.length
      rw [D.length_eq_complement]
    have hni : G.boundary.count+(i+1)%(17-G.boundary.count)<17 := by
      have hi0 : 0<17-G.boundary.count := by have := G.boundary_count_lt_seventeen; omega
      have hn := Nat.mod_lt (i+1) hi0
      omega
    refine ⟨?_,(D.face (D.word.lastIndex j)).val,?_⟩
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hboundOuter _
      · exact hboundInner
      · exact hni
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rw [D.bii_face j]
      rcases hv with rfl | rfl | rfl
      · rw [houter,hp,hf]
        change D.outerSite (D.word.fanPrefix j.val + D.word.fanAt j.val) ∈ _
        rw [← D.word.fanPrefix_step]
        exact Finset.mem_insert_self _ _
      · rw [hinner]
        simp only [Finset.mem_insert,Finset.mem_singleton,true_or,or_true]
      · rw [hjnext,D.tableSite_inner]
        simp only [Finset.mem_insert,Finset.mem_singleton,or_true]

/-- Even zero fans and repeated guards do not repeat center labels:
only the incidences repeat.  All original inner centers remain distinct. -/
theorem tableSite_injective (hcount : R.count=G.boundary.count) :
    Function.Injective (fun v : Fin 17 => D.tableSite v.val) := by
  let o : Fin R.count → Fin 17 := fun i => R.site (D.outerLabel i)
  have hsize : R.count + S.cycle.length = 17 := by
    rw [hcount,D.length_eq_complement]
    have : G.boundary.count < 17 := G.boundary_count_lt_seventeen
    omega
  apply DiskCovering.N17.Lower.Geometry.FinitePartitionRelabel.injective_of_blocks hsize
    (fun v : Fin 17 => D.tableSite v.val) o D.innerSite
  · exact R.site_injective.comp D.outerLabel.injective
  · exact D.innerSite_injective
  · intro i j he
    have hj : G.InnerSite (D.innerSite j) := S.vertex_inner (D.innerLabel j)
    change R.site (D.outerLabel i) = D.innerSite j at he
    exact R.outer (D.outerLabel i) (he.symm ▸ hj)
  · intro i
    rw [D.tableSite_outer i.val (by simpa only [← hcount] using i.isLt)]
    change R.site (D.outerLabel (D.word.outerIndex i.val)) = _
    have hi : D.word.outerIndex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi]
  · intro j
    simpa only [hcount] using D.tableSite_inner j

/-- Assemble literal certificate rows with their actual original
Voronoi witnesses.  The only input about the kernel is row realization;
the complete mixed collar was proved above. -/
def actualTableOfCore (hcount : R.count=G.boundary.count) (core : ℕ)
    (start : Fin G.boundary.count)
    (houter : ∀ i : Fin G.boundary.count,
      D.tableSite i.val=G.boundary.owner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner start i.val))
    (hcore : D.CoreRealized core) : G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces (D.bareParameter core)) := by
  have hrows : ∀ row∈DiskCovering.N17.Lower.Classification.BareRoles.faces (D.bareParameter core),
      (∀ v∈row,v<17) ∧ ∃ f : G.Face,∀ v∈row,D.tableSite v∈f.val := by
    intro row hr
    rcases List.mem_append.mp hr with hm | hc
    · exact D.strip_rows_realized hcount core row hm
    · exact hcore row hc
  have hrow (h : Fin (DiskCovering.N17.Lower.Classification.BareRoles.faces (D.bareParameter core)).length) :=
    hrows _ (List.getElem_mem h.isLt)
  exact {
    site := fun i => D.tableSite i.val
    site_injective := D.tableSite_injective hcount
    start := start
    outer_site := houter
    face := fun h => Classical.choose (hrow h).2
    face_members := by
      intro h v hv
      exact ⟨(hrow h).1 v hv,Classical.choose_spec (hrow h).2 v hv⟩ }

end SupportedCycle.NormalizedMixedWord.Reindexed

namespace SupportedCycle.NormalizedMixedWord
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G}
  (hB : G.boundary.count=11 ∨ G.boundary.count=13) (hBB : G.OuterEdgesAreBoundary)
  (N : S.NormalizedMixedWord (G.bareOuterRing hB hBB))
  (D : N.Reindexed)

def bareStart : Fin G.boundary.count :=
  D.outerLabel ⟨0,G.boundary.count_pos⟩

theorem bare_outer_binding (i : Fin G.boundary.count) :
    D.tableSite i.val=G.boundary.owner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner (bareStart hB hBB N D) i.val) := by
  rw [D.tableSite_outer i.val i.isLt]
  change G.boundary.owner (D.outerLabel (D.word.outerIndex i.val))=_
  apply congrArg G.boundary.owner
  have hi : D.word.outerIndex i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hi]
  apply Fin.ext
  exact commuting_val G.boundary.count_pos D.outerLabel D.outerLabel_forward i

def bareActualTable (core : ℕ) (hcore : D.CoreRealized core) :
    G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces (D.bareParameter core)) :=
  D.actualTableOfCore rfl core (bareStart hB hBB N D)
    (bare_outer_binding hB hBB N D) hcore

/-- Alignment of the complete actual III kernel, including the chiral
fourth hexagonal rotation class.  Its pivot is applied to the entire
actual collar through `atInnerPivot`. -/
theorem bare_kernel_alignment :
    ∃ core : ℕ,∃ pivot : Fin S.cycle.length,
      (if G.boundary.count=11 then core<4 else core=0) ∧
        (N.atInnerPivot pivot).CoreRealized core := by
  rcases hB with hEleven | hThirteen
  · have hi : S.cycle.length=6 := by
      have h := S.length_eq_inner
      change S.cycle.length=17-G.boundary.count at h
      simpa only [hEleven] using h
    obtain ⟨core,pivot,hfaces⟩ := N.hexagonal_kernel_aligned hi
    let D := N.atInnerPivot pivot
    refine ⟨core.val,pivot,?_,?_⟩
    · simp [hEleven]
    · intro row hrow
      have hrow' : row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨11,core.val,[]⟩ := by
        simpa only [Reindexed.bareParameter,DiskCovering.N17.Lower.Classification.BareRoles.coreFaces,hEleven] using hrow
      have hb := DiskCovering.N17.Lower.Classification.KernelWordIndices.six_core_bounds core row hrow'
      obtain ⟨f,hf⟩ := hfaces row hrow'
      refine ⟨fun v hv => (hb v hv).2,f,?_⟩
      intro v hv
      have hpoint : D.tableSite v=D.innerSite
          ((finCongr hi).symm ⟨(v-11)%6,Nat.mod_lt _ (by norm_num)⟩) := by
        have hvb := (hb v hv).1
        rw [Reindexed.tableSite,ite_eq_right (by rw [hEleven]; omega)]
        apply congrArg D.innerSite
        apply Fin.ext
        change (v-G.boundary.count)%S.cycle.length=(v-11)%6
        rw [hEleven,hi]
      rw [hf]
      exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,hpoint.symm⟩
  · have hi : S.cycle.length=4 := by
      have h := S.length_eq_inner
      change S.cycle.length=17-G.boundary.count at h
      simpa only [hThirteen] using h
    obtain ⟨pivot,hfaces⟩ := N.quadrilateral_kernel_aligned hi
    let D := N.atInnerPivot pivot
    refine ⟨0,pivot,by simp [hThirteen],?_⟩
    intro row hrow
    have hrow' : row∈DiskCovering.N17.Lower.Classification.BareRoles.coreFaces ⟨13,0,[]⟩ := by
      simpa only [Reindexed.bareParameter,DiskCovering.N17.Lower.Classification.BareRoles.coreFaces,hThirteen] using hrow
    have hb := DiskCovering.N17.Lower.Classification.KernelWordIndices.four_core_bounds row hrow'
    obtain ⟨k,hk⟩ := DiskCovering.N17.Lower.Classification.KernelWordIndices.four_rows row hrow'
    obtain ⟨f,hf⟩ := hfaces k
    refine ⟨fun v hv => (hb v hv).2,f,?_⟩
    intro v hv
    have hm : v∈row.toFinset := List.mem_toFinset.mpr hv
    rw [hk] at hm
    obtain ⟨i,hi',he⟩ := Finset.mem_image.mp hm
    have hpoint : D.tableSite v=D.innerSite ((finCongr hi).symm i) := by
      rw [← he]
      simpa only [hThirteen, finCongr_symm_apply_coe] using D.tableSite_inner ((finCongr hi).symm i)
    rw [hf]
    exact Finset.mem_image.mpr ⟨i,hi',hpoint.symm⟩

end SupportedCycle.NormalizedMixedWord

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- Complete geometric entry into the weak B11/B13 finite domain.
The radius, all sites, and every row witness belong to the original
arbitrary prepared cover.  The only structural input is absence of a
nonboundary BB edge, proved separately for the two boundary counts. -/
theorem actual_bare_table (S : SupportedCycle G)
    (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) :
    ∃ p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter,p.b=G.boundary.count ∧ p∈DiskCovering.N17.Lower.Classification.BareRoles.weakDomain ∧
      Nonempty (G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces p)) := by
  let N := S.normalizedMixedWord (G.bareOuterRing hB hBB)
  obtain ⟨core,pivot,hcore,hfaces⟩ :=
    SupportedCycle.NormalizedMixedWord.bare_kernel_alignment hB hBB N
  let D := N.atInnerPivot pivot
  refine ⟨D.bareParameter core,rfl,D.bareParameter_complete rfl hB core hcore,?_⟩
  exact ⟨SupportedCycle.NormalizedMixedWord.bareActualTable hB hBB N D core hfaces⟩

theorem actual_bare_table_eleven (S : SupportedCycle G) (hB : G.boundary.count=11) :
    ∃ p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter,p.b=G.boundary.count ∧ p∈DiskCovering.N17.Lower.Classification.BareRoles.weakDomain ∧
      Nonempty (G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces p)) :=
  G.actual_bare_table S (Or.inl hB) (G.outerEdgesAreBoundary_eleven hB)

end PreparedCover

end
end DiskCovering.N17.Lower.Classification
