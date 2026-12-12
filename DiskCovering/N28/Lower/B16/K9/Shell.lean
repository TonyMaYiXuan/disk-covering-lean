module

public import DiskCovering.N28.Lower.B16.DeepCount
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K9.NineShell
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral Geometry.FiniteComplex.FiniteDirectedCycles Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

theorem rim_step {n : ℕ} {d : Fin n → Point} {Q : Finset (Fin n)}
    (D : Geometry.CentralPatch.CentralPatchBoundary.Data d Q) {i j : Fin D.size} (hn : i≠j)
    (h : {D.vertex i,D.vertex j}∈boundaryPairs d Q) :
    j=finRotate D.size i ∨ i=finRotate D.size j := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  rw [D.rim_complete] at hp
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hp
  subst p
  have hi : D.vertex i ∈ ({D.vertex k,D.vertex (finRotate D.size k)}:Finset (Fin n)) := by rw [he]; simp
  have hj : D.vertex j ∈ ({D.vertex k,D.vertex (finRotate D.size k)}:Finset (Fin n)) := by rw [he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,D.vertex.injective.eq_iff] at hi hj
  rcases hi with h|h <;> rcases hj with h'|h' <;> simp_all

private theorem triangle_free {n : ℕ} (hn : 4≤n) (i j : Fin n) (h : i≠j)
    (h' : finRotate n i≠j) :
    ¬ ((j=finRotate n i ∨ i=finRotate n j) ∧
       (j=finRotate n (finRotate n i) ∨ finRotate n i=finRotate n j)) := by
  rintro ⟨hi,hj⟩
  have hi' : i=finRotate n j := hi.resolve_left h'.symm
  have hj' : j=finRotate n (finRotate n i) := hj.resolve_right (fun he => h ((finRotate n).injective he))
  have hi'' := congrArg Fin.val hi'
  have hj'' := congrArg Fin.val hj'
  rw [finRotate_val] at hi''
  simp only [finRotate_val] at hj''
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i.val+1<n
  · rw [Nat.mod_eq_of_lt h1] at hj''
    by_cases h2 : i.val+1+1<n
    · rw [Nat.mod_eq_of_lt h2] at hj''
      by_cases h3 : j.val+1<n
      · rw [Nat.mod_eq_of_lt h3] at hi''; omega
      · rw [show j.val+1=n by omega,Nat.mod_self] at hi''; omega
    · rw [show i.val+1+1=n by omega,Nat.mod_self] at hj''
      rw [Nat.mod_eq_of_lt (by omega : j.val+1<n)] at hi''; omega
  · rw [show i.val+1=n by omega,Nat.mod_self] at hj''
    rw [Nat.mod_eq_of_lt (by omega : 0+1<n)] at hj''
    rw [Nat.mod_eq_of_lt (by omega : j.val+1<n)] at hi''; omega

variable {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

private theorem inner
    (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) (i : Fin A.rim.size) :
    ∃ z∈deepSites d,(A.rim.insideFace i).val={A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i),z} := by
  let f := A.rim.insideFace i
  let r := finRotate A.rim.size
  obtain ⟨z,hz,ha,hb,hab,hbz,haz,_⟩ := directed_edge_owners A.diagram.normalized f (A.rim.inside_edge i)
  refine ⟨z,?_,face_vertices_of_three A.diagram.normalized f hab haz hbz ha hb hz⟩
  have hzQ := A.rim.inside_subset i hz
  apply Finset.mem_sdiff.mpr
  refine ⟨originalBlock_subset A.root hzQ,?_⟩
  intro hs
  have hzV : z∈Finset.univ.image A.rim.vertex := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨hzQ,hs⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hzV
  subst z
  have step {a b : Fin A.rim.size} (ha : A.rim.vertex a∈f.val) (hb : A.rim.vertex b∈f.val)
      (he : A.rim.vertex a≠A.rim.vertex b) : b=r a ∨ a=r b := by
    apply rim_step A.rim (fun h => he (congrArg A.rim.vertex h))
    apply (DiskCovering.N28.Lower.B16.DeepCount.nine_edges A hd h9 h3).2
    · exact face_pair_mem_edges (Finset.mem_filter.mpr ⟨f.prop,A.rim.inside_subset i⟩)
        _ (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩) (by simp [he])
    · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp (A.rim.vertex_mem a)).2,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (A.rim.vertex_mem b)).2⟩
  exact triangle_free (by omega) i j (fun h => haz (congrArg A.rim.vertex h))
    (fun h => hbz (congrArg A.rim.vertex h)) ⟨step ha hz haz,step hb hz hbz⟩

private def ends {n : ℕ} (T : Finset (Fin n)) := T ∪ T.image (finRotate n)

private theorem has_exit {n : ℕ} {T : Finset (Fin n)} (hn : T.Nonempty) (hproper : T.card<n) :
    ∃ t∈T,finRotate n t∉T := by
  by_contra! h
  obtain ⟨a,ha⟩ := hn
  have H := rotate_predicate_complete (fun i => i∈T) h a ha
  have eq : T=Finset.univ := Finset.eq_univ_of_forall H
  simp [eq] at hproper

private theorem fiber_le {n : ℕ} (hn : n=9) (T : Finset (Fin n)) (h : (ends T).card≤4) : T.card≤3 := by
  by_contra! hh
  have hsub : T⊆ends T := Finset.subset_union_left
  have hT := Finset.card_le_card hsub
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨t,ht,hout⟩ := has_exit (Finset.card_pos.mp (by omega)) (by omega : T.card<n)
  apply hout
  rw [heq]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)

private theorem consecutive {n : ℕ} (hn : n=9) (T : Finset (Fin n))
    (hc : T.card=3) (he : (ends T).card≤4) :
    ∃ a, T={a,finRotate n a,finRotate n (finRotate n a)} := by
  let r := finRotate n
  obtain ⟨t,ht,hout⟩ := has_exit (Finset.card_pos.mp (by omega)) (by omega : T.card<n)
  have har : insert (r t) T = ends T := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),Finset.subset_union_left⟩
    · rw [Finset.card_insert_of_notMem hout,hc]; exact he
  have step {v} (hv : v∈T) (hne : v≠t) : r v∈T := by
    have h : r v∈ends T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    rw [←har] at h
    exact (Finset.mem_insert.mp h).resolve_left (fun hh => hne (r.injective hh))
  have h2 : (T.erase t).card=2 := by rw [Finset.card_erase_of_mem ht,hc]
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp h2
  have hull : T={t,x,y} := by rw [←hset,Finset.insert_erase ht]
  have hx := Finset.mem_erase.mp (show x∈T.erase t by simp [hset])
  have hy := Finset.mem_erase.mp (show y∈T.erase t by simp [hset])
  have nx {v : Fin n} : r v≠v := by
    intro h; have q := congrArg Fin.val h
    change (finRotate n v).val=v.val at q
    simp only [finRotate_val,hn] at q
    omega
  have n2 {v : Fin n} : r (r v)≠v := by
    intro h; have q := congrArg Fin.val h
    change (finRotate n (finRotate n v)).val=v.val at q
    simp only [finRotate_val,hn] at q
    omega
  have X : r x=t ∨ r x=y := by
    have hh := step hx.2 hx.1
    rw [hull] at hh
    simpa [nx] using hh
  have Y : r y=t ∨ r y=x := by
    have hh := step hy.2 hy.1
    rw [hull] at hh
    simpa [nx] using hh
  rcases X with X|X <;> rcases Y with Y|Y
  · exact (hxy (r.injective (X.trans Y.symm))).elim
  · exact ⟨y,by rw [Y,X,hull]; ext z; simp [or_comm,or_left_comm]⟩
  · exact ⟨x,by rw [X,Y,hull]; ext z; simp [or_comm,or_left_comm]⟩
  · exact (n2 (v:=x) (by rw [X,Y])).elim

/-- The third sites of the original nine inside rim faces form three runs
of length three. The start of each run is obtained on the input circle. -/
theorem three_runs (hp : PrivateWitnesses d σ)
    (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    ∃ y : Fin A.rim.size → Fin n,
      (∀ i,y i∈deepSites d ∧ (A.rim.insideFace i).val={A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i),y i}) ∧
      ∀ z∈deepSites d,∃ a, Finset.univ.filter (fun i => y i=z)=
        {a,finRotate A.rim.size a,finRotate A.rim.size (finRotate A.rim.size a)} := by
  choose y hy hf using inner A hd h9 h3
  let T (z : Fin n) := Finset.univ.filter fun i => y i=z
  have h4 {z} (hz : z∈deepSites d) : (ends (T z)).card≤4 := by
    let Ns := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z ∩ shellSites d
    have mem (i : Fin A.rim.size) (j : Fin A.rim.size) (he : i∈T z)
        (hj : j=i ∨ j=finRotate A.rim.size i) : A.rim.vertex j∈Ns := by
      have hi := (Finset.mem_filter.mp he).2
      have hs := (Finset.mem_inter.mp (A.rim.vertex_mem j)).2
      have hzS := (Finset.mem_sdiff.mp hz).2
      let f := A.rim.insideFace i
      have hz' : z∈f.val := by rw [hf i,hi]; simp
      have hv : A.rim.vertex j∈f.val := by rw [hf i]; rcases hj with rfl|rfl <;> simp
      exact Finset.mem_inter.mpr ⟨Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr ⟨fun e => hzS (e.symm ▸ hs),
        f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ hz',f.witness_mem A.diagram.normalized.no_three_collinear _ hv⟩,hs⟩
    have hsub : (ends (T z)).image A.rim.vertex⊆Ns := by
      rintro _ hm
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
      rcases Finset.mem_union.mp hi with h|h
      · exact mem i i h (Or.inl rfl)
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact mem j _ hj (Or.inr rfl)
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ A.rim.vertex.injective] at hh
    exact hh.trans ((DiskCovering.N28.Lower.B16.DeepCount.nine_core_of_degree A hp hd h9 h3).1 z hz).2.le
  have hle (z) (hz : z∈deepSites d) := fiber_le h9 (T z) (h4 hz)
  have hsum : (∑ z∈deepSites d,(T z).card)=9 := by
    simp only [T,Finset.card_filter]
    rw [Finset.sum_comm]
    simp [hy,h9]
  refine ⟨y,fun i => ⟨hy i,hf i⟩,?_⟩
  intro z hz
  refine consecutive h9 (T z) ?_ (h4 hz)
  by_contra h
  have small := hle z hz
  have hs := Finset.sum_lt_sum hle ⟨z,hz,show (T z).card<3 by omega⟩
  simp only [Finset.sum_const,nsmul_eq_mul,h3,hsum] at hs
  omega

/-- Lower degree contribution of the two real shell edges and all real deep
neighbors of this shell site. The exterior path at this site contains exactly
two endpoints in the block. -/
def baseAdvance (i : Fin A.rim.size) :=
  3-((deepSites d).filter fun z => VoronoiAdjacent d z (A.rim.vertex i)).card

theorem advance_lower
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) (i : Fin A.rim.size) :
    baseAdvance A i≤A.advance i := by
  let v := A.rim.vertex i
  let P := A.star i
  let N := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d v
  let D := (deepSites d).filter fun z => VoronoiAdjacent d z v
  let X := Finset.univ.image P.vertex
  have hvQ := (Finset.mem_inter.mp (A.rim.vertex_mem i)).1
  have hvS := (Finset.mem_inter.mp (A.rim.vertex_mem i)).2
  have hvI := mem_interiorSites.mp (originalBlock_subset A.root hvQ)
  have hdeep (z : Fin n) (hz : z∈deepSites d) :=
    hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  have hsub : N⊆X∪D := by
    intro z hz
    have hA := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hz
    obtain ⟨f,hv,hz'⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face A.diagram.normalized hvI hz
    by_cases hi : f.val⊆originalBlock A.root
    · by_cases hs : z∈shellSites d
      · have hj : z∈Finset.univ.image A.rim.vertex := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨hi hz',hs⟩
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hj
        subst z
        have hedge : {v,A.rim.vertex j}∈edges d (originalBlock A.root) :=
          face_pair_mem_edges (Finset.mem_filter.mpr ⟨f.prop,hi⟩) _
            (Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hz'⟩) (by simp [hA.1])
        have hr := (DiskCovering.N28.Lower.B16.DeepCount.nine_edges A hdeep h9 h3).2 _ hedge
          (Finset.insert_subset_iff.mpr ⟨hvS,Finset.singleton_subset_iff.mpr hs⟩)
        rcases rim_step A.rim (fun h => hA.1 (congrArg A.rim.vertex h)) hr with hj|hj
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,P.last_eq.trans (congrArg A.rim.vertex hj.symm)⟩)
        · have hprev : Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i=j := by rw [hj]; exact (finRotate _).symm_apply_apply j
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,P.first_eq.trans (congrArg A.rim.vertex hprev)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root (hi hz'),hs⟩,by
            obtain ⟨hn,p,hv,hz⟩ := hA
            exact ⟨hn.symm,p,hz,hv⟩⟩)
    · obtain ⟨k,hk⟩ := P.face_complete f hi hv
      have hf := P.face_vertices k
      rw [hk] at hf
      rw [hf] at hz'
      rcases Finset.mem_insert.mp hz' with hzv|hz'
      · exact (hA.1 hzv.symm).elim
      · rcases Finset.mem_insert.mp hz' with h|h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h.symm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(Finset.mem_singleton.mp h).symm⟩)
  have hs := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdeg := hd v hvI
  change 6≤N.card at hdeg
  have hX : X.card=P.length := by simp [X,Finset.card_image_of_injective _ P.vertex.injective]
  rw [hX] at hs
  change 3-D.card≤P.length-3
  omega

/-- Nine shell vertices and three deep sites account for fifteen advances.
The rest of the outer face budget counts excess advances and pure owner
faces on the actual diagram. -/
theorem advance_excess (hfull : originalBlock A.root=interiorSites d) (hp : PrivateWitnesses d σ)
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    (∑ i,baseAdvance A i)=15 ∧
      (∑ i, (A.advance i-baseAdvance A i))+Fintype.card (OwnerFace d)+15=C.count := by
  have hdeep (z : Fin n) (hz : z∈deepSites d) :=
    hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  have hS : Finset.univ.image A.rim.vertex=shellSites d := by
    have hsub : shellSites d ⊆ interiorSites d := Finset.filter_subset _ _
    rw [A.rim.vertex_image,hfull,Finset.inter_eq_right.mpr hsub]
  let D (i : Fin A.rim.size) := (deepSites d).filter fun z => VoronoiAdjacent d z (A.rim.vertex i)
  have fan (z) (hz : z∈deepSites d) :
      (∑ i : Fin A.rim.size,if VoronoiAdjacent d z (A.rim.vertex i) then 1 else 0 : ℕ)=4 := by
    have e : (shellSites d).filter (VoronoiAdjacent d z)=Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z∩shellSites d := by
      ext y; simp only [Finset.mem_filter,Finset.mem_inter,Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]; tauto
    calc
      _ = ∑ v∈Finset.univ.image A.rim.vertex,if VoronoiAdjacent d z v then 1 else 0 := by rw [Finset.sum_image A.rim.vertex.injective.injOn]
      _ = 4 := by rw [hS,←Finset.card_filter,e]; exact ((DiskCovering.N28.Lower.B16.DeepCount.nine_core_of_degree A hp hdeep h9 h3).1 z hz).2
  have sumD : (∑ i,(D i).card)=12 := by
    simp only [D,Finset.card_filter]
    rw [Finset.sum_comm,Finset.sum_congr rfl fan]
    simp [h3]
  have rel (i : Fin A.rim.size) : baseAdvance A i+(D i).card=3 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun z => VoronoiAdjacent d z (A.rim.vertex i)) (deepSites d))
    change (D i).card≤_ at h
    change 3-(D i).card+(D i).card=3
    omega
  have sumBase : (∑ i,baseAdvance A i)=15 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => rel i)
    rw [Finset.sum_add_distrib,sumD] at hh
    norm_num [nsmul_eq_mul,h9] at hh
    omega
  have hrest (i : Fin A.rim.size) : (A.advance i-baseAdvance A i)+baseAdvance A i=A.advance i :=
    Nat.sub_add_cancel (advance_lower A hd h9 h3 i)
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hrest i)
  rw [Finset.sum_add_distrib,sumBase] at hsum
  have H := A.advance_sum hfull
  have hsum' : (∑ i, (A.advance i - baseAdvance A i)) + 15 = (∑ i, A.advance i) := hsum
  rw [← hsum'] at H
  exact ⟨sumBase,by omega⟩

end
end DiskCovering.N28.Lower.B16.K9.NineShell

namespace DiskCovering.N28.Lower.B16.K9.DeepCount
open DiskCovering.N28.Lower.B16.DeepCount (nine_core_of_degree nine_edges)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

structure Shape {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C) : Prop where
  deep_edges : A.rim.size=9 → (deepSites d).card=3 →
    (∀ a∈deepSites d,∀ b∈deepSites d,a≠b → VoronoiAdjacent d a b) ∧
    (∀ e∈edges d (originalBlock A.root),e⊆shellSites d → e∈boundaryPairs d (originalBlock A.root))
  nine : A.rim.size=9 → (deepSites d).card=3 →
    (∀ z∈deepSites d,(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=6 ∧
      ((Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z)∩shellSites d).card=4) ∧
    (∃ f : VoronoiFace d,f.val=deepSites d ∧
      ∀ a∈deepSites d,∀ b∈deepSites d,a≠b →
      ∃ s∈shellSites d,∃ g : VoronoiFace d,g≠f ∧ g.val={a,b,s})
  advance : originalBlock A.root=interiorSites d → A.rim.size=9 → (deepSites d).card=3 →
    (∑ i,DiskCovering.N28.Lower.B16.K9.NineShell.baseAdvance A i)=15 ∧
      (∑ i, (A.advance i-DiskCovering.N28.Lower.B16.K9.NineShell.baseAdvance A i))+Fintype.card (OwnerFace d)+15=C.count
  runs : A.rim.size=9 → (deepSites d).card=3 →
    ∃ y : Fin A.rim.size → Fin n,
      (∀ i,y i∈deepSites d ∧ (A.rim.insideFace i).val={A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i),y i}) ∧
      ∀ z∈deepSites d,∃ a, Finset.univ.filter (fun i => y i=z)=
        {a,finRotate A.rim.size a,finRotate A.rim.size (finRotate A.rim.size a)}

theorem shape_of_degree {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (hp : PrivateWitnesses d σ)
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) : Shape A :=
  let hdeep (z : Fin n) (hz : z∈deepSites d) :=
    hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  ⟨nine_edges A hdeep,nine_core_of_degree A hp hdeep,
    fun hfull => DiskCovering.N28.Lower.B16.K9.NineShell.advance_excess A hfull hp hd,DiskCovering.N28.Lower.B16.K9.NineShell.three_runs A hp hdeep⟩

end DiskCovering.N28.Lower.B16.K9.DeepCount
