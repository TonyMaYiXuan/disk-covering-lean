module

public import DiskCovering.N29.Lower.B15.K11.CensusLabels
public import DiskCovering.N29.Lower.B15.K11.CensusModel
public import DiskCovering.N29.Lower.B15.K11.MarkedPatch
public import DiskCovering.N29.Lower.B15.K12.SharpExit
meta import DiskCovering.N29.Lower.B15.K11.CensusLabels
meta import DiskCovering.N29.Lower.B15.K11.CensusModel
meta import DiskCovering.N29.Lower.B15.K12.SharpExit
meta import DiskCovering.N29.Lower.B15.K11.MarkedPatch

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Eleven (no_four_or_five_chord)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

private theorem sub_image {m n : ℕ} (e : Fin m↪Fin n) (a b : Finset (Fin m)) : a.map e⊆b.map e ↔ a⊆b := by
  constructor
  · intro h i m;exact Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨i,m,rfl⟩)) |>.elim (fun j ⟨m,h⟩=>e.injective h ▸ m)
  · intro h j m;obtain ⟨i,a,rfl⟩:=Finset.mem_map.mp m;exact Finset.mem_map.mpr ⟨_,h a,rfl⟩
private theorem injective_map {m n : ℕ} (e : Fin m↪Fin n) : Function.Injective (fun t : Finset (Fin m)=>t.map e) := by
  intro a b h
  exact Finset.Subset.antisymm ((sub_image e a b).mp h.le) ((sub_image e b a).mp h.ge)

theorem edge_count (L : Labels D Q P) (e : Face) :
    atEdge L.faces e=((onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f)).card := by
  have matching : (L.faces.filter (fun f=>e⊆f)).image (fun f=>f.map L.core)=
      (onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f) := by
    rw [←L.real.1]
    ext f
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨inF,sub⟩,rfl⟩;exact ⟨⟨a,inF,rfl⟩,(sub_image L.core _ _).mpr sub⟩
    · rintro ⟨⟨a,inF,rfl⟩,sub⟩;exact ⟨a,⟨inF,(sub_image L.core _ _).mp sub⟩,rfl⟩
  simpa only [atEdge,Finset.card_image_of_injective _ (injective_map L.core)] using congrArg Finset.card matching

theorem rim_image (L : Labels D Q P) (sz : P.size=11) :
    Catalog.boundary.image (fun e=>e.map L.core)=cyclicEdges P.vertices := by
  have small (i : Fin P.size) : L.core (shellSite (finCongr sz i))=P.vertices i := L.shell_at i
  have rotate {m : ℕ} (s : m=11) (i : Fin m) : finCongr s (finRotate m i)=finRotate 11 (finCongr s i) := by subst m;rfl
  have mapped (j : Fin P.size) :
      ({shellSite (finCongr sz j),shellSite (finRotate 11 (finCongr sz j))}:Face).map L.core =
      {P.vertices j,P.vertices (finRotate P.size j)} := by
    simp only [Finset.map_insert,Finset.map_singleton,←rotate,small]
  rw [Catalog.boundary,Finset.image_image]
  ext f;simp only [cyclicEdges,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;let j:=finCongr sz.symm i;refine ⟨j,?_⟩
    have id : finCongr sz j=i := by simp [j]
    change {P.vertices j,P.vertices (finRotate P.size j)} =
      ({shellSite i,shellSite (finRotate 11 i)}:Face).map L.core
    rw [←id,mapped]
  · rintro ⟨j,rfl⟩
    exact ⟨finCongr sz j,mapped j⟩

theorem rim_iff (L : Labels D Q P) (sz : P.size=11) (e : Face) :
    e.map L.core∈cyclicEdges P.vertices ↔ e∈Catalog.boundary := by
  rw [←rim_image L sz]
  constructor
  · intro m;obtain ⟨a,h,eq⟩:=Finset.mem_image.mp m
    exact (injective_map L.core eq) ▸ h
  · exact Finset.mem_image_of_mem _

theorem original_incidence (L : Labels D Q P) (sz : P.size=11) {e : Face} (m : e∈L.edges) :
    atEdge L.faces e=quota e := by
  have src : e.map L.core∈onBlock (diskEdges D.labels.1) Q := by
    rw [←L.real.2]
    exact Finset.mem_image_of_mem (fun f=>f.map L.core) m
  rw [edge_count,P.incidence _ src,quota]
  simp only [rim_iff L sz e]

theorem true_skeleton (L : Labels D Q P) (sz : P.size=11) : Catalog.skeleton L.faces=L.edges := by
  ext e
  constructor
  · intro h;obtain ⟨f,m,sub⟩:=Finset.mem_biUnion.mp h
    obtain ⟨s,two⟩:=Finset.mem_powersetCard.mp sub
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨f.map L.core,(Finset.mem_filter.mp m).2,?_⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨(sub_image L.core e f).mpr s,by simpa using two⟩
  · intro m
    have cnt:=original_incidence L sz m
    have pos : 0<atEdge L.faces e := by rw [cnt,quota];split <;> decide
    obtain ⟨f,h⟩:=Finset.card_pos.mp pos
    obtain ⟨src,sub⟩:=Finset.mem_filter.mp h
    have raw:=(Finset.mem_filter.mp m).2
    obtain ⟨z,_,b⟩:=Finset.mem_biUnion.mp raw
    have two := (Finset.mem_powersetCard.mp b).2
    exact Finset.mem_biUnion.mpr ⟨f,src,Finset.mem_powersetCard.mpr ⟨sub,by simpa using two⟩⟩

theorem rim_present (L : Labels D Q P) (sz : P.size=11) : Catalog.boundary⊆L.edges := by
  intro e m
  have raw:=(rim_iff L sz e).mpr m
  obtain ⟨j,_,bound⟩:=Finset.mem_image.mp raw
  have diff : P.vertices j≠P.vertices (finRotate P.size j) := by
    apply P.vertices.injective.ne
    have z {b : ℕ} (s : b=11) (i : Fin b) : i≠finRotate b i := by subst b;fin_cases i <;> decide
    exact z sz j
  have source:=adjacent_of_face (P.outside j) diff (by simp) (by simp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←bound];exact mem_neighbors.mp source⟩

theorem counts (L : Labels D Q P) (sz : P.size=11) (q : Q.card=14) :
    L.faces.card=15 ∧ L.edges.card=28 := by
  obtain ⟨f,e⟩:=L.real
  have a:=congrArg Finset.card f
  have b:=congrArg Finset.card e
  rw [Finset.card_image_of_injective _ (Finset.map_injective L.core)] at a b
  have ff:=P.face_count
  have ee:=P.edge_count
  omega

theorem actual_flag (L : Labels D Q P) : Flag L.faces L.edges := by
  intro i j k a b c
  have link {i j : Site} (e : ({i,j}:Face)∈L.edges) : L.core j∈neighbors D.labels.1 (L.core i) :=
    mem_neighbors.mpr (by simpa using (Finset.mem_filter.mp e).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using original_three D (link a) (link b) (link c)⟩

theorem degree_bounds (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=11) (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) {x : Fin n}
    (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) :
    5≤((onBlock D.labels.1 Q).filter (fun f=>x∈f)).card ∧
      ((onBlock D.labels.1 Q).filter (fun f=>x∈f)).card≤8 := by
  have all : Q∪positiveOwners d=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have df:=(block_degree D A all deep).2
  have per : D.labels.1.filter (fun f=>x∈f)=(onBlock D.labels.1 Q).filter (fun f=>x∈f) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun f h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
    · rw [(original_degree D no).2,df]
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have demand:=central T pos
  rw [congrArg DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.required size] at demand
  have angles:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x no
  rw [per] at angles
  have min:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.physical_sites P A M cap hn hb hq central x deep
  constructor
  · rw [df]
    exact min.2.1 size
  · apply deep_faces_le_eight (onBlock D.labels.1 Q) P.inside x (pay T) (fun i=>pay T (outerFace P i))
      (fun f=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x) (by have h:=P.face_count;omega) (by simp [size]) P.inside_mem
      (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.eleven_demand.trans demand) angles
    · intro f hf xf
      obtain ⟨real,sub⟩:=Finset.mem_filter.mp hf
      have dis : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr (fun y h=>Finset.disjoint_left.mp A.nonowners (sub h))
      have eq : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f:=by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
      obtain ⟨dom,bound⟩:=DiskCovering.N29.Lower.Classification.OriginalArea.corner_cap (D:=D) T pos M cap real xf
      refine ⟨dom,?_⟩
      rw [eq]
      rw [Real.sin_two_mul] at bound
      nlinarith only [bound]
    · intro f hf xf
      exact K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.one_slot P (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.ordinaryCycle (Or.inr (Or.inl size))) (Finset.mem_filter.mp hf).1 deep xf
    · intro i _
      have h:=DiskCovering.N29.Lower.Classification.AnnularPrice.one_price T pos M cap (by norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.clusterRate]) DiskCovering.N29.Lower.B15.Classification.AnnularPrice.cluster_single
        (f:=outerFace P i) (P.outside i) (s:=P.supporter i) (by simp [outerFace]) (P.genuine_owner i)
      norm_num [pay,DiskCovering.N29.Lower.Classification.AnnularPrice.clusterSingle] at h ⊢
      exact h
    · intro f hf _
      simpa only [slots,DiskCovering.N29.Lower.Classification.AnnularPrice.clusterUnit,Rat.cast_div,Rat.cast_ofNat] using
        cluster_cost P A M cap T pos (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.ordinaryCycle (Or.inr (Or.inl size))) f hf

theorem required_original (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : Labels D Q P)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15) (hq : Q.card=14) (size : P.size=11)
    (oriented : Oriented P) (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) : required L.faces := by
  have bound:=no_four_or_five_chord D P M W cap hb size oriented.winding
  have absence : ∀ i j : Site,i≠j→admissiblePair i j=false→
      ∃ (x : Fin 11) (t : Fin 6), (t.val=4 ∨ t.val=5) ∧
      ({i,j}:Face)={shellSite x,shellSite (((finRotate 11 : Fin 11→Fin 11)^[t.val]) x)} := by native_decide
  have walk {m : ℕ} (sz : m=11) (x : Fin 11) (t : ℕ) : finCongr sz.symm (((finRotate 11 : Fin 11→Fin 11)^[t]) x)=
      ((finRotate m : Fin m→Fin m)^[t]) (finCongr sz.symm x) := by
    subst m
    rfl
  have shell (j : Fin 11) : L.core (shellSite j)=P.vertices (finCongr size.symm j) :=
    L.shell_at (finCongr size.symm j)
  have pairs (i j : Site) (ne : i≠j) (edge : L.core j∈neighbors D.labels.1 (L.core i)) : admissiblePair i j=true := by
    cases ok:admissiblePair i j with
    | true => rfl
    | false =>
      obtain ⟨x,t,len,eq⟩:=absence i j ne ok
      have h:=mem_neighbors.mp edge
      have same:=congrArg (fun e : Face=>e.map L.core) eq
      simp only [Finset.map_insert,Finset.map_singleton,shell] at same
      rw [same,walk size x t.val] at h
      exact (bound (finCongr size.symm x) t.val len h).elim
  have admiss : L.faces⊆admissible := by
    intro f actual
    have src:=(Finset.mem_filter.mp actual).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [all_triples]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using (D.incidences.faces (f.map L.core) src).1⟩
    · intro i mi j mj ne
      exact pairs i j ne (adjacent_of_face src (L.core.injective.ne ne) (Finset.mem_map.mpr ⟨i,mi,rfl⟩) (Finset.mem_map.mpr ⟨j,mj,rfl⟩))
  have degree (i : Site) (hi : 11≤ i.val) : 5≤atVertex L.faces i ∧ atVertex L.faces i≤8 := by
    have mem:=L.rest_at i (by omega)
    have eq : atVertex L.faces i=((onBlock D.labels.1 Q).filter (fun f=>L.core i∈f)).card := by
      simpa [atVertex,atEdge] using edge_count L ({i}:Face)
    rw [eq]
    exact degree_bounds P A M cap hn hb hq size central mem
  obtain ⟨number,edges⟩:=counts L size hq
  rw [required,true_skeleton L size]
  exact ⟨number,admiss,edges,rim_present L size,fun _ h=>original_incidence L size h,actual_flag L,degree⟩
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
