module

public import DiskCovering.N29.Lower.B15.Four.RepairBill
public import DiskCovering.N29.Lower.B15.AnnularFull
meta import DiskCovering.N29.Lower.B15.Four.RepairBill
meta import DiskCovering.N29.Lower.B15.AnnularFull

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Index.Domain.Witness DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem ten_frame {m : ℕ} (size : m=10) : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame m:=by
  subst m;unfold DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame Function.Injective;native_decide

/-- A signed price on the complement of all fifteen original two-owner faces
is exactly the price on this patch's central faces and named one-owner faces. -/
theorem central_from (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    (T : Orientation D.labels) (lower : ℝ)
    (hyp : ∃ S⊆DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 2,S.card=(positiveOwners d).card ∧ lower≤∑ f∈D.labels.1\S,pay T f) :
    lower≤(∑ f∈central D Q,pay T f)+(∑ i,pay T (outerFace P i)):=by
  let F:=D.labels.1
  let C:=central D Q
  let V:=Finset.univ.image (outerFace P)
  obtain ⟨S,subset,sc,necessary⟩:=hyp
  have subS : S⊆F:=fun _ h=>(Finset.mem_filter.mp (subset h)).1
  have CS : C.card+P.size=26:=by have h:=P.face_count;change C.card+P.size+2=2*Q.card at h;omega
  have FS : F.card=41:=by have h:=D.incidences.face_count;change F.card+(positiveOwners d).card+2=2*n at h;omega
  have VS : V.card=P.size:=by dsimp only [V];rw [Finset.card_image_of_injective _ (outer_injective P A cycle),Finset.card_univ,Fintype.card_fin]
  have source (f) (fm : f∈V) : f∈DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 1:=by obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp fm;exact row_one P A i
  have zero (f) (m : f∈C) : (f∩positiveOwners d).card=0:=by
    have no : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
      (fun z zm=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp m).2 zm))
    rw [Finset.disjoint_iff_inter_eq_empty.mp no,Finset.card_empty]
  have dis : Disjoint C V:=Finset.disjoint_left.mpr (fun f cf vf=>by
    have p:=zero f cf
    have q:=(Finset.mem_filter.mp (source f vf)).2
    omega)
  have part : C∪V=F\S:=by
    apply Finset.eq_of_subset_of_card_le
    · intro f mem
      rcases Finset.mem_union.mp mem with h|h
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,fun bad=>?_⟩
        have z:=zero f h
        have q:=(Finset.mem_filter.mp (subset bad)).2
        omega
      · have m:=Finset.mem_filter.mp (source f h)
        refine Finset.mem_sdiff.mpr ⟨m.1,fun bad=>?_⟩
        have q:=(Finset.mem_filter.mp (subset bad)).2
        omega
    · have tally:=Finset.card_sdiff_add_card_eq_card subS
      rw [Finset.card_union_of_disjoint dis,VS];omega
  have sumV : (∑ f∈V,pay T f)=∑ i,pay T (outerFace P i):=
    Finset.sum_image (fun _ _ _ _ h=>outer_injective P A cycle h)
  change lower≤∑ f∈F\S,pay T f at necessary
  rw [←part,Finset.sum_union dis,sumV] at necessary
  exact necessary

/- The fifteen actual SOOs charge the complement of all real one-owner faces and the complementary central faces. -/
theorem needed_at (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    241419011/10000000≤(∑ f∈central D Q,pay T f)+(∑ i,pay T (outerFace P i)):=by
  obtain ⟨S,subset,sc,h⟩:=rim_required paired15 70 (by norm_num [paired15,clusterSlope]) cluster_checked
    M coarse hu (by omega) noOOO T pos
  apply central_from P A hn hb q14 cycle T _ ⟨S,subset,sc,?_⟩
  change 2*Real.pi*((clusterSlope:ℝ)+clusterRate)+((positiveOwners d).card:ℝ)*clusterIntercept≤
    ∑ f∈D.labels.1\S,pay T f at h
  have lower : 241419011/10000000≤2*Real.pi*((clusterSlope:ℝ)+clusterRate)+((positiveOwners d).card:ℝ)*clusterIntercept := by
    rw [hb]
    norm_num [clusterSlope,clusterRate,clusterIntercept]
    linarith only [Real.pi_gt_d6]
  exact lower.trans h

/- The fifteen actual SOOs charge the complement of the ten one-owner faces and sixteen central faces. -/
theorem needed (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (size : P.size=10)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    241419011/10000000≤(∑ f∈central D Q,pay T f)+(∑ i,pay T (outerFace P i)):=
  needed_at P A M coarse hu hn hb q14 (ten_frame size) noOOO T pos

/-- The graph omitted by the old diamond quotient cannot occur in a
covering competitor: all original 41 areas and four stars refer to this same diagram. -/
theorem exclude (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (size : P.size=10)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : ¬Nonempty (Supplemental 119 D Q):=by
  rintro ⟨B⟩
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,q14,hb,Finset.card_univ,Fintype.card_fin,hn])
  have cycle:=ten_frame size
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have paid:=bill B P A all M hu T pos cycle
  have rim:=needed P A M coarse hu hn hb q14 size noOOO T pos
  linarith only [paid,rim,Real.pi_gt_d6]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
