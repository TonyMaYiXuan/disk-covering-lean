module

public import DiskCovering.N29.Lower.B15.DeepNegative
meta import DiskCovering.N29.Lower.B15.DeepNegative

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Negative
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (invoice)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem budget_from {lower : ℝ} (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (cycle : AnnularPrice.Cluster.Frame P.size) (paid :
      ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
        lower≤(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) :
    lower+(-5/4)*(2*Real.pi)≤((26-P.size:ℕ):ℝ)*(13/10)+(P.size:ℝ)*(2743/5000)-
      ((neighbors D.labels.1 x).card:ℝ)*(19/20) := by
  let C:=onBlock D.labels.1 Q
  let F:=C.filter (fun f=>x∈f)
  let deg:=(neighbors D.labels.1 x).card
  let count:=fun f=>(slots P f).card
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have nodes: F.card=deg:=(block_degree D A all deep).2
  have eq : F=D.labels.1.filter (fun f=>x∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf;obtain ⟨hf,xf⟩:=Finset.mem_filter.mp hf;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,xf⟩
    · rw [(original_degree D no).2,nodes]
  have sumA:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x no
  rw [←eq] at sumA
  have pc : C.card=26-P.size:=by have h:=P.face_count;change C.card+P.size+2=2*Q.card at h;omega
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have rim:=paid T pos
  have source (i : Fin P.size) (_ : i∈(Finset.univ : Finset (Fin P.size))) : P.inside i∈C:=P.inside_mem i
  have countF : (∑ f∈C,if x∈f then (1:ℝ) else 0)=(deg:ℝ):=by
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul,mul_one];exact_mod_cast nodes
  have actualA : (∑ f∈C,if x∈f then (-5/4:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)=(-5/4)*(2*Real.pi):=by
    rw [←Finset.sum_filter,←Finset.mul_sum];exact congrArg (fun v : ℝ=>(-5/4)*v) sumA
  have value : (∑ f∈C,∑ i∈slots P f,pay T (outerFace P i))=∑ i,pay T (outerFace P i):=
    Finset.sum_fiberwise_of_maps_to source _
  have size : P.size=∑ f∈C,count f:=by
    simpa only [count,slots,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=C) (f:=P.inside) source
  have cardR : (∑ f∈C,(count f:ℝ))=(P.size:ℝ):=by exact_mod_cast size.symm
  have flag (f : Finset (Fin n)) : (if x∈f then (19/20:ℝ) else 0)=(if x∈f then (1:ℝ) else 0)*(19/20):=by split_ifs <;> ring
  have raw:=Finset.sum_le_sum (s:=C) (fun f fm=>invoice P A M cap T pos cycle deep fm)
  change (∑ f∈C,(pay T f+(∑ i∈slots P f,pay T (outerFace P i))+
    (if x∈f then (-5/4)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)))≤
    ∑ f∈C,(13/10+(count f:ℝ)*clusterUnit-(if x∈f then 19/20 else 0)) at raw
  simp only [flag,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,value,actualA,cardR,countF,
    Finset.sum_const,pc,nsmul_eq_mul,clusterUnit] at raw
  change lower≤(∑ f∈C,pay T f)+_ at rim
  change _≤_+_-(deg:ℝ)*_
  push_cast at raw
  linarith only [rim,raw]

theorem budget (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (cycle : AnnularPrice.Cluster.Frame P.size) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) :
    241419011/10000000+(-5/4)*(2*Real.pi)≤((26-P.size:ℕ):ℝ)*(13/10)+(P.size:ℝ)*(2743/5000)-
      ((neighbors D.labels.1 x).card:ℝ)*(19/20) :=
  budget_from P A M cap hn hb hq cycle (fun T pos=>Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.needed_at P A M coarse cap hn hb hq cycle noOOO T pos) deep

def Degrees (P : ShellPatch (positiveOwners d) Q D.labels.1) :Prop:=
  ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,
    (P.size=12 → (neighbors D.labels.1 x).card≤8) ∧
    (P.size=11 → (neighbors D.labels.1 x).card≤9) ∧
    (P.size=10 → (neighbors D.labels.1 x).card≤10)

theorem original (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Degrees P:=by
  intro x deep
  have bound:=fun (cycle : AnnularPrice.Cluster.Frame P.size)=>budget P A M coarse cap hn hb hq cycle noOOO deep
  have twelve : AnnularPrice.Cluster.Frame 12:=by unfold AnnularPrice.Cluster.Frame Function.Injective;native_decide
  refine ⟨?_,?_,?_⟩
  · intro size;have h:=bound (size.symm ▸ twelve);rw [size] at h
    by_contra! more
    have d : (9:ℝ)≤(neighbors D.labels.1 x).card:=by exact_mod_cast (show 9≤(neighbors D.labels.1 x).card by omega)
    norm_num at h;linarith only [d,h,Real.pi_lt_d6]
  · intro size;have h:=bound (frame (Or.inl size));rw [size] at h
    by_contra! more
    have d : (10:ℝ)≤(neighbors D.labels.1 x).card:=by exact_mod_cast (show 10≤(neighbors D.labels.1 x).card by omega)
    norm_num at h;linarith only [d,h,Real.pi_lt_d6]
  · intro size;have h:=bound (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame size);rw [size] at h
    by_contra! more
    have d : (11:ℝ)≤(neighbors D.labels.1 x).card:=by exact_mod_cast (show 11≤(neighbors D.labels.1 x).card by omega)
    norm_num at h;linarith only [d,h,Real.pi_lt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Negative
