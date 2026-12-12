module

public import DiskCovering.N29.Lower.B15.MarkedCluster
meta import DiskCovering.N29.Lower.B15.MarkedCluster

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (invoice)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def degreeSum (F : FaceSet n) (Z : Finset (Fin n)) := ∑ x∈Z,(neighbors F x).card

theorem charged_from {lower rate fixed perSlot perMark : ℝ} (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (paid : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      lower≤(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    (Z : Finset (Fin n)) (deep : Z⊆Q\shell Q (positiveOwners d) D.labels.1)
    (invoice : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) → ∀ f∈onBlock D.labels.1 Q,
      pay T f+(∑ i∈slots P f,pay T (outerFace P i))+rate*(∑ x∈f∩Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤
        fixed+((slots P f).card:ℝ)*perSlot+((f∩Z).card:ℝ)*perMark) :
    lower+rate*(2*Real.pi)*(Z.card:ℝ)≤
      ((26-P.size:ℕ):ℝ)*fixed+(P.size:ℝ)*perSlot+(degreeSum D.labels.1 Z:ℝ)*perMark := by
  let C:=onBlock D.labels.1 Q
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have row (x) (hx : x∈Z) : C.filter (fun f=>x∈f)=D.labels.1.filter (fun f=>x∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf;obtain ⟨hf,xf⟩:=Finset.mem_filter.mp hf;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,xf⟩
    · have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp (deep hx)).1
      rw [(original_degree D no).2,(block_degree D A all (deep hx)).2]
  have flip (fn : Finset (Fin n)→Fin n→ℝ) :
      (∑ f∈C,∑ x∈f∩Z,fn f x)=∑ x∈Z,∑ f∈C.filter (fun f=>x∈f),fn f x := by
    have inter (f : Finset (Fin n)) : f∩Z=Z.filter (fun x=>x∈f):=by ext x;simp [and_comm]
    simp only [inter,Finset.sum_filter];rw [Finset.sum_comm]
  have angles : (∑ f∈C,∑ x∈f∩Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=(Z.card:ℝ)*(2*Real.pi):=by
    rw [flip]
    calc _=∑ _x∈Z,(2*Real.pi):=Finset.sum_congr rfl (fun x hx=>by
           rw [row x hx];exact DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp (deep hx)).1))
         _=_:=by simp [nsmul_eq_mul]
  have ones:=flip (fun _ _=>(1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at ones
  have degrees : (∑ f∈C,((f∩Z).card:ℝ))=(degreeSum D.labels.1 Z:ℝ):=by
    rw [ones];unfold degreeSum;push_cast
    apply Finset.sum_congr rfl;intro x hx
    exact_mod_cast (block_degree D A all (deep hx)).2
  have pc : C.card=26-P.size:=by have h:=P.face_count;change C.card+P.size+2=2*Q.card at h;omega
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have rim:=paid T pos
  have source (i : Fin P.size) (_ : i∈(Finset.univ : Finset (Fin P.size))) : P.inside i∈C:=P.inside_mem i
  have value : (∑ f∈C,∑ i∈slots P f,pay T (outerFace P i))=∑ i,pay T (outerFace P i):=
    Finset.sum_fiberwise_of_maps_to source _
  have size : P.size=∑ f∈C,(slots P f).card:=by
    simpa only [slots,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=C) (f:=P.inside) source
  have sz : (∑ f∈C,((slots P f).card:ℝ))=(P.size:ℝ):=by exact_mod_cast size.symm
  have raw:=Finset.sum_le_sum (s:=C) (fun f fm=>invoice T pos f fm)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,value,angles,sz,degrees,
    Finset.sum_const,pc,nsmul_eq_mul] at raw
  change lower≤(∑ f∈C,pay T f)+_ at rim
  nlinarith only [rim,raw]

theorem charged_budget {rate fixed perSlot perMark : ℝ} (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (cycle : AnnularPrice.Cluster.Frame P.size) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (Z : Finset (Fin n)) (deep : Z⊆Q\shell Q (positiveOwners d) D.labels.1)
    (invoice : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) → ∀ f∈onBlock D.labels.1 Q,
      pay T f+(∑ i∈slots P f,pay T (outerFace P i))+rate*(∑ x∈f∩Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤
        fixed+((slots P f).card:ℝ)*perSlot+((f∩Z).card:ℝ)*perMark) :
    241419011/10000000+rate*(2*Real.pi)*(Z.card:ℝ)≤
      ((26-P.size:ℕ):ℝ)*fixed+(P.size:ℝ)*perSlot+(degreeSum D.labels.1 Z:ℝ)*perMark :=
  charged_from P A M hn hb hq (fun T pos=>Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.needed_at P A M coarse cap hn hb hq cycle noOOO T pos) Z deep invoice

theorem marked_budget (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (cycle : AnnularPrice.Cluster.Frame P.size) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (Z : Finset (Fin n)) (deep : Z⊆Q\shell Q (positiveOwners d) D.labels.1) :
    241419011/10000000+(66/100)*(2*Real.pi)*(Z.card:ℝ)≤
      ((26-P.size:ℕ):ℝ)*(1399/1000)+(P.size:ℝ)*(4991/10000)+(degreeSum D.labels.1 Z:ℝ)*(682/1000) :=
  charged_budget P A M coarse cap hn hb hq cycle noOOO Z deep (fun T pos _ fm=>marked_face P A M cap T pos cycle Z deep fm)

def Joint (P : ShellPatch (positiveOwners d) Q D.labels.1) :Prop:=
  ∀ Z⊆Q\shell Q (positiveOwners d) D.labels.1,
    (P.size=12 → Z.card=2 → 11≤degreeSum D.labels.1 Z) ∧
    (P.size=11 → (Z.card=2 → 9≤degreeSum D.labels.1 Z) ∧ (Z.card=3 → 15≤degreeSum D.labels.1 Z))

theorem joint (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Joint P := by
  intro Z take
  have bound:=fun (frame : AnnularPrice.Cluster.Frame P.size)=>marked_budget P A M coarse cap hn hb hq frame noOOO Z take
  constructor
  · intro s c
    have cycle : AnnularPrice.Cluster.Frame 12:=by unfold AnnularPrice.Cluster.Frame Function.Injective;native_decide
    have b:=bound (s.symm ▸ cycle);rw [s,c] at b
    by_contra! bad
    have up : (degreeSum D.labels.1 Z:ℝ)≤10:=by exact_mod_cast (by omega : degreeSum D.labels.1 Z≤10)
    norm_num at b;linarith only [b,up,Real.pi_gt_d6]
  · intro s
    have b:=bound (frame (Or.inl s));rw [s] at b
    constructor
    · intro c;rw [c] at b
      by_contra! bad
      have up : (degreeSum D.labels.1 Z:ℝ)≤8:=by exact_mod_cast (by omega : degreeSum D.labels.1 Z≤8)
      norm_num at b;linarith only [b,up,Real.pi_gt_d6]
    · intro c;rw [c] at b
      by_contra! bad
      have up : (degreeSum D.labels.1 Z:ℝ)≤14:=by exact_mod_cast (by omega : degreeSum D.labels.1 Z≤14)
      norm_num at b;linarith only [b,up,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar
