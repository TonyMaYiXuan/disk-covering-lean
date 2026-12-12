module

public import DiskCovering.N29.Lower.B15.JoinedPairFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
open K12.Classification.OwnerAnnulus.Fifteen.TwelvePair (caps only row sides)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem ledger_from (V : Tariff) (floor : ℝ) (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
      floor ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)))
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) :
    let a:=effective V.da V.pa;let b:=effective V.db V.pb
    floor+((V.a:ℝ)/100+(V.b:ℝ)/100)*(2*Real.pi)≤
      14*(13/10)+12*(2743/5000)+((neighbors D.labels.1 x).card:ℝ)*(a-13/10)+
        ((neighbors D.labels.1 y).card:ℝ)*(b-13/10)+2*((V.joint:ℝ)/10^9-a-b+13/10) := by
  let C:=onBlock D.labels.1 Q
  let a:=effective V.da V.pa;let b:=effective V.db V.pb
  let X:=fun f : Finset (Fin n)=>if x∈f then (1:ℝ) else 0
  let Y:=fun f : Finset (Fin n)=>if y∈f then (1:ℝ) else 0
  let Z:=fun f : Finset (Fin n)=>if x∈f ∧ y∈f then (1:ℝ) else 0
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have row (k : Fin n) (deep : k∈Q\shell Q (positiveOwners d) D.labels.1) :
      C.filter (fun f=>k∈f)=D.labels.1.filter (fun f=>k∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf;obtain ⟨hf,xf⟩:=Finset.mem_filter.mp hf;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,xf⟩
    · have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
      rw [(original_degree D no).2,(block_degree D A all deep).2]
  have ones (k : Fin n) (deep : k∈Q\shell Q (positiveOwners d) D.labels.1) :
      (∑ f∈C,if k∈f then (1:ℝ) else 0)=((neighbors D.labels.1 k).card:ℝ):=by
    rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (block_degree D A all deep).2
  have corners (k : Fin n) (deep : k∈Q\shell Q (positiveOwners d) D.labels.1) (rate : ℤ) :
      (∑ f∈C,charge (d:=d) f k rate)=(rate:ℝ)/100*(2*Real.pi):=by
    simp only [charge,←Finset.sum_filter,←Finset.mul_sum,row k deep]
    exact congrArg (fun z : ℝ=>(rate:ℝ)/100*z) (DiskCovering.N29.Lower.Classification.OriginalAngles.star D M k (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1))
  have xsum : (∑ f∈C,X f)=((neighbors D.labels.1 x).card:ℝ):=ones x hx
  have ysum : (∑ f∈C,Y f)=((neighbors D.labels.1 y).card:ℝ):=ones y hy
  have zsum : (∑ f∈C,Z f)=2:=by
    simp only [Z,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one];exact_mod_cast two
  have atf (f) : amount V f x y=13/10+X f*(a-13/10)+Y f*(b-13/10)+Z f*((V.joint:ℝ)/10^9-a-b+13/10):=by
    by_cases xf : x∈f <;> by_cases yf : y∈f <;> simp [amount,X,Y,Z,xf,yf,a,b]
    ring
  have pc : C.card=14:=by have h:=P.face_count;change C.card+P.size+2=2*Q.card at h;omega
  have source (i : Fin P.size) (_ : i∈(Finset.univ : Finset (Fin P.size))) : P.inside i∈C:=P.inside_mem i
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have named : (∑ f∈C,∑ i∈slots P f,pay T (outerFace P i))=∑ i,pay T (outerFace P i) := by
    exact Finset.sum_fiberwise_of_maps_to source _
  have cardinality : P.size=∑ f∈C,(slots P f).card:=by
    simpa only [slots,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=C) (f:=P.inside) source
  have sides : (∑ f∈C,((slots P f).card:ℝ))=12:=by exact_mod_cast cardinality.symm.trans size
  have rim:=central T pos
  change floor ≤ (∑ f∈C,pay T f)+(∑ i,pay T (outerFace P i)) at rim
  have raw:=Finset.sum_le_sum (s:=C) (fun f fm=>invoice V P A M cap T pos (TwoStep.Slab.ordinaryCycle (Or.inr (Or.inr size))) hx hy ne fm)
  simp only [atf,Finset.sum_add_distrib,←Finset.sum_mul,named,corners x hx,corners y hy,
    xsum,ysum,zsum,sides,Finset.sum_const,pc,nsmul_eq_mul] at raw
  change _≤(∑ f∈C,pay T f)+_ at rim
  push_cast at raw
  dsimp only
  nlinarith only [rim,raw]

theorem ledger (V : Tariff) (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (central : TwoStep.Slab.Central P)
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) (two : (caps D Q x y).card=2) :
    let a:=effective V.da V.pa;let b:=effective V.db V.pb
    TwoStep.Slab.required 12+((V.a:ℝ)/100+(V.b:ℝ)/100)*(2*Real.pi)≤
      14*(13/10)+12*(2743/5000)+((neighbors D.labels.1 x).card:ℝ)*(a-13/10)+
        ((neighbors D.labels.1 y).card:ℝ)*(b-13/10)+2*((V.joint:ℝ)/10^9-a-b+13/10) := by
  apply ledger_from V (TwoStep.Slab.required 12) P A M cap hn hb hq size _ hx hy ne two
  intro T pos
  simpa only [size] using central T pos

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
