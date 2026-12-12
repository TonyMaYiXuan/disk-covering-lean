module

public import DiskCovering.N29.Lower.B16.Ear.TenJointPrice
public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
meta import DiskCovering.N29.Lower.B16.Ear.TenJointPrice
meta import DiskCovering.N29.Lower.B16.Ear.QuietDeficit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def markedSites (H : Observed D Q hb P i R) (W : Finset (Fin 3)) (f : Finset (Fin n)) := W∩incid H f
def starCharge (H : Observed D Q hb P i R) (W : Finset (Fin 3)) (f : Finset (Fin n)) :=
  ∑ j∈markedSites H W f,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j)
def ceilingFor (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (W : Finset (Fin 3)) (u : Kind) : ℚ :=
  let k:=(W∩u.1).card
  if k=0 then 13/10+(u.2.val:ℚ)*(667/1000) else if k=1 then
    (if u.2.val=0 then B.solo else B.joined)
  else if k=2 then B.double else 13/10+B.rate*DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp

theorem local_at (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R) (W : Finset (Fin 3))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (mf : f∈onBlock D.labels.1 Q) :
    area T d f+(B.rate:ℝ)*starCharge H W f+(∑ s∈slots P f,charged η T (outerFace P s))≤(ceilingFor B W (kind H f):ℝ) := by
  let K:=markedSites H W f;let u:=kind H f
  have frame : Frame P.size:=by rw [ten];unfold Frame Function.Injective;native_decide
  have hf:=(Finset.mem_filter.mp mf).1
  have ar : u.2.val=(slots P f).card:=min_eq_left (slots_le_two P hf frame)
  have inside (j) (x:j∈K) : H.site j∈f:=(Finset.mem_filter.mp (Finset.mem_inter.mp x).2).2
  have deepj (j) : H.site j∈deep D Q:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have no_slots (two : 1<K.card) : slots P f=∅:=by
    by_contra ne
    obtain ⟨s,sm⟩:=Finset.nonempty_iff_ne_empty.mpr ne
    obtain ⟨j,jm⟩:=Finset.card_pos.mp (show 0<K.card by omega)
    have one:=(deep_slot H frame f mf (Finset.mem_inter.mp jm).2).2 s sm
    have incl : K⊆{j}:=fun _ hit=>one ▸ (Finset.mem_inter.mp hit).2
    have := Finset.card_le_card incl
    rw [Finset.card_singleton] at this
    omega
  change _≤((if K.card=0 then 13/10+(u.2.val:ℚ)*DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit else if K.card=1 then
    (if u.2.val=0 then B.solo else B.joined) else if K.card=2 then B.double else 13/10+B.rate*DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp : ℚ):ℝ)
  by_cases zero : K.card=0
  · have tax : starCharge H W f=0:=by change (∑ j∈K,_)=0;rw [Finset.card_eq_zero.mp zero,Finset.sum_empty]
    rw [ite_eq_left zero,ar,tax,mul_zero,add_zero];push_cast
    have b:=cluster_cost_at P DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.price A M cap T pos frame f mf
    have noc : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr
      (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp mf).2 hj))
    have price : charged DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.price.rate T f=area T d f := by
      simp [charged,ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp noc]
    rw [price] at b
    change area T d f+(∑ s∈slots P f,charged η T (outerFace P s))≤13/10+((slots P f).card:ℝ)*(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit:ℝ) at b
    linarith only [b]
  rw [ite_eq_right zero]
  by_cases singleton : K.card=1
  · rw [ite_eq_left singleton];obtain ⟨j,eq⟩:=Finset.card_eq_one.mp singleton
    have jm : j∈K:=eq.symm ▸ Finset.mem_singleton_self j
    have tax : starCharge H W f=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j):=by change (∑ k∈K,_)=_;rw [eq,Finset.sum_singleton]
    rw [tax,ar];by_cases nothing : (slots P f).card=0
    · rw [ite_eq_left nothing,Finset.card_eq_zero.mp nothing,Finset.sum_empty,add_zero]
      exact_mod_cast one_corner_at B valid M cap T pos hf (inside j jm)
    · have id : (slots P f).card=1:=by have bound:=(deep_slot H frame f mf (Finset.mem_inter.mp jm).2).1;omega
      obtain ⟨s,only⟩:=Finset.card_eq_one.mp id
      have fs : P.inside s=f:=(Finset.mem_filter.mp (only.symm ▸ Finset.mem_singleton_self s : s∈slots P f)).2
      have bill:=one_pair_at B valid A M cap T pos frame s (deepj j) (fs.symm ▸ inside j jm)
      rw [fs] at bill;rw [ite_eq_right nothing,only,Finset.sum_singleton];exact_mod_cast bill
  rw [ite_eq_right singleton]
  have none:=no_slots (by omega)
  rw [none,Finset.sum_empty,add_zero]
  by_cases pair : K.card=2
  · rw [ite_eq_left pair];obtain ⟨j,k,ne,eq⟩:=Finset.card_eq_two.mp pair
    have tax : starCharge H W f=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j)+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site k):=by
      change (∑ l∈K,_)=_;rw [eq];simp [ne]
    have paid:=double_corner_at B valid M cap T pos hf (inside j (eq.symm ▸ (by simp))) (inside k (eq.symm ▸ (by simp))) (H.injective.ne ne)
    rw [tax];exact_mod_cast paid
  rw [ite_eq_right pair]
  have hi : K.card≤3:=by simpa using Finset.card_le_univ K
  have three : K.card=3:=by omega
  have same : K.image H.site=f:=Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr inside) (by
    rw [Finset.card_image_of_injective _ H.injective,three,(D.incidences.faces _ hf).1])
  have tax : starCharge H W f=Real.pi:=by
    change (∑ j∈K,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j))=_
    have sum:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M hf
    calc
      _ = ∑ z∈K.image H.site,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z := (Finset.sum_image H.injective.injOn).symm
      _ = Real.pi := same.symm ▸ sum
  rw [tax];push_cast
  have upper:=absolute_cap T pos M cap hf
  have angle : Real.pi≤(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp:ℝ):=by norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp];linarith only [Real.pi_lt_d6]
  exact add_le_add upper (mul_le_mul_of_nonneg_left angle (by exact_mod_cast valid.1))
theorem localBill (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R) (W : Finset (Fin 3))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (mf : f∈onBlock D.labels.1 Q) :
    area T d f+5*starCharge H W f/8+(∑ s∈slots P f,charged η T (outerFace P s))≤(roof W (kind H f):ℝ) := by
  have b:=local_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual_valid A M cap ten H W T pos mf
  change _≤(roof W (kind H f):ℝ) at b
  norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual] at b
  linarith only [b]

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
