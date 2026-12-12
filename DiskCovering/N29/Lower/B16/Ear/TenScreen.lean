module

public import DiskCovering.N29.Lower.B16.Ear.TenLocalBill

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def upper (c : Kind→ℕ) (W : Finset (Fin 3)) : ℚ :=
  (∑ u,(c u:ℚ)*roof W u)-(5/4)*(3141592/1000000)*W.card

theorem groupedReal (H : Observed D Q hb P i R) (pay : Kind→ℝ) :
    (∑ u,(count H u:ℝ)*pay u)=∑ f∈onBlock D.labels.1 Q,pay (kind H f) := by
  let C:=onBlock D.labels.1 Q
  have group : (∑ u : Kind,∑ f∈C.filter (fun f=>kind H f=u),pay (kind H f))=∑ f∈C,pay (kind H f):=
    Finset.sum_fiberwise_of_maps_to (fun f (_ : f∈C)=>Finset.mem_univ (kind H f)) _
  rw [←group];apply Finset.sum_congr rfl;intro u _
  have fixed : (∑ f∈C.filter (fun f=>kind H f=u),pay (kind H f))=∑ _f∈C.filter (fun f=>kind H f=u),pay u := by
    apply Finset.sum_congr rfl;intro f ff;rw [(Finset.mem_filter.mp ff).2]
  rw [fixed,Finset.sum_const,nsmul_eq_mul];rfl

def boundFor (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (c : Kind→ℕ) (W : Finset (Fin 3)) : ℚ :=
  (∑ u,(c u:ℚ)*ceilingFor B W u)-2*B.rate*(3141592/1000000)*W.card

theorem corrected (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (H : Observed D Q hb P i R)
    (W : Finset (Fin 3)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (adjust : Finset (Fin n)→ℝ) (gain : ℝ) (total : (∑ f∈onBlock D.labels.1 Q,adjust f)=gain)
    (paid : ∀ f∈onBlock D.labels.1 Q,area T d f+(B.rate:ℝ)*starCharge H W f+
      (∑ j∈slots P f,charged η T (outerFace P j))+adjust f≤(ceilingFor B W (kind H f):ℝ)) :
    demand R T+gain≤(boundFor B (count H) W:ℝ) := by
  let C:=onBlock D.labels.1 Q;let fee:=fun s=>charged η T (outerFace P s)
  have each (j : Fin 3) : (∑ f∈C,if j∈incid H f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) else 0)=2*Real.pi:=by
    simpa only [Finset.sum_filter,incid,Finset.mem_filter,Finset.mem_univ,true_and] using (H.stars j).2
  have tax : (∑ f∈C,starCharge H W f)=(W.card:ℝ)*(2*Real.pi):=by
    have subt (f) : starCharge H W f=∑ j∈W,if j∈incid H f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) else 0:=by
      rw [←Finset.sum_filter]
      have eq : markedSites H W f=W.filter (fun j=>j∈incid H f):=by ext j;simp [markedSites]
      rw [starCharge,eq]
    simp_rw [subt];rw [Finset.sum_comm];simp only [each,Finset.sum_const,nsmul_eq_mul]
  have shell : (∑ f∈C,∑ s∈slots P f,fee s)=∑ s,fee s:=
    Finset.sum_fiberwise_of_maps_to (fun s (_ : s∈(Finset.univ:Finset (Fin P.size)))=>P.inside_mem s) _
  have bill:=H.outside_fee T pos
  change demand R T=(∑ f∈C,area T d f)+∑ s,fee s at bill
  have costs:=Finset.sum_le_sum (s:=C) paid
  change (∑ f∈C,(area T d f+(B.rate:ℝ)*starCharge H W f+(∑ s∈slots P f,fee s)+adjust f))≤∑ f∈C,(ceilingFor B W (kind H f):ℝ) at costs
  have grouped := groupedReal H (fun u => (ceilingFor B W u:ℝ))
  change _=(∑ f∈C,(ceilingFor B W (kind H f):ℝ)) at grouped
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,total,←Finset.mul_sum,tax,shell,←grouped] at costs
  have cut:=mul_le_mul_of_nonneg_left (show (3141592/1000000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d6])
    (Nat.cast_nonneg W.card : 0≤(W.card:ℝ))
  have costRate:=mul_le_mul_of_nonneg_left cut (show (0:ℝ)≤B.rate by exact_mod_cast valid.1)
  rw [bill,boundFor];push_cast;nlinarith only [costs,costRate]

theorem supply_at (B : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Schedule) (valid : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.Valid B) (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R) (W : Finset (Fin 3))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) : demand R T≤(boundFor B (count H) W:ℝ) := by
  have raw:=corrected B valid H W T pos (fun _=>0) 0 (by simp)
    (fun f mf=>by simpa only [add_zero] using local_at B valid A M cap ten H W T pos mf)
  simpa only [add_zero] using raw

theorem supply (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R) (W : Finset (Fin 3))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) : demand R T≤(upper (count H) W:ℝ) := by
  have costs:=supply_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual_valid A M cap ten H W T pos
  have same : boundFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual (count H) W=upper (count H) W:=by
    unfold boundFor upper
    have fixed (u : Kind) : ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual W u=roof W u:=rfl
    simp_rw [fixed];norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.usual]
  exact same ▸ costs

def Survives (c : Kind→ℕ):Prop:=∀ W,24264/1000<upper c W

theorem survives (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (H : Observed D Q hb P i R) :
    Survives (count H) := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have h : (24264/1000:ℚ)<DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice+2*(DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope+η)*(3141592/1000000:ℚ) := by
    norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.minimal,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.denominator,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope,η]
  have floor:=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Matrix.floor_with DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.cell DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.threshold DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice (24264/1000:ℝ) DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.cover DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.complete
    (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.path_of DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.level DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.threshold DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.floors DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.delta (fun _ _=>rfl))
    (by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).2 h)
    M coarse cap one R T pos
  intro W
  apply (Rat.cast_lt (K:=ℝ)).1
  push_cast
  exact floor.trans_le (supply A M cap ten H W T pos)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
