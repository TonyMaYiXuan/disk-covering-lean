module

public import DiskCovering.N29.Lower.B16.Ear.FacePartition
public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
public import DiskCovering.N29.Lower.B16.Block
meta import DiskCovering.N29.Lower.B16.Ear.QuietDeficit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand fromSlot single single_cap η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

def survivor (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) (j : Fin 15) :=
  ownerAt D hb (fromSlot i j)

def quiet (hb : (positiveOwners d).card=16) (i : Slot) (P : ShellPatch (positiveOwners d) Q D.labels.1) :=
  Finset.univ.filter (fun j : Fin 15=>survivor D hb i j∉Finset.univ.image P.supporter)

theorem quiet_count (ten : P.size=10) : 5≤(quiet (D:=D) hb i P).card := by
  let K:=Finset.univ.filter (fun j : Fin 15=>survivor D hb i j∈Finset.univ.image P.supporter)
  have inj : Function.Injective (survivor D hb i) := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.comp
    ((show ∀ k : Slot,Function.Injective (fromSlot k) by unfold Function.Injective;native_decide) i)
  have sub : K.image (survivor D hb i)⊆Finset.univ.image P.supporter := by
    intro x h;obtain ⟨j,jk,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp jk).2
  have card:=(Finset.card_le_card sub).trans (Finset.card_image_le)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,ten] at card
  have «omit» : (Finset.univ\K)=quiet (D:=D) hb i P := by ext j;simp [quiet,K]
  have together:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
  rw [«omit»,Finset.card_univ,Fintype.card_fin] at together
  omega

theorem run_star : DiskCovering.N29.Lower.Classification.AnnularPrice.singleRun 1 (45/100) ⟨0,22/7⟩ 22=true := by native_decide

theorem corner_area (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) :
    let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x
    θ∈Set.Ioo 0 Real.pi ∧ area T d f≤Real.sin (2*θ)/2+Real.sin θ := by
  have size:=(D.incidences.faces f mf).1
  have card:=Finset.card_erase_of_mem xf
  obtain ⟨v,w,vw,eq⟩:=Finset.card_eq_two.mp (show (f.erase x).card=2 by omega)
  have vm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_self v {w} : v∈f.erase x)
  have wm:=Finset.mem_erase.mp (eq.symm ▸ Finset.mem_insert_of_mem (b := v) (Finset.mem_singleton_self w) : w∈f.erase x)
  have same:=pos_three mf xf vm.2 wm.2 vm.1.symm wm.1.symm vw
  rw [←same] at mf ⊢
  obtain ⟨u,_,u0,u1,ang,_,a⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos vm.1.symm wm.1.symm vw mf
  let β:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {x,v,w} x
  have non : 0≤Real.sin (2*β)/2+Real.sin β := by
    rw [Real.sin_two_mul]
    have h:=mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ang.1.le ang.2.le)
      (show 0≤1+Real.cos β by linarith only [Real.neg_one_le_cos β])
    nlinarith only [h]
  have mul:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u0 u1 2) non
  change area T d {x,v,w}≤u^2*(Real.sin (2*β)/2+Real.sin β) at a
  exact ⟨ang,a.trans (by simpa only [one_pow,one_mul] using mul)⟩

theorem corner_price (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {x : Fin n} {f : Finset (Fin n)}
    (mf : f∈D.labels.1) (xf : x∈f) : area T d f≤45/100+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x := by
  let β:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x
  have orig:=corner_area M cap T pos mf xf
  have bound:=DiskCovering.N29.Lower.Classification.AnnularPrice.singleRun_sound 22 (show Exact.Interval.Contains ⟨0,22/7⟩ β from
    ⟨by simpa using orig.1.1.le,by push_cast;linarith only [orig.1.2,Real.pi_lt_d6]⟩) run_star
  norm_num only [Rat.cast_one,one_mul,Rat.cast_div,Rat.cast_ofNat] at bound
  have face : area T d f≤Real.sin (2*β)/2+Real.sin β:=orig.2
  change area T d f≤45/100+β
  linarith only [face,bound]

theorem rim_floor (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) :
    13*(13/10:ℝ)+11*(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit:ℝ)<demand R T := by
  have bill := (Rat.cast_lt (K:=ℝ)).2 DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.budget
  push_cast at bill
  exact DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Matrix.floor_with DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.cell DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.threshold DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice (13*(13/10:ℝ)+11*(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit:ℝ))
    DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.cover DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.complete (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.path_of DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.level DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.statePrice DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.threshold DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.floors DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.delta (fun _ _=>rfl))
    bill M coarse cap one R T pos

theorem degrees (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (q13 : Q.card=13) (ten : P.size=10)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i)
    {x : Fin n} (hx : x∈deep D Q) : 4≤(neighbors D.labels.1 x).card ∧ (neighbors D.labels.1 x).card≤8 := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let C:=onBlock D.labels.1 Q;let Z:=C.filter (fun f=>x∈f)
  have account:=split_body A M hn q13 (Or.inl ten) one R T pos
  have c14 : C.card=14 := by have h:=account.1;change C.card+P.size=24 at h;omega
  have ref:=B.star x hx
  refine ⟨ref.1,?_⟩
  have zc : Z.card=(neighbors D.labels.1 x).card := ref.2.1
  have angles : (∑ f∈Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=2*Real.pi := ref.2.2
  have hit:=Finset.sum_le_sum (s:=Z) (fun f h=>corner_price M cap T pos
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1 (Finset.mem_filter.mp h).2)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,angles] at hit
  have fine:=Finset.sum_le_sum (s:=C\Z) (fun f h=>absolute_cap T pos M cap (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1)
  have outside:=Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈(Finset.univ:Finset (Fin P.size)))=>
    DiskCovering.N29.Lower.Classification.AnnularPrice.one_price T pos M cap (by norm_num [η]) single_cap (P.outside j)
      (show P.supporter j∈outerFace P j by simp [outerFace]) (P.genuine_owner j))
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ten,Nat.cast_ofNat] at outside
  rw [Finset.sum_const,nsmul_eq_mul] at fine
  have idx:=Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun f=>x∈f) C)
  have count : ((C\Z).card:ℝ)+(Z.card:ℝ)=14 := by exact_mod_cast idx.trans c14
  have sum:=Finset.sum_sdiff (f:=area T d) (Finset.filter_subset (fun f=>x∈f) C)
  have bill:=account.2.2.2.2
  change demand R T=(∑ f∈C,area T d f)+∑ j,charged η T (outerFace P j) at bill
  change (∑ j,charged η T (outerFace P j))≤10*(single:ℝ) at outside
  change (∑ f∈C\Z,area T d f)≤((C\Z).card:ℝ)*(13/10) at fine
  change (∑ f∈C\Z,area T d f)+(∑ f∈Z,area T d f)=∑ f∈C,area T d f at sum
  have floor:=rim_floor M coarse cap one R T pos
  by_contra! bad
  have high : (9:ℝ)≤Z.card := by exact_mod_cast (show 9≤Z.card by omega)
  norm_num [single,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit] at outside floor
  linarith only [floor,bill,outside,hit,fine,count,sum,high,Real.pi_lt_d6]

end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
