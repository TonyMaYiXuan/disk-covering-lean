module

public import DiskCovering.N29.Lower.B15.MassFanSum
public import DiskCovering.N29.Lower.B15.MassAccept

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos diskEdges ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Basic (length length_nonneg)
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice B16.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

theorem demand {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m}
    (R : Reading A hb B) (aut : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14) (size : m=12) (zero : count B 0=1) :
    ((wA:ℝ)+wB)*Real.pi-62/100-2*(8055/10000)≤∑ j∈active B,supply (length (p d (v j))) := by
  let S:=Finset.univ.image v
  let fee:=fun x : Fin n=>supply (length (p d x))
  have sub : S⊆Q := by
    intro x h
    have inShell : x∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
      rw [←A.labels.2.1]
      exact h
    exact (Finset.mem_filter.mp inShell).1
  have shellCount : S.card=m:=by simp [S,Finset.card_image_of_injective _ A.labels.1]
  have deepN : (Q\S).card=2:=by have N:=Finset.card_sdiff_add_card_eq_card sub;omega
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint aut.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have pop:=circles M cap coarse all
  have cut:=Finset.sum_sdiff (f:=fee) sub
  have deepPaid : (∑ x∈Q\S,fee x)≤2*(8055/10000):=by
    have h:=Finset.sum_le_sum (s:=Q\S) (fun x _=>radial_sound deepTree deep_paid
      (show Exact.Interval.Contains ⟨0,5⟩ (length (p d x)) from ⟨by simpa using length_nonneg _,by simpa using K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.radii M x⟩) (length_nonneg _))
    simpa only [Finset.sum_const,deepN,nsmul_eq_mul,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using h
  have missing : Finset.univ\active B=Finset.univ.filter (fun i=>multiplicity B i=0):=by
    ext j;simp [active]
  have missingN : (Finset.univ\active B).card=1:=by rw [missing];exact zero
  have nonePaid : (∑ j∈Finset.univ\active B,fee (v j))≤62/100:=by
    have h:=Finset.sum_le_sum (s:=Finset.univ\active B) (fun j _=>radial_sound zeroTree zero_paid
      (show Exact.Interval.Contains ⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q-3,5⟩ (length (p d (v j))) from
        ⟨by simpa only [Rat.cast_sub,Rat.cast_ofNat] using shells_low R M coarse cap j,by simpa using K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.radii M (v j)⟩)
      (length_nonneg _))
    simpa only [Finset.sum_const,missingN,one_nsmul,Rat.cast_div,Rat.cast_ofNat] using h
  have division:=Finset.sum_sdiff (f:=fun j=>fee (v j)) (Finset.subset_univ (active B))
  rw [show (∑ x∈S,fee x)=∑ j,fee (v j) from Finset.sum_image A.labels.1.injOn] at cut
  change _≤∑ x∈Q,fee x at pop
  change _≤∑ j∈active B,fee (v j)
  linarith only [pop,cut,division,deepPaid,nonePaid]

theorem one_exit (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (hq : Q.card=14) (sz : P.size=12) (measured : Measured A) (actual : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A B)
    (zero : count B 0=1) : False := by
  have marks:=original_at M (cover_radius_pos M.covering) R aut.nonowners actual (le_refl (count B 2))
  have all:=floor_sum R M cap aut.nonowners measured marks full_checked
  have owe:=demand R aut M coarse cap hn hq sz zero
  have four : count B 2=4:=by have h:=(R.twelve sz).2.1;omega
  let low : ℝ:=7*plainPrice+8*pairPrice+((turnPrice:ℝ)-99/8)*(2*Real.pi)+
    ((wA:ℝ)+wB)*Real.pi-62/100-2*(8055/10000)
  have funded : low≤∑ i : O,bareFee (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb i) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb (i+1)) (p d (v (B.side i))):=by
    dsimp only at all
    rw [four] at all
    norm_num only [Nat.cast_ofNat] at all
    dsimp only [low];linarith only [all,owe]
  let cyc:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.ordinaryCycle (Or.inr (Or.inr sz))
  have central (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) := Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.central_from P aut hn hb hq cyc T _
    (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.remainder_of R M cap aut.nonowners measured funded T pos)
  have roof:=charged_from (rate:=0) (fixed:=13/10) (perSlot:=2743/5000) (perMark:=0) P aut M hn hb hq
    central (∅ : Finset (Fin n)) (Finset.empty_subset _) (fun T pos f fm=>by
      simpa only [zero_mul,mul_zero,add_zero,clusterUnit,Rat.cast_div,Rat.cast_ofNat] using cluster_cost P aut M cap T pos cyc f fm)
  simp only [zero_mul,mul_zero,add_zero] at roof
  rw [sz] at roof
  norm_num [low,turnPrice,plainPrice,pairPrice,wA,wB] at roof
  linarith only [roof,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
