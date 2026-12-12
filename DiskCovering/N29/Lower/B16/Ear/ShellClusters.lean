module

public import DiskCovering.N29.Lower.B16.Ear.ElevenData
public import DiskCovering.N29.Lower.B16.Ear.FacePartition
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B16.Ear.ElevenData
meta import DiskCovering.N29.Lower.B16.Ear.FacePartition

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open B15.Classification.AnnularPrice.Cluster (outerFace row_one outer_injective Frame aggregate_at charged Tariff)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem fees : ∀ b : Bool,DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run b η unit ⟨0,11/7⟩ 18=true := by native_decide

def price : Tariff where
  rate := η
  unit := unit
  nonnegative := by norm_num [η]
  upper b _x lo hi := DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run_sound (T:=⟨0,11/7⟩) 18
    ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩ lo hi (fees b)

theorem capacity (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hn : n=29) (q13 : Q.card=13) (eleven : P.size=11) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    demand R T≤13*(13/10:ℝ)+11*(unit:ℝ) := by
  let C:=onBlock D.labels.1 Q
  have split:=split_body A M hn q13 (Or.inr eleven) one R T pos
  have hc : C.card=13 := by have c:=split.1;change C.card+P.size=24 at c;omega
  have cycle : B15.Classification.AnnularPrice.Cluster.Frame P.size := by rw [eleven];unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective;native_decide
  have bound:=aggregate_at P price A M cap T pos cycle
  change (∑ f∈C,area T d f)+(∑ j,charged η T (outerFace P j))≤(C.card:ℝ)*(13/10)+(P.size:ℝ)*(unit:ℝ) at bound
  have size : (P.size:ℝ)=11 := by exact_mod_cast eleven
  rw [hc,size] at bound
  exact split.2.2.2.2.trans_le (by simpa only [Nat.cast_ofNat] using bound)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven
