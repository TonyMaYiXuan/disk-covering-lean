module

public import DiskCovering.N29.Lower.B15.MassPhysical
public import DiskCovering.N29.Lower.B15.TwoStepAllFans

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index Measured original side)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

theorem advancing (B : Frame m) (i : O) : 1 ≤ multiplicity B (B.side i):=by
  apply Finset.card_pos.mpr
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩⟩

theorem double {B : Frame m} {i : O} (eq : B.side i=B.side (i+1)) (cap : multiplicity B (B.side i)≤2) :
    multiplicity B (B.side i)=2:=by
  have ne:=(by decide : ∀ j : O,j≠j+1) i
  have sub : ({i,i+1}:Finset O)⊆Finset.univ.filter (fun j=>B.side j=B.side i) := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩)⟩
  have low:=Finset.card_le_card sub
  rw [Finset.card_pair ne] at low
  change 2 ≤ multiplicity B (B.side i) at low;omega

def share (B : Frame m) (s : Fin m→ℝ) (j : Fin m) := supply (s j)/(multiplicity B j:ℝ)

theorem payments (B : Frame m) (s : Fin m→ℝ) :
    (∑ i : O,share B s (B.side i))=(∑ j∈active B,supply (s j)) := by
  have rel (i : O) : (∑ j,if B.side i=j then share B s j else 0)=share B s (B.side i):=by simp
  have count (j : Fin m) : (∑ i : O,if B.side i=j then share B s j else 0)=(multiplicity B j:ℝ)*share B s j:=by
    rw [←Finset.sum_filter];simp [multiplicity,nsmul_eq_mul]
  calc
    _=∑ i : O,∑ j,if B.side i=j then share B s j else 0:=Finset.sum_congr rfl fun i _=>(rel i).symm
    _=∑ j,(multiplicity B j:ℝ)*share B s j:=by rw [Finset.sum_comm];simp only [count]
    _=_:=by
      rw [active,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro j _
      by_cases z : multiplicity B j=0
      · simp [share,z]
      · rw [ite_eq_left z];unfold share;field_simp [show (multiplicity B j:ℝ)≠0 by exact_mod_cast z]

theorem floor_sum {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (roles : MarkedAt (count B 2) (hb:=hb) A B)
    (yes : full=true) :
    let X:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb;let S:=fun j=>p d (v j);let sr:=fun j=>length (S j)
    (plainPrice:ℝ)*(15-2*(count B 2:ℝ))+(pairPrice:ℝ)*(2*(count B 2:ℝ))+
      ((turnPrice:ℝ)-99/8)*(2*Real.pi)+(∑ j∈active B,supply (sr j))≤
        ∑ i : O,bareFee (X i) (X (i+1)) (S (B.side i)) := by
  obtain ⟨J,num,dis,same,_⟩:=roles
  let X:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.owner D hb;let S:=fun j=>p d (v j);let sr:=fun j=>length (S j)
  let t:=fun i : O=>angle (X i) (X (i+1))
  let net:=fun i : O=>bareFee (X i) (X (i+1)) (S (B.side i))
  let g:=fun i : O=>net i-((turnPrice:ℝ)-99/8)*t i-share B sr (B.side i)
  let l:=fun i : O=>(7/20)*correction (X i) (X (i+1)) (S (B.side i))
  let h:=fun i : O=>(7/20)*correction (X (i+1+1)) (X (i+1)) (S (B.side (i+1)))
  have src (i : O) :=original R M cap apart measured i yes
  have plain (i : O) : (plainPrice:ℝ)≤g i:=by
    have count : 1≤(multiplicity B (B.side i):ℝ):=by exact_mod_cast advancing B i
    have bill:=div_le_self (nonnegative (sr (B.side i))) count
    have one:=(src i).1.le
    change (plainPrice:ℝ)≤net i-((turnPrice:ℝ)-99/8)*t i-supply (sr (B.side i)) at one
    dsimp only [g,share];linarith only [bill,one]
  have left (i : O) (hi : i∈J) : (pairPrice:ℝ)≤g i+l i:=by
    have two:=double (same i hi) (R.caps _)
    have b:=((src i).2 true).le
    change (pairPrice:ℝ)≤net i+l i-((turnPrice:ℝ)-99/8)*t i-supply (sr (B.side i))/2 at b
    dsimp only [g,share];rw [two];push_cast;linarith only [b]
  have right (i : O) (hi : i∈J) : (pairPrice:ℝ)≤g (i+1)+h i:=by
    have two : multiplicity B (B.side (i+1))=2:=(same i hi) ▸ double (same i hi) (R.caps _)
    have b:=((src (i+1)).2 false).le
    change (pairPrice:ℝ)≤net (i+1)+h i-((turnPrice:ℝ)-99/8)*t (i+1)-supply (sr (B.side (i+1)))/2 at b
    dsimp only [g,share];rw [two];push_cast;linarith only [b]
  have cancel : (∑ i∈J,(l i+h i))=0:=by
    apply Finset.sum_eq_zero;intro i hi
    have a:=(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.source_fixed R M cap apart measured i).1
    have b:=(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.source_fixed R M cap apart measured (i+1)).1
    have eq : S (B.side (i+1))=S (B.side i):=congrArg S (same i hi).symm
    have cc : 0<orient (X (i+1)) (X (i+1+1)) (S (B.side (i+1))):=b.2
    have moved : 0<orient (X (i+1)) (X (i+1+1)) (S (B.side i)) := by rw [←eq];exact cc
    have geo:=middle a.1 b.1 a.2 moved
    dsimp only [l,h,correction];rw [eq];linarith only [geo]
  have bound:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.sum_prices_at (plainPrice:ℝ) (pairPrice:ℝ) dis plain left right cancel
  rw [num] at bound
  simp only [g,Finset.sum_sub_distrib,←Finset.mul_sum,payments] at bound
  have turns : 2*Real.pi≤∑ i,t i:=by
    have total:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
    let f:=fun i : Index d=>angle (p d (D.owner i)) (p d (D.owner (cycleNext i)))
    have transport : (∑ i : O,t i)=∑ j : Index d,f j := by
      calc
        _ = ∑ i : O,f (slot hb i) := by
          apply Finset.sum_congr rfl
          intro i _
          change angle (p d (D.owner (finCongr hb.symm i))) (p d (D.owner (finCongr hb.symm (i+1)))) =
            angle (p d (D.owner (finCongr hb.symm i))) (p d (D.owner (cycleNext (finCongr hb.symm i))))
          rw [slot_next hb i]
        _ = _ := (slot hb).sum_comp f
    exact total.trans_eq transport.symm
  have add:=mul_le_mul_of_nonneg_left turns (show 0≤(turnPrice:ℝ)-99/8 by norm_num [turnPrice])
  change _≤∑ i,net i
  linarith only [bound,add]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
