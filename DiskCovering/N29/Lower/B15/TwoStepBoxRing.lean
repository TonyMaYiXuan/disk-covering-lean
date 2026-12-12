module

public import DiskCovering.N29.Lower.B15.TwoStepFixed
public import DiskCovering.N29.Lower.B15.TwoStepDemand

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Rod (orient)
open Exact.Interval Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot
open DiskCovering.N29.Lower.Classification.OriginalArea (p)
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

theorem sum_prices_at (one two : ℝ) {g l h : O→ℝ} {J : Finset O} (dis : Disjoint J (J.image (fun i=>i+1)))
    (plain : ∀ i,one≤g i) (left : ∀ i∈J,two≤g i+l i)
    (right : ∀ i∈J,two≤g (i+1)+h i) (cancel : (∑ i∈J,(l i+h i))=0) :
    one*(15-2*(J.card:ℝ))+two*(2*(J.card:ℝ))≤∑ i,g i := by
  let K:=J.image (fun i=>i+1)
  let U:=J∪K
  have inj : Function.Injective (fun i : O=>i+1):=by decide
  have k : K.card=J.card:=Finset.card_image_of_injective _ inj
  have number : U.card=2*J.card:=by
    change (J∪K).card=2*J.card
    rw [Finset.card_union_of_disjoint dis,k]
    omega
  have sub:=Finset.subset_univ U
  have cr:=Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_univ,Fintype.card_fin,number] at cr
  have crR : (((Finset.univ\U).card:ℕ):ℝ)+2*(J.card:ℝ)=15:=by exact_mod_cast cr
  have sumR:=Finset.sum_sdiff (f:=g) sub
  rw [show (∑ i∈U,g i)=(∑ i∈J,g i)+(∑ i∈K,g i) from Finset.sum_union dis,
      show (∑ i∈K,g i)=∑ i∈J,g (i+1) from Finset.sum_image inj.injOn] at sumR
  have rA:=Finset.sum_le_sum (s:=Finset.univ\U) (fun i _=>plain i)
  have a:=Finset.sum_le_sum (s:=J) left;have b:=Finset.sum_le_sum (s:=J) right
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at a b rA cancel
  have scaled:=congrArg (fun z : ℝ=>z*one) crR
  nlinarith only [a,b,rA,cancel,sumR,scaled]

theorem sum_prices {g l h : O→ℝ} {J : Finset O} (dis : Disjoint J (J.image (fun i=>i+1)))
    (plain : ∀ i,-(38967/10000)≤g i) (left : ∀ i∈J,-(3843/1000)≤g i+l i)
    (right : ∀ i∈J,-(3843/1000)≤g (i+1)+h i) (cancel : (∑ i∈J,(l i+h i))=0) :
    -(38967/10000)*(15-2*(J.card:ℝ))-(3843/1000)*(2*(J.card:ℝ))≤∑ i,g i := by
  have bound:=sum_prices_at (-(38967/10000)) (-(3843/1000)) dis plain left right cancel
  linarith only [bound]

def RingAt (k : ℕ) {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (B : Frame m) : Prop :=
  full=true → fanFloor k ≤ ∑ i : O,bareFee (owner D hb i) (owner D hb (i+1)) (p d (v (B.side i)))

def Ring {hb : (positiveOwners d).card=15} (A : Full D Q v o) (B : Frame m) : Prop :=
  RingAt (15-m) (hb:=hb) A B

theorem physical_ring_at {k : ℕ} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m} (R : Reading A hb B)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (apart : Disjoint Q (positiveOwners d))
    (measured : Measured A) (roles : MarkedAt k (hb:=hb) A B) : RingAt k (hb:=hb) A B := by
  intro yes
  obtain ⟨J,num,dis,same,_⟩:=roles
  let X:=owner D hb;let S:=fun i : O=>p d (v (B.side i))
  let g : O→ℝ:=fun i=>bareFee (X i) (X (i+1)) (S i)
  let l : O→ℝ:=fun i=>(7/20)*correction (X i) (X (i+1)) (S i)
  let h : O→ℝ:=fun i=>(7/20)*correction (X (i+1+1)) (X (i+1)) (S (i+1))
  have good (i : O) : Priced (X i) (X (i+1)) (S i):=original_fixed R M cap apart measured i (Or.inr (Or.inr yes))
  have a (i : O) (hi : i∈J) : -(3843/1000)≤g i+l i:=by
    have f:=(good i).2 true;simpa only [g,l,fee,bareFee,ite_true] using f.le
  have b (i : O) (hi : i∈J) : -(3843/1000)≤g (i+1)+h i:=by
    have f:=(good (i+1)).2 false;simpa only [g,h,fee,bareFee,Bool.false_eq_true,ite_false] using f.le
  have cancel : (∑ i∈J,(l i+h i))=0:=by
    apply Finset.sum_eq_zero;intro i hi
    have a':=(source_fixed R M cap apart measured i).1
    have b':=(source_fixed R M cap apart measured (i+1)).1
    have eq : S (i+1)=S i:=congrArg (fun j=>p d (v j)) (same i hi).symm
    have cc : 0<orient (X (i+1)) (X (i+1+1)) (S (i+1)):=b'.2
    have sb : 0<orient (X (i+1)) (X (i+1+1)) (S i):=eq ▸ cc
    have geo:=middle a'.1 b'.1 a'.2 sb
    dsimp only [l,h,correction];rw [eq];linarith only [geo]
  have bound:=sum_prices dis (fun i=>(good i).1.le) a b cancel
  rw [num] at bound;exact bound

theorem physical_ring {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m} (R : Reading A hb B)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (apart : Disjoint Q (positiveOwners d))
    (measured : Measured A) (roles : Marked (hb:=hb) A B) : Ring (hb:=hb) A B :=
  physical_ring_at R M cap apart measured roles

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
