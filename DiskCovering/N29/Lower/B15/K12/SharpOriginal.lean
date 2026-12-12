module

public import DiskCovering.N29.Lower.B15.K12.SharpCharts
public import DiskCovering.N29.Lower.B15.Four.RepairExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab (Paid chordDomain marked ordinaryCycle owner remainder_of search_sound source_fixed sum_prices_at)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep (MarkedAt bareFee bare_bound cancel common_circle correction fee middle original_at radialFloor)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O Reading count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Rod (orient)
open Geometry.Basic (length vsub)
open Exact.Interval Geometry.Basic.VectorAngle DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice B16.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def Priced (a b s : Point) := -(38961/10000)<bareFee a b s ∧ ∀ ep,-(38362/10000)<fee a b s ep

theorem original_fixed {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (i : O) : Priced (owner D hb i) (owner D hb (i+1)) (p d (v (B.side i))) := by
  let a:=owner D hb i;let b:=owner D hb (i+1);let s:=p d (v (B.side i))
  obtain ⟨⟨ray,up⟩,triangle,H⟩:=source_fixed R M cap apart measured i
  have dl:=(common_circle up triangle).2.2.1
  have price : Paid (angle a b) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)):=by
    obtain ⟨j,turn⟩ := place H.angle.1.le H.angle.2
    exact search_sound H dl turn (F:=chordDomain)
      ⟨by norm_num [chordDomain];exact H.phase.1,by norm_num [chordDomain];linarith only [H.phase.2,Real.pi_lt_d6]⟩
      46 (charts j)
  refine ⟨price.1.trans_le (bare_bound ray up triangle),?_⟩
  intro ep
  exact (show -(38362/10000:ℝ)<DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.lower a b by unfold DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.lower radialFloor;linarith only [price.2]).trans_le
    (DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.measured ray up triangle ep)

theorem physical_ring_at {k : ℕ} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m} (R : Reading A hb B)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (apart : Disjoint Q (positiveOwners d))
    (measured : Measured A) (roles : MarkedAt k (hb:=hb) A B) : -(38961/10000)*(15-2*(k:ℝ))-(38362/10000)*(2*(k:ℝ)) ≤
      ∑ j : O, bareFee (owner D hb j) (owner D hb (j+1)) (p d (v (B.side j))) := by
  obtain ⟨J,num,dis,same,_⟩:=roles
  let X:=owner D hb;let S:=fun i : O=>p d (v (B.side i))
  let g : O→ℝ:=fun i=>bareFee (X i) (X (i+1)) (S i)
  let l : O→ℝ:=fun i=>(7/20)*correction (X i) (X (i+1)) (S i)
  let h : O→ℝ:=fun i=>(7/20)*correction (X (i+1+1)) (X (i+1)) (S (i+1))
  have good (i : O) : Priced (X i) (X (i+1)) (S i):=original_fixed R M cap apart measured i
  have a (i : O) (hi : i∈J) : -(38362/10000)≤g i+l i:=by
    have f:=(good i).2 true;simpa only [g,l,fee,bareFee,ite_true] using f.le
  have b (i : O) (hi : i∈J) : -(38362/10000)≤g (i+1)+h i:=by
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
  have bound:=sum_prices_at (-(38961/10000)) (-(38362/10000)) dis (fun i=>(good i).1.le) a b cancel
  rw [num] at bound;linarith only [bound]

def lower : ℝ := -(38961/10000)*5-(38362/10000)*10+2*(3141592/1000000)*(99/8+77/100)

def demand (k : ℕ) : ℝ := -(38961/10000)*(15-2*(k:ℝ))-(38362/10000)*(2*(k:ℝ))+
  2*(3141592/1000000)*(99/8+77/100)

theorem budget_at (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14)
    (sizes : P.size=10 ∨ P.size=11 ∨ P.size=12) {k : ℕ} (marked : k≤count B 2) (measured : Measured A) (real : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A B)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    demand k ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)) := by
  have roles := original_at M (cover_radius_pos M.covering) R aut.nonowners real marked
  have ring := physical_ring_at R M cap aut.nonowners measured roles
  have b := Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.central_from P aut hn hb hq (ordinaryCycle sizes) T _
    (remainder_of R M cap aut.nonowners measured ring T pos)
  unfold demand
  linarith only [b,Real.pi_gt_d6]

theorem budget (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14)
    (size : P.size=12) (zero : count B 0=2) (measured : Measured A) (real : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A B)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    lower ≤ (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)) := by
  have n2 := (R.twelve size).2.1
  have count5 : 5≤count B 2 := by omega
  have bound := budget_at P aut R M cap hn hq (Or.inr (Or.inr size)) count5 measured real T pos
  norm_num [demand,lower] at bound ⊢
  exact bound

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
