module

public import DiskCovering.N29.Lower.B15.JoinedPairExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice B16.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def AllFans (P : ShellPatch (positiveOwners d) Q D.labels.1) (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size) : Prop :=
  ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
    requiredAt (count B 2)≤(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i))

theorem all_fans (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14)
    (sizes : P.size=10 ∨ P.size=11 ∨ P.size=12) (measured : Measured A) (real : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A B) :
    AllFans P B := by
  have marked:=original_at M (cover_radius_pos M.covering) R aut.nonowners real (le_refl (count B 2))
  have ring:=physical_ring_at R M cap aut.nonowners measured marked
  intro T pos
  have h:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.central_from P aut hn hb hq (ordinaryCycle sizes) T _
    (remainder_at R M cap aut.nonowners measured ring T pos)
  change fanFloor (count B 2)+2*(3141592/1000000)*(99/8+77/100)≤_
  linarith only [h,Real.pi_gt_d6]

theorem plain_upper (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (cyc : AnnularPrice.Cluster.Frame P.size) {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size} (bill : AllFans P B) :
    requiredAt (count B 2)≤((26-P.size:ℕ):ℝ)*(13/10)+(P.size:ℝ)*(2743/5000) := by
  have h:=charged_from (rate:=0) (fixed:=13/10) (perSlot:=2743/5000) (perMark:=0) P aut M hn hb hq
    bill (∅ : Finset (Fin n)) (Finset.empty_subset _) (fun T pos f fm=>by
      simpa only [zero_mul,mul_zero,add_zero,clusterUnit,Rat.cast_div,Rat.cast_ofNat] using
        cluster_cost P aut M cap T pos cyc f fm)
  simpa only [zero_mul,mul_zero,add_zero] using h

theorem required_mono {i j : ℕ} (h : i≤j) : requiredAt i≤requiredAt j:=by
  have n : (i:ℝ)≤j:=by exact_mod_cast h
  dsimp [requiredAt,fanFloor];linarith only [n]

/-- At size twelve, at least three zero-advance sites would force six true
double fans. Their charge exceeds the total cost of all fourteen central faces
and their twelve original shell slots. Every physical deep star has at least six faces. -/
theorem twelve_limits (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size} (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (size : P.size=12) (R : Reading A hb B) (live : 1≤count B 0) (bill : AllFans P B) :
    count B 0≤2 ∧ ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,6≤(neighbors D.labels.1 x).card := by
  have cyc:=ordinaryCycle (Or.inr (Or.inr size))
  have num:=(R.twelve size).2.1
  have cost:=plain_upper P aut M cap hn hb hq cyc bill
  have rooms : ((26-P.size:ℕ):ℝ)*(13/10)+(P.size:ℝ)*(2743/5000)=30979/1250:=by rw [size];norm_num
  rw [rooms] at cost
  constructor
  · by_contra! high
    have demand:=required_mono (show 6≤count B 2 by omega)
    norm_num [requiredAt,fanFloor] at demand cost
    linarith only [cost,demand]
  · intro x deep
    have base:=required_mono (show 4≤count B 2 by omega)
    have src (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) := base.trans (bill T pos)
    have amount:=K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.budget_from P aut M cap hn hb hq cyc src deep
    rw [size] at amount;norm_num [requiredAt,fanFloor] at amount
    by_contra! small
    have deg : ((neighbors D.labels.1 x).card:ℝ)≤5:=by exact_mod_cast (by omega : (neighbors D.labels.1 x).card≤5)
    have nn : 0≤(exposed P x:ℝ):=Nat.cast_nonneg _
    linarith only [deg,nn,amount,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
