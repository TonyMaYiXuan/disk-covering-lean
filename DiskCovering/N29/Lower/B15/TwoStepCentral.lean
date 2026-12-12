module

public import DiskCovering.N29.Lower.B15.TwoStepComplement
public import DiskCovering.N29.Lower.B15.K12.JoinedChords
public import DiskCovering.N29.Lower.B15.DeepNegativeExit
meta import DiskCovering.N29.Lower.B15.TwoStepComplement
meta import DiskCovering.N29.Lower.B15.K12.JoinedChords
meta import DiskCovering.N29.Lower.B15.DeepNegativeExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice B16.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem ordinaryCycle {k : ℕ} (sizes : k=10 ∨ k=11 ∨ k=12) : AnnularPrice.Cluster.Frame k := by
  rcases sizes with h|h|h
  · exact Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame h
  · exact AnnularPrice.Cluster.frame (Or.inl h)
  · subst k;unfold AnnularPrice.Cluster.Frame Function.Injective;native_decide

theorem central_price (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin P.size→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame P.size}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14)
    (sizes : P.size=10 ∨ P.size=11 ∨ P.size=12) (measured : Measured A) (ring : Ring (hb:=hb) A B)
    : Central P := by
  intro T pos
  have h:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.central_from P aut hn hb hq (ordinaryCycle sizes) T _
    (remainder R M cap aut.nonowners measured ring T pos)
  change fanFloor (15-P.size)+2*Real.pi*(99/8+77/100)≤
    (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i)) at h
  change fanFloor (15-P.size)+2*(3141592/1000000)*(99/8+77/100)≤_
  linarith only [h,Real.pi_gt_d6]

/-- The same charged original faces restrict the degrees of the physical deep
centres at all three possible shell sizes and the shell exposure at degree five. -/
def Sites (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,
    (P.size=10 → 4≤(neighbors D.labels.1 x).card ∧ (neighbors D.labels.1 x).card≤9) ∧
    (P.size=11 → 5≤(neighbors D.labels.1 x).card) ∧
    (P.size=12 → (neighbors D.labels.1 x).card=5 → exposed P x=0)

theorem physical_sites (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (central : Central P) : Sites P := by
  intro x deep
  have nn : 0≤(exposed P x:ℝ):=Nat.cast_nonneg _
  have lower (cyc : AnnularPrice.Cluster.Frame P.size) := K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.budget_from P aut M cap hn hb hq cyc central deep
  refine ⟨?_,?_,?_⟩
  · intro size
    have h:=lower (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame size)
    have j:=TwelveStar.Negative.budget_from P aut M cap hn hb hq (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame size) central deep
    rw [size] at h j
    norm_num [required,requiredAt,ringFloor,fanFloor] at h j
    constructor
    · by_contra! small
      have cast : ((neighbors D.labels.1 x).card:ℝ)≤3:=by exact_mod_cast (by omega : (neighbors D.labels.1 x).card≤3)
      linarith only [h,nn,cast,Real.pi_gt_d6]
    · by_contra! big
      have cast : 10≤((neighbors D.labels.1 x).card:ℝ):=by exact_mod_cast (by omega : 10≤(neighbors D.labels.1 x).card)
      linarith only [j,cast,Real.pi_lt_d6]
  · intro size
    have h:=lower (AnnularPrice.Cluster.frame (Or.inl size))
    rw [size] at h;norm_num [required,requiredAt,ringFloor,fanFloor] at h
    by_contra! small
    have cast : ((neighbors D.labels.1 x).card:ℝ)≤4:=by exact_mod_cast (by omega : (neighbors D.labels.1 x).card≤4)
    linarith only [h,nn,cast,Real.pi_gt_d6]
  · intro size degree
    have h:=lower (ordinaryCycle (Or.inr (Or.inr size)))
    rw [size,degree] at h;norm_num [required,requiredAt,ringFloor,fanFloor] at h
    by_contra bad
    have cast : 1≤(exposed P x:ℝ):=by exact_mod_cast (by omega : 1≤exposed P x)
    linarith only [h,cast,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
