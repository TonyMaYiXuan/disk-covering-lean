module

public import DiskCovering.N29.Lower.B15.TwoStepCentral

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice B16.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def JointSites (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∀ Z⊆Q\shell Q (positiveOwners d) D.labels.1,
    (P.size=10 → (Z.card=2 → 9≤degreeSum D.labels.1 Z) ∧
      (Z.card=3 → 15≤degreeSum D.labels.1 Z) ∧
      (Z.card=4 → 21≤degreeSum D.labels.1 Z ∧ degreeSum D.labels.1 Z≤29)) ∧
    (P.size=11 → (Z.card=2 → 10≤degreeSum D.labels.1 Z) ∧ (Z.card=3 → 16≤degreeSum D.labels.1 Z))

theorem joint_sites (P : ShellPatch (positiveOwners d) Q D.labels.1) (aut : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hq : Q.card=14) (central : Central P) : JointSites P := by
  intro Z take
  have leg (k h l : ℕ) (size : P.size=k) (count : Z.card=l) (cyc : AnnularPrice.Cluster.Frame P.size)
      (arith : ((26-k:ℕ):ℝ)*(1399/1000)+(k:ℝ)*(4991/10000)+(h:ℝ)*(682/1000)<
        required k+(66/100)*(2*(3141592/1000000))*(l:ℝ)) : h+1≤degreeSum D.labels.1 Z := by
    have bill:=charged_from P aut M hn hb hq central Z take (fun T pos f fm=>marked_face P aut M cap T pos cyc Z take fm)
    rw [size,count] at bill
    by_contra! short
    have cast : (degreeSum D.labels.1 Z:ℝ)≤h:=by exact_mod_cast (by omega : degreeSum D.labels.1 Z≤h)
    have pi:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (Nat.cast_nonneg l : 0≤(l:ℝ))
    nlinarith only [bill,arith,cast,pi]
  refine ⟨?_,?_⟩
  · intro size
    let cyc:=ordinaryCycle (Or.inl size)
    refine ⟨fun c=>leg 10 8 2 size c cyc (by norm_num [required,requiredAt,ringFloor,fanFloor]),
      fun c=>leg 10 14 3 size c cyc (by norm_num [required,requiredAt,ringFloor,fanFloor]),?_⟩
    intro c
    refine ⟨leg 10 20 4 size c cyc (by norm_num [required,requiredAt,ringFloor,fanFloor]),?_⟩
    have bill:=charged_from P aut M hn hb hq central Z take (fun T pos f fm=>TwelveStar.JointHigh.invoice P aut M cap T pos cyc Z take fm)
    rw [size,c] at bill;norm_num [required,requiredAt,ringFloor,fanFloor] at bill
    by_contra! many
    have cast : 30≤(degreeSum D.labels.1 Z:ℝ):=by exact_mod_cast (by omega : 30≤degreeSum D.labels.1 Z)
    linarith only [bill,cast,Real.pi_lt_d6]
  · intro size
    let cyc:=ordinaryCycle (Or.inr (Or.inl size))
    exact ⟨fun c=>leg 11 9 2 size c cyc (by norm_num [required,requiredAt,ringFloor,fanFloor]),
      fun c=>leg 11 15 3 size c cyc (by norm_num [required,requiredAt,ringFloor,fanFloor])⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
