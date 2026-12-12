module

public import DiskCovering.N29.Lower.B15.JointHighFaces
meta import DiskCovering.N29.Lower.B15.JointHighFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (invoice)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Limits (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∀ Z⊆Q\shell Q (positiveOwners d) D.labels.1,
    (P.size=12 → Z.card=2 → degreeSum D.labels.1 Z≤15) ∧
    (P.size=11 → (Z.card=2 → degreeSum D.labels.1 Z≤16) ∧ (Z.card=3 → degreeSum D.labels.1 Z≤22)) ∧
    (P.size=10 → (Z.card=2 → degreeSum D.labels.1 Z≤17) ∧ (Z.card=3 → degreeSum D.labels.1 Z≤23) ∧
      (Z.card=4 → degreeSum D.labels.1 Z≤30))

theorem original (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hb : (positiveOwners d).card=15) (hq : Q.card=14) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : Limits P:=by
  intro Z take
  have bound (cycle : AnnularPrice.Cluster.Frame P.size) :=
    charged_budget P A M coarse cap hn hb hq cycle noOOO Z take
      (fun T pos _ fm=>invoice P A M cap T pos cycle Z take fm)
  have twelve (size : P.size=12) : AnnularPrice.Cluster.Frame P.size:=size.symm ▸
    (by unfold AnnularPrice.Cluster.Frame Function.Injective;native_decide : AnnularPrice.Cluster.Frame 12)
  have restrict (k l h : ℕ) (size : P.size=k) (cards : Z.card=l) (cycle : AnnularPrice.Cluster.Frame P.size)
      (arithmetic : ((26-k:ℕ):ℝ)*(1374/1000:ℝ)+(k:ℝ)*(602/1000)+((h:ℝ)+1)*(-681/1000)<
        241419011/10000000+(-66/100)*(2*(3141593/1000000))*(l:ℝ)) : degreeSum D.labels.1 Z≤h := by
    have raw:=bound cycle
    rw [size,cards] at raw
    by_contra! bad
    have more : (h:ℝ)+1≤degreeSum D.labels.1 Z:=by exact_mod_cast (show h+1≤degreeSum D.labels.1 Z by omega)
    have pi:=mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (Nat.cast_nonneg l : 0≤(l:ℝ))
    nlinarith only [raw,arithmetic,pi,more]
  refine ⟨fun s c=>restrict 12 2 15 s c (twelve s) (by norm_num),?_,?_⟩
  · intro s
    exact ⟨fun c=>restrict 11 2 16 s c (frame (Or.inl s)) (by norm_num),
      fun c=>restrict 11 3 22 s c (frame (Or.inl s)) (by norm_num)⟩
  · intro s
    exact ⟨fun c=>restrict 10 2 17 s c (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame s) (by norm_num),
      fun c=>restrict 10 3 23 s c (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame s) (by norm_num),
      fun c=>restrict 10 4 30 s c (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.ten_frame s) (by norm_num)⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
