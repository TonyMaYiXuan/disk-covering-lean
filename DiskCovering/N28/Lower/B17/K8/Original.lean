module

public import DiskCovering.N28.Lower.B17.K8.AnnulusChecks

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightAnnulus
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def singles := (Finset.univ.filter (fun i=>A.advance i=1)).card

private theorem count_ofFn {k : Nat} (g : Fin k → Nat) (v : Nat) :
    (List.ofFn g).count v=(Finset.univ.filter (fun j=>g j=v)).card :=by
  rw [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    simp only [beq_iff_eq, Nat.add_comm]

theorem multiplicity {k rev} (S : Reading k A.rim.size rev) :
    (word A S).count 1=singles A :=by
  rw [word,count_ofFn,singles,Finset.card_filter,Finset.card_filter]
  exact S.map.sum_comp (fun i=>if A.advance i=1 then 1 else 0)

/-- In the original uncut annulus one or two single-step fans are impossible.
The deep star selected inside this very twelve-face patch pays both caps. -/
theorem original (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (n : singles A=1 ∨ singles A=2) : False :=by
  apply consume A h17 h8 Q ho hu hn hp checked
  simpa only [multiplicity] using n

end
end DiskCovering.N28.Lower.B17.K8.EightAnnulus
