module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B15.Central10
public import DiskCovering.N28.Lower.Classification.OriginalRings
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Classification.OriginalRings

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Central10.Census
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨21, "k 112963ht9i4kvuwi 112963ht9i4uu1pu 112963ht9i4uvg36 112963htnh9qk1f6 112963htnh9qlfsi 11296n4jrw0pggtu 11296n4jrw0zenn6 11296n4k5v5l6gj6 11296n4k5v5v4nci 11ttw9v3rvkiisdu 11ttw9v3rvksgz76 11ttw9v3rvksidki 11ttw9v45upo6ywi 11ttwthua9gn3eb6 11ttwthua9gx1l4i 11ttwthuo8lite0i 11ttwthuo8lsrktu 11ttwthuo8lssz76 11ttwthuoakjw1f6 11txsf94sxqnb8z6"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 20 := by native_decide

private theorem slice0 : slice 15 10 0 route = true := by native_decide
private theorem slice1 : slice 15 10 1 route = true := by native_decide
private theorem slice2 : slice 15 10 2 route = true := by native_decide
private theorem slice3 : slice 15 10 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 15 10 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=15) (hk : A.rim.size=10)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    (triple : (word A (Classification.AnnularOrbit.base A hk)).count 3≤1)
    : ∃ (rev : Bool) (S : Reading 10 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (fun _ => triple) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim (Classification.OriginalRings.original_15_10 A hb hQ ho hn hu.le S
      (present_mem id priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B15.Central10.Census
