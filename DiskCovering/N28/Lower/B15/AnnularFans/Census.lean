module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B15.AnnularFans
public import DiskCovering.N28.Lower.Classification.OriginalRings
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Classification.OriginalRings

@[expose] public section

namespace DiskCovering.N28.Lower.B15.AnnularFans.Census
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨1, "0"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "nine_shell_" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 0 := by native_decide

private theorem slice0 : slice 15 9 0 route = true := by native_decide
private theorem slice1 : slice 15 9 1 route = true := by native_decide
private theorem slice2 : slice 15 9 2 route = true := by native_decide
private theorem slice3 : slice 15 9 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 15 9 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=15) (hk : A.rim.size=9)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    (triple : (word A (Classification.AnnularOrbit.base A hk)).count 3≤1)
    : ∃ (rev : Bool) (S : Reading 9 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (fun _ => triple) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim (Classification.OriginalRings.original_15_9 A hb hQ ho hn hu.le S
      (present_mem id priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B15.AnnularFans.Census
