module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B15.Central11
public import DiskCovering.N28.Lower.Classification.OriginalRings
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Classification.OriginalRings

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Central11.Census
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨86, "2d 7bj9iqiws1gyg2yb6 7bj9iqiws1gyg4coi 7bj9iqiws1ix78t9u 7bj9iqizjfdms2pf6 7bj9mm4las9eymvci 7bj9mm4las9eyo9pu 7bj9mm4lasbdpsqb6 7bj9mm4o1s4znqrsi 7bj9mm4o2644jgrhu 7bj9mm4o2644ji5v6 7bj9mm4o26630n19u 7bj9mm4o2663al836 7bj9mm4o2663ammgi 7bj9mm4o2663ammnl 7bj9mm4o2663kjewi 7bj9mm4o2663kkt9u 7bj9mm4o2663kktgx 7bj9mm4o2k39f6r76 7bj9mm4o2k39f85ki 7bj9mm4o2k586cm5u 7bj9mm4o2k58g9elu 7bj9mm4o2k58gasz6 7bj9mmo81anb37h9u 7bj9mmo81ap9udc8i 7bj9mmoasojzf78du 7bj9mmoat2j4ax836 7bj9mmoat2j4ku0j6 7bj9mmoat2j4kvewi 7bk13gpa2jue3roz6 7bk13gpa2juedpvsi 7bk13gpa2juedra5u 7bk13gpa2jwd4ucdu 7bk13gpctxp3yjrxu 7bk17caylamumbm0i 7bk17caylamuw9stu 7bk17caylamuwb776 7bk17caylaotne9f6 7bk17caylaotnfnsi 7bk17cb1caifbfigi 7bk17cb1caifldp9u 7bk17cb1cohk75i5u 7bk17cb1cohkh3oz6 7bk17cb1cohkh53ci 7bk17cb1cojiy9yr6 7bk17cb1cojj885ki 7bk17cb1cojj89jxu 7bk17cb1cojji6cdu 7bk17cb1cojji7qr6 7bk17cb1d2gpctooi 7bk17cb1d2gpcv31u 7bk17cb1d2io3y59u 7bk17cb1d2io3zjn6 7bk17cb1d2iodwc36 7bk17cb1d2kmv408i 7bk17culbt0r0uer6 7bk17culbt0r0vt4i 7bk17culbt2pryvci 7bk17cuo36vgbq436 7bk17cuo36vgloawi 7bk17cuo36vglpp9u 7bk17cuo36xfcsrhu 7bk17cuo36xfcu5v6 7bk17cuo36xfmqyb6 7bk17cuo3kulhealu 7bk17cuo3kwk8ir76 7bk17cuo3kwkigy0i 7bk17cuquks57kugi 7bk17cuquyr9tcnci 7bk1b7wpvtb4mi2b6 7bk1b8gclxnx487xu 7bk1b8gclxpvvcoj6 7h04lhlhby863bw36 7h04lhlhby863dagi 7h04lhlhbya4ugcoi 7h04lhlk3c2vo5s8i 7h04lhlk3c2vo76lu 7h04lhlk3c4ufa8tu 7h04lhlk3c4ufbn76 7h04li56tugrsqe5u 7h04li56tuiqjuur6 7h04li56tuiqjw94i 7h04li56tuiqtufxu 7h04li56u8hvfkugi 7h04li56u8hvfm8tu 7h04pdqvczaby65v6"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 85 := by native_decide

private theorem slice0 : slice 15 11 0 route = true := by native_decide
private theorem slice1 : slice 15 11 1 route = true := by native_decide
private theorem slice2 : slice 15 11 2 route = true := by native_decide
private theorem slice3 : slice 15 11 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 15 11 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=15) (hk : A.rim.size=11)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    (triple : (word A (Classification.AnnularOrbit.base A hk)).count 3≤1)
    : ∃ (rev : Bool) (S : Reading 11 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (fun _ => triple) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim (Classification.OriginalRings.original_15_11 A hb hQ ho hn hu.le S
      (present_mem id priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B15.Central11.Census
