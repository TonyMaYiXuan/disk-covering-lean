module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveNear
public import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.OwnerPrices.Block000
public import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.OwnerPrices.Block001
public import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.OwnerPrices.Block002

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePayments
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup
open scoped Classical
noncomputable section

private theorem listed (C : Class) (ok : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible C.nn C.ee C.mixed=true) :
    C=⟨0,0,1⟩ ∨ C=⟨0,0,2⟩ ∨ C=⟨0,1,0⟩ ∨ C=⟨0,1,1⟩ ∨ C=⟨0,1,2⟩ ∨ C=⟨1,0,0⟩ ∨ C=⟨1,0,1⟩ ∨ C=⟨1,0,2⟩ ∨ C=⟨1,1,1⟩ ∨ C=⟨1,1,2⟩ ∨ C=⟨2,0,0⟩ ∨ C=⟨2,0,1⟩ ∨ C=⟨2,0,2⟩ ∨ C=⟨2,1,1⟩ ∨ C=⟨0,2,2⟩ ∨ C=⟨0,0,3⟩ ∨ C=⟨0,0,4⟩ ∨ C=⟨0,1,3⟩ ∨ C=⟨1,0,3⟩ := by
  obtain ⟨a,b,c⟩:=C
  change DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible a b c=true at ok
  unfold DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible at ok
  split at ok <;> simp_all

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem pay {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    (ok : let C:=physical M P z o; DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eligible C.nn C.ee C.mixed=true) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  rcases listed (physical M P z o) ok with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice0.cover Certificates.OwnerPrices.TwelveOwnerPrice0.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice1.cover Certificates.OwnerPrices.TwelveOwnerPrice1.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes.exterior_owner M P z o (congrArg TwelveGroup.Class.nn h) (congrArg TwelveGroup.Class.ee h) (congrArg TwelveGroup.Class.mixed h)
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice3.cover Certificates.OwnerPrices.TwelveOwnerPrice3.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice4.cover Certificates.OwnerPrices.TwelveOwnerPrice4.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveNear.neighbor_owner M P z single o (congrArg TwelveGroup.Class.nn h) (congrArg TwelveGroup.Class.ee h) (congrArg TwelveGroup.Class.mixed h)
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice6.cover Certificates.OwnerPrices.TwelveOwnerPrice6.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice7.cover Certificates.OwnerPrices.TwelveOwnerPrice7.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice8.cover Certificates.OwnerPrices.TwelveOwnerPrice8.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice9.cover Certificates.OwnerPrices.TwelveOwnerPrice9.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice10.cover Certificates.OwnerPrices.TwelveOwnerPrice10.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice11.cover Certificates.OwnerPrices.TwelveOwnerPrice11.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice12.cover Certificates.OwnerPrices.TwelveOwnerPrice12.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice13.cover Certificates.OwnerPrices.TwelveOwnerPrice13.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice14.cover Certificates.OwnerPrices.TwelveOwnerPrice14.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice15.cover Certificates.OwnerPrices.TwelveOwnerPrice15.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice16.cover Certificates.OwnerPrices.TwelveOwnerPrice16.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice17.cover Certificates.OwnerPrices.TwelveOwnerPrice17.checked
  · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover.mount M P single o h Certificates.OwnerPrices.TwelveOwnerPrice18.cover Certificates.OwnerPrices.TwelveOwnerPrice18.checked

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePayments
