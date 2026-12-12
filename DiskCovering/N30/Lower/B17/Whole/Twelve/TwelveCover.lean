module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveTariffs

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveTariffs
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical

inductive Cover where
  | band (row : Row)
  | split (l r : Cover)

def Cover.check (C : Class) (lo hi : ℚ) : Cover → Bool
  | .band row => paid C lo hi row
  | .split l r =>
    let m:=(lo+hi)/2
    l.check C lo m && r.check C m hi

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem Cover.sound {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    {C : Class} (id : physical M P z o=C) (T : Cover) {lo hi : ℚ}
    (on : ownerRadius M o∈Set.Icc (lo:ℝ) (hi:ℝ)) (ok : T.check C lo hi=true) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  induction T generalizing lo hi with
  | band row => exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveTariffs.sound M P single o id row on ok
  | split l r ih jh =>
    rcases le_total (ownerRadius M o) ((((lo+hi)/2:ℚ):ℝ)) with left|right
    · exact ih ⟨on.1,left⟩ (Bool.and_eq_true_iff.mp ok).1
    · exact jh ⟨right,on.2⟩ (Bool.and_eq_true_iff.mp ok).2

def top (C : Class) : ℚ := if 0<C.n then min OneDeep.Eleven.Scalar.Q (4+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.E) else OneDeep.Eleven.Scalar.Q

theorem mount {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    {C : Class} (id : physical M P z o=C) (T : Cover) (ok : T.check C (OneDeep.Eleven.Scalar.Q-1) (top C)=true) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o :=
  Cover.sound M P single o id T (id ▸ owner_range_if M P z o single) ok

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveCover
