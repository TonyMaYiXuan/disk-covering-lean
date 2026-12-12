module

public import DiskCovering.N30.Lower.Classification.TwoFanProjection
public import DiskCovering.N30.Lower.Classification.TwoFanMarking
public import DiskCovering.N30.Lower.Classification.TwoFan.ShortFan

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanResidual
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanWords
open DiskCovering.N30.Lower.Classification.TwoFanProjection TwoFan.Prices
open scoped BigOperators Classical
noncomputable section

/-- The physical nine-shell two-deep diagram has no ear. The two fan lengths
are at least three, on the very same two-deep edge and the same nine shell vertices. -/
def LongFans {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∃ (S : Spine M.diagram (originalBlock M.root)) (P : Data M.diagram.center (originalBlock M.root))
      (T : Tour S P 9) (W : Word T),
    (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P i) (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size i)))=1 ∧
      3≤W.length ∧ W.length≤6 ∧ Marking P T.size_eq T.base (zeroFace W.start W.length)

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) : LongFans M := by
  obtain ⟨S,P,hw,h⟩ := DiskCovering.N30.Lower.Classification.TwoFanWords.physical M hN
  have hU := M.diagram.rho_lt.trans radius_lt_upperRadius
  rcases h with ⟨T,⟨W⟩⟩ | ⟨T,⟨W⟩⟩
  · have H : Marking P T.size_eq T.base (zeroFace W.start W.length) := DiskCovering.N30.Lower.Classification.TwoFanMarking.zero T W
    have no_short (p : Fin 2) (heq : W.length=shortFanLength p) : False := by
      have H' : Marking P T.size_eq T.base (zeroFace W.start (shortFanLength p)) := heq ▸ H
      obtain ⟨z,φ,g,hu,hs,ha,hl⟩ := installed P T.size_eq T.base hU hw H'
      exact short_zero_excluded W.start p z φ g hu hs ha hl
    have h₂ : W.length≠2 := no_short 0
    have h₇ : W.length≠7 := no_short 1
    have hL := W.two_le
    have hR := W.room
    exact ⟨S,P,T,W,hw,by omega,by omega,H⟩
  · obtain ⟨p,_,hp⟩ := DiskCovering.N30.Lower.Classification.TwoFanMarking.one T W
    exact False.elim (one_ear P T.size_eq T.base hU hw (a:=W.start) (p:=p) hp)

end
end DiskCovering.N30.Lower.Classification.TwoFanResidual
