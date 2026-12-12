module

public import DiskCovering.N30.Lower.B17.Mothers.OneEarRing

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.OneEar
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B18.TwoEars B18.TwoEars.Endpoints Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- In a singly cut bare ring, fifteen ordinary originals cover the two endpoints
of the unique retained chord. Both of the rebates occur on those same originals. -/
theorem boundary (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (one : ears M.diagram=1) :
    19*Real.pi-15*2.3245-3.28+(∑f∈layer M.diagram (Q M.diagram) 1,H M.diagram f)+
      (∑f∈layer M.diagram (Q M.diagram) 0,area f upperRadius)≤∑f : M.diagram.Face,area f upperRadius:=by
  let D:=M.diagram
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨A⟩:=exists_cut D (mixed_span_seventeen D hb hm hU) M.root one
  have pos (z : Fin D.B) : 0≤value D z:=nonneg thresholds _
  have ordinary (j : Fin D.B) : 9.5*edgeTurn D j-2.3245≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
    linarith only [B18.TwoEars.Endpoints.ordinary D hU j,pos j,pos (N D j)]
  have marked (j z : Fin D.B) (side : z=j ∨ z=N D j) :
      9.5*edgeTurn D j-2.3245+value D z≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
    rcases side with h|h <;> rw [h] <;> linarith only [B18.TwoEars.Endpoints.ordinary D hU j,pos j,pos (N D j)]
  have h:=account D (1/2) (by norm_num) (value D) 9.5 2.3245 2.3245 3.28 ordinary marked
    (fun f j link=>B18.TwoEars.Endpoints.ear D hU f.property link) A hb
  change _+(∑f∈layer D (Q D) 1,H D f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤_ at h
  linarith only [h]

theorem core_floor (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (one : ears M.diagram=1)
    (whole : originalBlock M.root=Q M.diagram) :
    24.6843-(P.size:ℝ)*0.8224≤∑ f∈layer M.diagram (Q M.diagram) 3,area f upperRadius:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have bill:=boundary M hm hb one
  have ann:=annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]
  simp only [hl1,hl2,hnc] at ann
  dsimp only [H] at bill
  linarith only [layers D (fun f=>area f upperRadius),ann,bill,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.Mothers.OneEar
