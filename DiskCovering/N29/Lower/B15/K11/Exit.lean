module

public import DiskCovering.N29.Lower.B15.K11.AnnularWitness
public import DiskCovering.N29.Lower.B15.K11.DispatchPhysical
meta import DiskCovering.N29.Lower.B15.K11.AnnularWitness
meta import DiskCovering.N29.Lower.B15.K11.DispatchPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured original)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame Reading count)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem ear_nodes (b : Bool) (s j : Rings.S) :
    (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes (Dispatch.cycle (Dispatch.ear j))).image (Dispatch.toCore b s)=
      {CoreCensus.shellSite (spin b s j),CoreCensus.shellSite (spin b s (j+1)),
       CoreCensus.shellSite (spin b s (j+2))} :=
  (by native_decide : ∀ (b : Bool) (s j : Rings.S),
    (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes (Dispatch.cycle (Dispatch.ear j))).image (Dispatch.toCore b s)=
      {CoreCensus.shellSite (spin b s j),CoreCensus.shellSite (spin b s (j+1)),
       CoreCensus.shellSite (spin b s (j+2))}) b s j

/-- A full eleven-shell annulus on the original minimum selects an actual oriented
central disk and an invoice on the same shell and owner coordinates. -/
theorem eleven_exit (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (auto : Autonomous d mark r D.labels Q)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    {v o : Fin P.size→Fin n} (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (size : P.size=11) (core : Nonempty (CoreCensus.Placement D Q P size))
    (T : Frame P.size) (R : Reading A hb T)
    (angular : ∀ C : CoreCensus.Placement D Q P size,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.cutoff (count T 2)≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.ceiling C.index)
    (original : Rings.Residual (hb:=hb) A T)
    (whole : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(Responses.Wallet.full:ℝ)*r^2) : False := by
  obtain ⟨C⟩:=core
  obtain ⟨g,idx,f,a,B,U,s,c,price,word,sites,zeros,order,bij,inward,outward,switches,center,anchor,_⟩:=original size
  obtain ⟨G,_,labels⟩:=Rings.physical_geometry C auto A size B U f a c order inward center
  have limits:=R.eleven size
  have eligible : Dispatch.qualifies C.index (Rings.zeroes (Rings.gAt idx)) := by
    unfold Dispatch.qualifies
    rw [zeros,←limits.2.1]
    exact angular C
  have crown:=Rings.Witness.crown A Y M coarse f a B U s c word sites inward outward switches center anchor
    whole (Dispatch.central G M)
  apply Dispatch.reject G M hu crown price eligible (by rw [zeros];omega)
  rintro ⟨j,zero,face⟩
  have physical:=Dispatch.real_face G face
  rw [ear_nodes] at physical
  simp only [Finset.map_insert,Finset.map_singleton,←labels] at physical
  exact Rings.Witness.zero_ear A auto f a s c bij word sites j zero physical

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
