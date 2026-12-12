module

public import DiskCovering.N29.Lower.B15.DoubleOriginal
meta import DiskCovering.N29.Lower.B15.DoubleOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenDouble
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow Orientation PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt owner_domain_at)
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked : ∀ j : Fin 64,run (dual j) (band j) dDomain 40=true := by native_decide

noncomputable section
theorem original {n k : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenOuter.Outside D Q)
    (hk : k=10) (count : (onBlock D.labels.1 Q).card=14) (roles : K10.Classification.FifteenTen.Roles o)
    (conePaid : ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d y)
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    ∀ z∈DiskCovering.N29.Lower.B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card=6 := by
  rcases roles with inj|⟨z,used,dbl,eight,solo⟩
  · exact DiskCovering.N29.Lower.B15.Classification.FifteenDistinct.degree M A W hu hb L G forward outer hk count inj disk
  have hr : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu;norm_num [scale];linarith
  obtain ⟨i,_,oi⟩ := Finset.mem_image.mp used
  have own : z∈positiveOwners d := oi ▸ L.2.2.1 i
  have domain : Contains vDomain (radialAt scale d z) := by
    simpa [vDomain,Contains] using owner_domain_at (show (0:ℝ)≤scale by norm_num [scale]) M hr own
  obtain ⟨j,hj⟩ := bandCover domain
  exact DiskCovering.N29.Lower.B15.Classification.FifteenDistinct.degree_of_area M A hu outer count disk
    (lt_trans (by norm_num : (899/50:ℝ)<8991/500)
      (area M W hu hb L G (DiskCovering.N29.Lower.B15.Classification.FifteenTen.positive hk forward) conePaid z used dbl eight solo ⟨j,hj,checked j⟩))
end
end DiskCovering.N29.Lower.B15.Classification.FifteenDouble
