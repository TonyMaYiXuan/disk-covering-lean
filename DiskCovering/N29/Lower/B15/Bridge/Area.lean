module

public import DiskCovering.N29.Lower.B15.DoubleAll
public import DiskCovering.N29.Lower.B15.SignedArea
meta import DiskCovering.N29.Lower.B15.DoubleAll
meta import DiskCovering.N29.Lower.B15.SignedArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeArea
open DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea (Budgets central whole)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow Orientation PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.Classification.EightPrice (radialAt owner_domain_at)
open scoped BigOperators Classical

def four : Model := ⟨fun x => (lowerPair 4 x).1,fun x => (lowerPair 4 x).2⟩
theorem four_sound : four.Sound := by
  constructor
  · intro x t lo le hi
    exact (lowerPair_sound 4 x lo (le.trans hi)).2.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) le)
  · intro x t lo le hi
    exact (lowerPair_sound 4 x (lo.trans le) hi).2.2.2.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      lo (by linarith [Real.pi_gt_three]) le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem first : four.run (DiskCovering.N29.Lower.B15.Classification.FifteenDistinct.tenPrice (112941/50000)) vDomain dDomain 36=true := by native_decide

noncomputable section
variable {n k : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n} {a : Lifts k}

theorem support_lower (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15)
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (hk : k=10) (roles : K10.Classification.FifteenTen.Roles o) (pos : ∀ i,0≤(a i).val)
    (pay : ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d y) :
    (8991/500:ℝ)<total d v := by
  rcases roles with inj|⟨z,used,dbl,eight,solo⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using DiskCovering.N29.Lower.B15.Classification.FifteenDistinct.area_from four four_sound (112941/50000) (8991/500) first
      (by norm_num [footCap]) hk M W hu hb L G pos inj
  obtain ⟨i,_,oi⟩ := Finset.mem_image.mp used
  have own : z∈positiveOwners d := oi ▸ L.2.2.1 i
  have hr : (scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu;norm_num [scale];linarith
  have domain : Contains vDomain (radialAt scale d z) := by
    simpa [vDomain,Contains] using owner_domain_at (show (0:ℝ)≤scale by norm_num [scale]) M hr own
  obtain ⟨j,hj⟩ := DiskCovering.N29.Lower.B15.Classification.FifteenDouble.bandCover domain
  exact DiskCovering.N29.Lower.B15.Classification.FifteenDouble.area M W hu hb L G pos pay z used dbl eight solo ⟨j,hj,DiskCovering.N29.Lower.B15.Classification.FifteenDouble.checked j⟩

theorem original (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (ct : (onBlock D.labels.1 Q).card=14)
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (low : (8991/500:ℝ)<total d v) (wall : whole D≤(41*(faceCap:ℝ)-119/100)*r^2) : Budgets D v := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  let F := onBlock D.labels.1 Q
  have mass := disk T
  unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at mass
  have centralSum : central d v=∑ f∈F,raw T d f := by
    rw [central,mass,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),raw,dite_eq_left fm]
  have caps := Finset.sum_le_sum (s:=F) (fun f hf => raw_cap T M.covering (Finset.mem_filter.mp hf).1)
  have cnt : F.card=14 := ct
  simp only [Finset.sum_const,cnt,nsmul_eq_mul,Nat.cast_ofNat] at caps
  have strict : 8991/500*r^2<central d v := by
    by_contra! fail
    apply (not_le.mpr low) (DiskCovering.N29.Lower.Classification.SharpShell.to_physical (by norm_num) M.covering.1 hu ?_)
    dsimp only [central] at fail
    linarith only [fail]
  exact ⟨strict,by rw [centralSum];linarith only [caps],wall,by linarith only [strict,wall]⟩
end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeArea
