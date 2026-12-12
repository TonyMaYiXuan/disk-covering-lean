module

public import DiskCovering.N23.Lower.Residual.R1.FanSwitchResource
public import DiskCovering.N23.Lower.Classification.FanBandGeometry
public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonSound

@[expose] public section

/-! Signed winding on the actual eight-wheel with its one zero fan.
The two consecutive faces at that zero fan are combined before any
capacity is applied. The four remaining normal faces keep their own
arcs and phases, while the chosen three-fan keeps both endpoint phases. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords DiskCovering.N23.Lower.Residual.R1.FanSwitchWords
open DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D) (S : OriginStar D)

def wheelFace (hd : D.rootDegree = 8) (i : Fin 8) : NormalFace D S :=
  wheelNormalFace D S P.deep (hd.trans P.shell_card.symm) (P.rimIndex i)

def wheelNet (hd : D.rootDegree = 8) (η : ℝ) (i : Fin 8) : ℝ :=
  edgeTurn D S (P.wheelFace S hd i).val-η*edgePhase D S (P.wheelFace S hd i).val

theorem wheel_net_demand (hd : D.rootDegree = 8) {η : ℝ} (hη : 0 ≤ η) :
    1 ≤ (∑ i, P.wheelNet S hd η i)+2*η := by
  let e := (finCongr P.rim.symm).trans
    (fullWheelFaceEquiv D S P.deep (hd.trans P.shell_card.symm))
  have he := Equiv.sum_comp e (fun f : Face D S => edgeTurn D S f-η*edgePhase D S f)
  have hw := edgeTurn_sum D S (single_deep_shell_neighbors D S P.deep)
  have hp := mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη
  change (∑ i, P.wheelNet S hd η i) =
    ∑ f : Face D S, (edgeTurn D S f-η*edgePhase D S f) at he
  rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,hw]
  linarith only [hp]

theorem wheel_net_normal (hd : D.rootDegree = 8) (k : Fin 8) :
    P.wheelNet S hd (183/1000) k ≤ (DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept : ℝ)-
      (123/100)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex k)) := by
  have hη : (183/1000 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10) := by norm_num
  have hcap := normal_capacity D S (P.wheelFace S hd k)
  have hi : normalIndex D S (P.wheelFace S hd k).val
      (P.wheelFace S hd k).property = P.rimIndex k :=
    wheelNormalFace_index D S P.deep (hd.trans P.shell_card.symm) (P.rimIndex k)
  rw [hi] at hcap
  have he := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (D.physical_arc (D.supportOwner (P.rimIndex k))) hη
    (edgePhase_mem D S (P.wheelFace S hd k).val)
  have hp := DiskCovering.N23.Lower.Geometry.FanSwitchCommonSound.normal_bound
    (D.physical_arc (D.supportOwner (P.rimIndex k)))
  have ht := edgeTurn_le_edgeView D S (P.wheelFace S hd k).val
  unfold wheelNet
  linarith only [hcap,he,hp,ht]

def zeroPair (hd : D.rootDegree = 8) (z : Fin 8) (hz : P.fan z = 0) : NormalPair D S where
  left := P.wheelFace S hd ((finRotate 8).symm z)
  right := P.wheelFace S hd z
  adjacent := by
    rw [wheelFace,wheelFace,wheelNormalFace_index,wheelNormalFace_index,
      P.rimIndex_next,Equiv.apply_symm_apply]
  repeated := by
    rw [wheelFace,wheelFace,wheelNormalFace_index,wheelNormalFace_index,
      ← P.rimIndex_previous]
    exact (D.fan_zero_iff_support_repeat P.outside (P.rimIndex z)).mp hz

theorem zeroPair_arc (hd : D.rootDegree = 8) (z : Fin 8) (hz : P.fan z = 0) :
    (P.zeroPair S hd z hz).arc = (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z)) := by
  have he := (P.zeroPair S hd z hz).repeated
  rw [Classification.StrictVoronoiCover.OriginEarStar.NormalPair.arc,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.owner,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.index,he]
  simp only [zeroPair,wheelFace,wheelNormalFace_index]

theorem zero_support (z : Fin 8) (hz : P.fan z = 0) :
    D.supportOwner (P.rimIndex ((finRotate 8).symm z)) =
      D.supportOwner (P.rimIndex z) := by
  rw [← P.rimIndex_previous]
  exact (D.fan_zero_iff_support_repeat P.outside (P.rimIndex z)).mp hz

theorem zeroPair_first (hd : D.rootDegree = 8) (z : Fin 8) (hz : P.fan z = 0) :
    (P.zeroPair S hd z hz).first =
      D.center (D.centralBoundary.vertex (P.rimIndex ((finRotate 8).symm z))) := by
  simp only [Classification.StrictVoronoiCover.OriginEarStar.NormalPair.first,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.index,zeroPair,wheelFace,wheelNormalFace_index]

theorem zeroPair_last (hd : D.rootDegree = 8) (z : Fin 8) (hz : P.fan z = 0) :
    (P.zeroPair S hd z hz).last =
      D.center (D.centralBoundary.vertex (P.rimIndex (finRotate 8 z))) := by
  simp only [Classification.StrictVoronoiCover.OriginEarStar.NormalPair.last,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.lastIndex,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.nextIndex,Classification.StrictVoronoiCover.OriginEarStar.NormalPair.index,
    zeroPair,wheelFace,wheelNormalFace_index,P.rimIndex_next,Equiv.apply_symm_apply]

private theorem rest_sum (z i : Fin 8)
    (hiz : i ≠ z) (hp : i ≠ (finRotate 8).symm z) (hn : i ≠ finRotate 8 z)
    (w : Fin 8 → ℝ) :
    (∑ k, w k) = (∑ k ∈ rest z i,w k)+
      w ((finRotate 8).symm z)+w z+w ((finRotate 8).symm i)+w i := by
  have hfinite : ∀ z i : Fin 8, i ≠ z → i ≠ (finRotate 8).symm z →
      i ≠ finRotate 8 z →
      (finRotate 8).symm z ≠ z ∧
      (finRotate 8).symm z ≠ (finRotate 8).symm i ∧
      (finRotate 8).symm z ≠ i ∧ z ≠ (finRotate 8).symm i ∧ z ≠ i ∧
      (finRotate 8).symm i ≠ i := by decide +kernel
  rcases hfinite z i hiz hp hn with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  rw [rest,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,h₀,h₁,h₂,h₃,h₄,h₅,or_false,not_false_eq_true]
  ring

theorem nonadjacent_demand (hd : D.rootDegree = 8)
    (z i : Fin 8) (hz : P.fan z = 0) (hi : P.fan i = 3)
    (hp : i ≠ (finRotate 8).symm z) (hn : i ≠ finRotate 8 z) :
    1 ≤ 2*(183/1000 : ℝ)+(123/100 : ℝ)*(5*(gapCap : ℝ)-1)+
      4*(DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept : ℝ)+(DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost : ℝ)+
      (edgeView D S (P.wheelFace S hd ((finRotate 8).symm i)).val-
        (183/1000)*edgePhase D S (P.wheelFace S hd ((finRotate 8).symm i)).val)+
      (edgeView D S (P.wheelFace S hd i).val-
        (183/1000)*edgePhase D S (P.wheelFace S hd i).val)+
      (123/100)*D.threeFanArc P.outside (P.rimIndex i) := by
  have hη : (183/1000 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10) := by norm_num
  have hsum := Finset.sum_le_sum (s := rest z i) (fun k _ => P.wheel_net_normal S hd k)
  have hf := DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.nonadjacent_facts
    (DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.nonadjacent_checked P.fan
      ⟨P.fan_sum,P.fan_le_three,P.zero_count_eq_one z hz⟩ z i hz hi hp hn)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hf.1] at hsum
  have hpair := (P.zeroPair S hd z hz).net_bound hη
  have hbound := DiskCovering.N23.Lower.Geometry.FanSwitchCommonSound.repeated_bound (P.zeroPair S hd z hz).physical_arc
  change edgeTurn D S (P.wheelFace S hd ((finRotate 8).symm z)).val+
    edgeTurn D S (P.wheelFace S hd z).val-(183/1000)*
      (edgePhase D S (P.wheelFace S hd ((finRotate 8).symm z)).val+
       edgePhase D S (P.wheelFace S hd z).val) ≤
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value (183/1000) (P.zeroPair S hd z hz).arc at hpair
  rw [P.zeroPair_arc] at hbound hpair
  have hresource := P.nonadjacent_original_resource z i hz hi hp hn
  have hw := P.wheel_net_demand S hd hη.1
  have hiz : i ≠ z := by intro he; rw [he,hz] at hi; norm_num at hi
  rw [rest_sum z i hiz hp hn] at hw
  have hleft := edgeTurn_le_edgeView D S (P.wheelFace S hd ((finRotate 8).symm i)).val
  have hright := edgeTurn_le_edgeView D S (P.wheelFace S hd i).val
  simp only [wheelNet,Nat.cast_ofNat] at hw hsum
  linear_combination hw + hsum + hpair + hbound + (123/100 : ℝ) * hresource + hleft + hright

private theorem flanking_rest_sum (z : Fin 8) (w : Fin 8 → ℝ) :
    (∑ k,w k) = (∑ k ∈ flankRest z,w k)+
      w ((finRotate 8).symm ((finRotate 8).symm z))+
      w ((finRotate 8).symm z)+w z+w (finRotate 8 z) := by
  have hfinite : ∀ z : Fin 8,
      (finRotate 8).symm ((finRotate 8).symm z) ≠ (finRotate 8).symm z ∧
      (finRotate 8).symm ((finRotate 8).symm z) ≠ z ∧
      (finRotate 8).symm ((finRotate 8).symm z) ≠ finRotate 8 z ∧
      (finRotate 8).symm z ≠ z ∧ (finRotate 8).symm z ≠ finRotate 8 z ∧ z ≠ finRotate 8 z := by
    decide +kernel
  rcases hfinite z with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  rw [flankRest,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,h₀,h₁,h₂,h₃,h₄,h₅,or_false,not_false_eq_true]
  ring

theorem flanking_demand (hd : D.rootDegree = 8) (z : Fin 8) (hz : P.fan z = 0)
    (hp : P.fan ((finRotate 8).symm z) = 3)
    (hn : P.fan (finRotate 8 z) = 3) :
    1 ≤ 2*(183/1000 : ℝ)+(123/100 : ℝ)*(3*(gapCap : ℝ)-1)+
      4*(DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept : ℝ)+
      (edgeView D S (P.wheelFace S hd ((finRotate 8).symm ((finRotate 8).symm z))).val-
        (183/1000)*edgePhase D S (P.wheelFace S hd ((finRotate 8).symm ((finRotate 8).symm z))).val)+
      (edgeView D S (P.wheelFace S hd (finRotate 8 z)).val-
        (183/1000)*edgePhase D S (P.wheelFace S hd (finRotate 8 z)).val)+
      P.wheelNet S hd (183/1000) ((finRotate 8).symm z)+P.wheelNet S hd (183/1000) z+
      (123/100)*(D.threeFanArc P.outside (P.rimIndex ((finRotate 8).symm z))+
        D.threeFanArc P.outside (P.rimIndex (finRotate 8 z))-
          (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (P.rimIndex z))) := by
  have hsum := Finset.sum_le_sum (s := flankRest z) (fun k _ => P.wheel_net_normal S hd k)
  have hf := DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.flanking_facts
    (DiskCovering.N23.Lower.Residual.R1.FanSwitchWords.flanking_checked P.fan
      ⟨P.fan_sum,P.fan_le_three,P.zero_count_eq_one z hz⟩ z hz hp hn)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hf.1] at hsum
  have hresource := P.flanking_original_resource z hz hp hn
  have hw := P.wheel_net_demand S hd (by norm_num : (0 : ℝ) ≤ 183/1000)
  rw [flanking_rest_sum] at hw
  have hleft := edgeTurn_le_edgeView D S
    (P.wheelFace S hd ((finRotate 8).symm ((finRotate 8).symm z))).val
  have hright := edgeTurn_le_edgeView D S (P.wheelFace S hd (finRotate 8 z)).val
  simp only [wheelNet,Nat.cast_ofNat] at hw hsum ⊢
  linear_combination hw + hsum + (123/100 : ℝ) * hresource + hleft + hright

end
end DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
