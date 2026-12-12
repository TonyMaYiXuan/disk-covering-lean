module

public import DiskCovering.N29.Lower.B18.MixedAngular

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
open Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph
open scoped BigOperators Classical
noncomputable section

attribute [local irreducible] elimination filled gram angular radialCheck

theorem impossible {n : ℕ} (t : Fin 648) (ok : verified t=true) (d : Fin n→Point) (o : Fin 9→Fin n)
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (network : Network (support t) d o (faces t)) : False := by
  obtain ⟨w,z,tips,pos,wind,cap,window,rods,foot⟩ := network
  let c := grouped (repeatMask t) (d ∘ o) w
  let V (i : Port t) := radial (d (o (start (repeatMask t) i)))
  unfold verified at ok
  obtain ⟨both,angle⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨gramOK,radial⟩ := Bool.and_eq_true_iff.mp both
  unfold gram at gramOK
  have raw := Energy.Graph.BoundaryGramResponse.check_sound _ _ _ gramOK z
  simp only [graph_cast,networkEnergy_edgeNetwork] at raw
  change weightedEnergy (terminalPair t) (fun p => (cond t (elimination t) p:ℝ)) z≤
    weightedEnergy (originalEdges t) (fun e => (weight t e:ℝ)) z at raw
  have high := paid t radial d o V (fun _ => rfl) (fun i => range _) c foot cap
  have lo := angle_sound t c pos wind window angle
  have energy : weightedEnergy (originalEdges t) (fun e => (weight t e:ℝ)) z≤
      ∑ e,(weight t e:ℝ)*bill (support t) d o e :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (rods e) (by unfold weight; positivity))
  have pair : weightedEnergy (terminalPair t) (fun p => (cond t (elimination t) p:ℝ)) z =
      ∑ p : Fin 36,(cond t (elimination t) p:ℝ)*sqDist (anchor (extPoint c (portData.get p).1)) (anchor (extPoint c (portData.get p).2)) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro p _
    have first : z (terminalPair t p).1=anchor (extPoint c (portData.get p).1) := by
      change z (term (support t) (sourceIndex (portData.get p).1 : Port t))=_
      exact tips (sourceIndex (portData.get p).1 : Port t)
    have second : z (terminalPair t p).2=anchor (extPoint c (portData.get p).2) := by
      change z (term (support t) (sourceIndex (portData.get p).2 : Port t))=_
      exact tips (sourceIndex (portData.get p).2 : Port t)
    rw [first,second]
  rw [pair] at raw
  linarith only [lo,raw,energy,high]

theorem original_probe {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (physical : Network (support probe) d o (faces probe)) : False :=
  impossible probe probe_checked d o range physical

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
