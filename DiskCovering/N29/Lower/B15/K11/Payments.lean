module

public import DiskCovering.N29.Lower.B15.K11.StarPatch
public import DiskCovering.N29.Lower.B15.TwoStepDemand
public import DiskCovering.N29.Lower.B15.ClusterTariff
public import DiskCovering.N29.Lower.Classification.AnnularSingleFace
public import DiskCovering.N29.Lower.B15.CutGeometry
public import DiskCovering.N29.Lower.B15.K11.Cap

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Eleven (no_four_or_five_chord)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)

open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped Classical BigOperators
noncomputable section

/-- Pay the four-face reduction using the annular charges on the same
oriented original patch. The remaining price input is its two-step demand. -/
theorem four_consecutive_faces_of_central_payment
    {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap : ℝ))
    (hn : n = 29) (hb : (positiveOwners d).card = 15) (hq : Q.card = 14) (size : P.size = 11)
    (noChord : ∀ e ∈ onBlock (diskEdges D.labels.1) Q,
      e ⊆ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) → e ∈ cyclicEdges P.vertices)
    (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) :
    ∃ (j : Fin 11) (x : Fin n), x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
      ∀ t : Fin 4,
        let i := finCongr size.symm (j + Fin.castLE (by decide) t)
        P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x} := by
  classical
  have all : Q ∪ positiveOwners d = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint A.nonowners, hq, hb, Finset.card_univ, Fintype.card_fin, hn])
  obtain ⟨T, pos⟩ := D.incidences.recurs.original_orientation M
  have demand := central T pos
  rw [congrArg DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.required size] at demand
  refine four_consecutive_priced_faces D M P size hq all A.nonowners noChord
    (pay T) (fun i => pay T (outerFace P i)) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.eleven_demand.trans demand) ?_ ?_ ?_
  · intro x _ f hf hx
    obtain ⟨real, sub⟩ := Finset.mem_filter.mp hf
    have disjoint : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr
      (fun v hv => Finset.disjoint_left.mp A.nonowners (sub hv))
    have same : pay T f = area T d f := by
      simp [pay, DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle, Finset.disjoint_iff_inter_eq_empty.mp disjoint]
    obtain ⟨domain, areaCap⟩ := DiskCovering.N29.Lower.Classification.OriginalArea.corner_cap (D:=D) T pos M cap real hx
    refine ⟨domain, ?_⟩
    rw [same]
    rw [Real.sin_two_mul] at areaCap
    nlinarith only [areaCap]
  · intro i
    have h := one_price T pos M cap (by norm_num [clusterRate]) cluster_single
      (f:=outerFace P i) (P.outside i) (s:=P.supporter i) (by simp [outerFace]) (P.genuine_owner i)
    norm_num [pay, clusterSingle] at h ⊢
    exact h
  · intro f hf
    simpa only [slots, clusterUnit, Rat.cast_div, Rat.cast_ofNat] using
      cluster_cost P A M cap T pos (DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.frame (Or.inl size)) f hf

/-- On the same oriented shell, the absence of a pure shell ear suffices for
the four-face reduction once every deep site has its five original neighbors. -/
theorem four_consecutive_faces_of_no_ear
    {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r ≤ (Root.cap : ℝ))
    (hn : n = 29) (hb : (positiveOwners d).card = 15) (hq : Q.card = 14) (size : P.size = 11)
    (winding : (∑ i, signedIncrement (d (P.vertices i))
      (d (P.vertices (finRotate P.size i)))) = 2*Real.pi)
    (degree : ∀ x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1),
      5 ≤ (Finset.univ.filter fun y => {x,y} ∈ diskEdges D.labels.1).card)
    (noEar : ∀ i, shellEar P i ∉ onBlock D.labels.1 Q)
    (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) :
    ∃ (j : Fin 11) (x : Fin n), x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
      ∀ t : Fin 4,
        let i := finCongr size.symm (j + Fin.castLE (by decide) t)
        P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x} := by
  have all : Q ∪ positiveOwners d = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint A.nonowners, hq, hb, Finset.card_univ, Fintype.card_fin, hn])
  have noChord := chordless_of_no_long_chord_or_ear D.incidences.recurs P size hq A.nonowners
    all degree (no_four_or_five_chord D P M W cap hb size winding) noEar
  exact four_consecutive_faces_of_central_payment P A M cap hn hb hq size noChord central

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
