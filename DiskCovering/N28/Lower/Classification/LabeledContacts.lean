module

public import DiskCovering.N28.Lower.Candidate.ChordBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.N28.Lower.Candidate.ChordBudget

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.CaseCover
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open DiskCovering.N28.Lower.Candidate
noncomputable section

/-- Concrete coordinates of the 113-rod pattern at the *smaller* radius.
A rotation/reflection about the disk origin and a permutation of labels are
allowed; radial truncation is tested against the same original labels. -/
structure Realization (d : Fin 28 → Point) (σ : ℝ) where
  z : Fin 71 → Point
  θ : Fin 16 → ℝ
  label : Equiv.Perm (Fin 28)
  center_norm : ∀ i, length (z (i.castLE (by decide))) = length (d (label i))
  anchors : ∀ v ∈ boundaryNodes, Candidate.Response.harmonicNodes θ v = z v
  chords : ∀ i, length (vsub (Candidate.ChordBudget.anchorsAt θ i)
    (Candidate.ChordBudget.anchorsAt θ (finRotate 16 i))) ≤ Candidate.ChordBudget.cap
  rod : ∀ e, length (vsub (z (rods e).1) (z (rods e).2)) ≤ σ

/-- The analytic bounds still needed at the exact angular realization.
The displacement compares with the isolated KKT root using the same rotation
as the labels. -/
def Estimates {d : Fin 28 → Point} {σ : ℝ} (Z : Realization d σ) : Prop :=
  0 ≤ targetVarianceGap rods criticalWeight (Candidate.Response.harmonicNodes Z.θ) radius (2/25) ∧
  ∃ δ : ℝ, δ ≤ 800000*upperRadius*(upperRadius-radius) ∧
    weightedEnergy rods criticalWeight (fun v => vsub (Z.z v) (criticalNodes v)) ≤
      upperRadius^2 - radius^2 + radius^2*δ ∧
    ∀ v ∈ boundaryNodes, length (vsub (Z.z v) (criticalNodes v)) ≤ Real.sqrt δ

theorem realization_bounds {d : Fin 28 → Point} {σ : ℝ}
    (Z : Realization d σ) (he : Estimates Z) : radius ≤ σ ∧ ∀ i, length (d i) < 24/25 := by
  obtain ⟨hv,δ,hd,hE,ha⟩ := he
  refine ⟨Candidate.ChordBudget.lower_of_variance Z.z Z.θ σ Z.anchors Z.chords hv Z.rod, ?_⟩
  intro j
  obtain ⟨i,rfl⟩ := Z.label.surjective j
  rw [← Z.center_norm i]
  exact candidate_cap_of_energy Z.z δ hd hE ha i

/-- Combinatorial data still needed from the original 27 triangular faces
and the 16 switches. All distances are subsequently derived at σ. -/
structure ContactLayout (d : Fin 28 → Point) where
  label : Equiv.Perm (Fin 28)
  witness : Fin 43 → Point
  nearest : ∀ j k, k ∈ Upper.members (Root.contact j) → VoronoiCell d (label k) (witness j)
  motion : Point → Point
  dist : ∀ p q, sqDist (motion p) (motion q) = sqDist p q
  norm : ∀ p, length (motion p) = length p
  θ : Fin 16 → ℝ
  boundary : ∀ i : Fin 16, motion (witness (i.castLE (by decide))) = Candidate.ChordBudget.anchorsAt θ i

def ContactLayout.nodes {d : Fin 28 → Point} (L : ContactLayout d) (v : Fin 71) : Point :=
  L.motion (if h : v.val < 28 then d (L.label ⟨v.val,h⟩) else L.witness (contactAt v))

private theorem labels_ok :
    (∀ j : Fin 43, 28 ≤ (witnessLabel j).val ∧ contactAt (witnessLabel j) = j) ∧
    (∀ e : Fin 113, owner (Root.contact (contactOfRod e)) (slot e) ∈
      Upper.members (Root.contact (contactOfRod e))) ∧
    (∀ i : Fin 16, ∃ k : Fin 28, k ∈ Upper.members (Root.contact (i.castLE (by decide))) ∧
      k ∈ Upper.members (Root.contact ((finRotate 16 i).castLE (by decide)))) ∧
    (∀ v ∈ boundaryNodes, ∃ i : Fin 16, v = witnessLabel (i.castLE (by decide)) ∧
      Candidate.Response.index v = Fin.castAdd 55 i) := by native_decide

theorem ContactLayout.at_center {d : Fin 28 → Point} (L : ContactLayout d) (i : Fin 28) :
    L.nodes (i.castLE (by decide)) = L.motion (d (L.label i)) := by
  simp [ContactLayout.nodes, i.isLt]

theorem ContactLayout.at_contact {d : Fin 28 → Point} (L : ContactLayout d) (j : Fin 43) :
    L.nodes (witnessLabel j) = L.motion (L.witness j) := by
  simp [ContactLayout.nodes, not_lt.mpr (labels_ok.1 j).1, (labels_ok.1 j).2]

private theorem distance_paid {d : Fin 28 → Point} (L : ContactLayout d) {σ : ℝ}
    (hc : covers 28 d σ) (j : Fin 43) (k : Fin 28) (hk : k ∈ Upper.members (Root.contact j)) :
    length (vsub (L.motion (L.witness j)) (L.motion (d (L.label k)))) ≤ σ := by
  have h := cell_distance_le hc (L.nearest j k hk)
  have he : length (vsub (L.motion (L.witness j)) (L.motion (d (L.label k))))^2 =
      sqDist (L.witness j) (d (L.label k)) := by
    rw [length_sq]
    exact L.dist _ _
  exact le_of_not_gt fun hgt => (not_lt_of_ge (he.trans_le h))
    (by simpa [pow_two] using mul_self_lt_mul_self hc.1 hgt)

/-- The two adjacent boundary contacts share an actual owner. Its two cell
bounds give a chord of length at most 2σ, including the wrap-around chord. -/
theorem ContactLayout.arc_chord {d : Fin 28 → Point} (L : ContactLayout d) {σ : ℝ}
    (hc : covers 28 d σ) (hu : σ < upperRadius) (i : Fin 16) :
    length (vsub (Candidate.ChordBudget.anchorsAt L.θ i)
      (Candidate.ChordBudget.anchorsAt L.θ (finRotate 16 i))) ≤ Candidate.ChordBudget.cap := by
  obtain ⟨k,hl,hr⟩ := labels_ok.2.2.1 i
  rw [← L.boundary i, ← L.boundary (finRotate 16 i)]
  have left := distance_paid L hc _ k hl
  have right := distance_paid L hc _ k hr
  rw [length_vsub_swap] at right
  have htri := length_vsub_triangle (L.motion (L.witness (i.castLE (by decide))))
    (L.motion (d (L.label k))) (L.motion (L.witness ((finRotate 16 i).castLE (by decide))))
  have hcap : 2*upperRadius < Candidate.ChordBudget.cap := by norm_num [upperRadius,upperRadiusQ,Candidate.ChordBudget.cap]
  linarith only [htri,left,right,hu,hcap]

def ContactLayout.realize {d : Fin 28 → Point} (L : ContactLayout d) {σ : ℝ}
    (hc : covers 28 d σ) (hu : σ < upperRadius) : Realization d σ where
  z := L.nodes
  θ := L.θ
  label := L.label
  center_norm := fun i => by rw [L.at_center,L.norm]
  anchors := by
    intro v hv
    obtain ⟨i,hv',hi⟩ := labels_ok.2.2.2 v hv
    unfold Candidate.Response.harmonicNodes
    rw [hi,DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor,hv',L.at_contact,L.boundary]
    rfl
  chords := L.arc_chord hc hu
  rod := by
    intro e
    rw [rod_incidence e]
    simp only [L.at_contact,L.at_center]
    exact distance_paid L hc _ _ (labels_ok.2.1 e)

end
end DiskCovering.N28.Lower.Classification.CaseCover
