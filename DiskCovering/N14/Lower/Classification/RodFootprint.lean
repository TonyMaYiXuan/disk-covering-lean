module

public import DiskCovering.N14.Lower.Classification.ModelRealization
public import DiskCovering.N14.Lower.Classification.FanArc

@[expose] public section

/-! A small pure checker binds common-point footprints to paths of actual
model rods.  Endpoint labels, path length and every rod are checked.
Soundness consumes the same FullModelRealization point map and angle lift. -/
namespace DiskCovering.N14.Lower.Classification.RodFootprint
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.N14.Lower.Classification.ModelTransport DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.FiniteComplex.FiniteRodArc DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
noncomputable section

structure Input (b n k : ℕ) where
  common : ℕ
  shift : Fin b
  path : Fin (n+1)→List ℕ

def Input.frame {b n k : ℕ} (P : Input b n k) : CyclicMap b := ⟨P.shift,false⟩
def Input.turn {b n k : ℕ} (P : Input b n k) (t : ℕ→ℝ) : ℝ :=
  P.frame.turn t n

def Checks {b f n k : ℕ} (M : Model b f) (P : Input b n k) : Prop :=
  n≤b ∧ ∀j : Fin (n+1),
    (P.path j).head?=some P.common ∧
    (P.path j).getLast?=some ((P.shift.val+j.val)%b) ∧
    (P.path j).length=k+1 ∧
    ∀e∈(P.path j).zip (P.path j).tail,e∈M.edges ∨ (e.2,e.1)∈M.edges

instance {b f n k : ℕ} (M : Model b f) (P : Input b n k) : Decidable (Checks M P) := by
  unfold Checks
  infer_instance

def check {b f n k : ℕ} (M : Model b f) (P : Input b n k) : Bool :=
  decide (Checks M P)

theorem sound {b f n k : ℕ} {M : Model b f} {P : Input b n k}
    (h : check M P=true) : Checks M P := of_decide_eq_true h

theorem actual_path {ρ : ℝ} {D : ActualBoundaryData ρ} {b f n k : ℕ}
    {M : Model b f} (R : FullModelRealization D M) (P : Input b n k)
    (h : check M P=true) (j : Fin (n+1)) :
    length (vsub (R.point P.common) (R.point ((P.shift.val+j.val)%b)))≤(k : ℝ)*ρ := by
  have hj := (sound h).2 j
  have hp := list_path_distance R.point ρ (P.path j) P.common
    ((P.shift.val+j.val)%b) hj.1 hj.2.1 (by
      intro e he
      rcases hj.2.2.2 e he with hr | hr
      · exact R.rods e hr
      · rw [length_vsub_swap]
        exact R.rods (e.2,e.1) hr)
  simpa only [hj.2.2.1,Nat.add_sub_cancel] using hp

theorem span {ρ : ℝ} {D : ActualBoundaryData ρ} {b f n k : ℕ}
    {M : Model b f} (R : FullModelRealization D M) (P : Input b n k)
    (h : check M P=true) (hkρ : (k : ℝ)*ρ<1) :
    P.turn R.turn≤Real.arcsin ((k : ℝ)*ρ)/Real.pi := by
  have hn := (sound h).1
  have hnonneg : 0≤(k : ℝ)*ρ := mul_nonneg (by positivity) D.prepared.cover.1
  let F := P.frame
  have hgap (i : ℕ) (hi : i<n) :
      0≤F.turn R.turn (i+1)-F.turn R.turn i ∧
      F.turn R.turn (i+1)-F.turn R.turn i≤responsibilityCap := by
    rw [F.turn_step R.turn R.turn_period ⟨i,by omega⟩]
    exact R.gap_domain ⟨F.gapIndex ⟨i,by omega⟩,F.gapIndex_lt _⟩
  have hclose (j : ℕ) (hj : j≤n) :
      length (vsub (F.frame R.turn (R.point P.common))
        (boundaryPoint (F.turn R.turn j)))≤(k : ℝ)*ρ := by
    rw [← F.frame_point R.turn j]
    rw [← R.anchor_phase ⟨F.index j,F.index_lt j⟩,F.frame_length]
    exact actual_path R P h ⟨j,by omega⟩
  have hh := boundary_footprint_span (F.frame R.turn (R.point P.common))
    (F.turn R.turn) n hnonneg hkρ hgap hclose
  change F.turn R.turn n≤Real.arcsin ((k : ℝ)*ρ)/Real.pi
  simpa only [F.turn_zero,sub_zero] using hh

theorem two_rods {ρ : ℝ} {D : ActualBoundaryData ρ} {b f n : ℕ}
    {M : Model b f} (R : FullModelRealization D M) (P : Input b n 2)
    (h : check M P=true) (hρ : ρ<radiusMajorant) : P.turn R.turn<fourRodCap := by
  have hs := span R P h (by norm_num; linarith [radiusMajorant_lt_one_third])
  exact hs.trans_lt (arcsin_two_rods_lt D.prepared.cover.1 hρ)

theorem three_rods {ρ : ℝ} {D : ActualBoundaryData ρ} {b f n : ℕ}
    {M : Model b f} (R : FullModelRealization D M) (P : Input b n 3)
    (h : check M P=true) (hρ : ρ<radiusMajorant) :
    P.turn R.turn<threeRodFootprintCap := by
  have hs := span R P h (by norm_num; linarith [radiusMajorant_lt_one_third])
  exact hs.trans_lt (arcsin_three_rods_lt D.prepared.cover.1 hρ)

end
end DiskCovering.N14.Lower.Classification.RodFootprint
