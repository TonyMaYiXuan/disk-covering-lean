module

public import DiskCovering.N17.Lower.Classification.ActualCollarInput
meta import DiskCovering.N17.Lower.Classification.ActualCollarInput
public import DiskCovering.N17.Lower.Classification.ActualWeakScalarGeometry
meta import DiskCovering.N17.Lower.Classification.ActualWeakScalarGeometry

@[expose] public section

/-! The original 415 scalar rows from actual LiftedRealization.

This fills every field of CollarGeometry using original anchors, original
face witnesses and original rods. Winding and route identities come from
the checked mixed-triangle chains; fan and ear budgets come from genuine
common footprints and four-rod chords. No scalar row is assumed valid.
-/

namespace DiskCovering.N17.Lower.Classification.ActualScalar
open DiskCovering.Geometry.Basic (length_vsub_swap)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.CollarChains
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement

def originalInterface (p : Parameter) : Bool :=
  let word := ofParameter p
  let ears := earMiddle p
  ((List.range 5).all (fun i =>
    let neighbors := DiskCovering.N17.Lower.Classification.WeakScalar.neighbors word i
    (outerNeighbors p i).all neighbors.contains)) &&
  (List.range 12).all (fun m =>
    if ears.contains m then (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc m).check word else true)

def originalInterfaces : Bool := domain.all originalInterface

set_option maxHeartbeats 0 in
theorem originalInterfaces_true : originalInterfaces = true := by native_decide

theorem original_neighbors {p : Parameter} (hp : p ∈ domain) {i j : ℕ}
    (hi : i < 5) (hj : j ∈ outerNeighbors p i) :
    j ∈ DiskCovering.N17.Lower.Classification.WeakScalar.neighbors (ofParameter p) i := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp originalInterfaces_true p hp)
  have hrow := List.all_eq_true.mp hh.1 i (List.mem_range.mpr hi)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hrow j hj)

theorem original_ear {p : Parameter} (hp : p ∈ domain) {m : ℕ}
    (hm : m < 12) (he : m ∈ earMiddle p) :
    (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.earArc m).check (ofParameter p) = true := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp originalInterfaces_true p hp)
  have h := List.all_eq_true.mp hh.2 m (List.mem_range.mpr hm)
  have hc : (earMiddle p).contains m = true := by simpa only [List.contains_iff_mem] using he
  simpa only [hc, ite_true] using h

noncomputable section

def radianTurn {w : Word} {ρ : ℝ} (X : Realization w ρ) (j : ℕ) : ℝ :=
  2 * Real.pi * X.turn j

theorem radian_arc {w : Word} {ρ : ℝ} (X : Realization w ρ) (j : ℕ) :
    responsibility (radianTurn X) j = X.arc j := by
  dsimp [responsibility, radianTurn, CollarChains.Realization.arc]
  field_simp [ne_of_gt Real.pi_pos]

theorem earOwners_eq {p : Parameter} {ρ : ℝ} (X : Realization (ofParameter p) ρ) (m : ℕ) :
    X.earOwners m = earBlock m := by
  have he : m + 12 - 1 = m + 11 := by omega
  simp only [CollarChains.Realization.earOwners, CollarChains.Realization.earLeft, CollarChains.Realization.earRight,
    ofParameter, earBlock, he]

theorem radian_ear {p : Parameter} {ρ : ℝ} (X : Realization (ofParameter p) ρ) (m : ℕ) :
    earResponsibility (radianTurn X) m = X.earArc m := by
  unfold earResponsibility CollarChains.Realization.earArc
  rw [earOwners_eq]
  exact sumOn_congr _ (fun j _ => radian_arc X j)

theorem checked_ear_geometry {p : Parameter} (hp : p ∈ domain) {ρ : ℝ}
    (X : Realization (ofParameter p) ρ) {m : ℕ} (hm : m < 12) (he : m ∈ earMiddle p) :
    X.earFace m ∈ (ofParameter p).mixedFaces ∧
      ∀ j ∈ X.earOwners m, j ∈ faceVertices (X.earFace m) := by
  have hh : m < (ofParameter p).outer ∧ DiskCovering.N17.Lower.Classification.WeakScalar.earFace (ofParameter p) m ∈
      (ofParameter p).mixedFaces ∧ ∀ j ∈ DiskCovering.N17.Lower.Classification.WeakScalar.earOwners (ofParameter p) m,
      j ∈ faceVertices (DiskCovering.N17.Lower.Classification.WeakScalar.earFace (ofParameter p) m) :=
    of_decide_eq_true (original_ear hp hm he)
  exact hh.2

def CollarGeometry.from_lifted (p : Parameter) (hp : p ∈ domain) {ρ : ℝ}
    (S : LiftedRealization (fullFaces p) ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper) :
    CollarGeometry p ρ := by
  let X := DiskCovering.N17.Lower.Classification.CollarChains.ofDirect p hp S hρ0 hρ
  have hw : (ofParameter p).windingCheck = true := b12_winding_checked hp
  refine {
    turn := radianTurn X
    owner := fun j => pointComplex (X.owner j)
    core := X.core
    witness := fun i => pointComplex (X.biiPoint i)
    radius_nonneg := hρ0
    radius_upper := X.radius_actual
    parameter_mem := hp
    period := ?_
    ordered := ?_
    arc_upper := ?_
    anchor_left := ?_
    anchor_right := ?_
    first_rod := ?_
    second_rod := ?_
    guard_rod := ?_
    winding := ?_
    route_chain := ?_
    fan_arc := ?_
    ear_arc := ?_
    ear_anchors := ?_ }
  · dsimp [radianTurn]
    have hperiod : X.turn 12 = X.turn 0 + 1 := X.period
    rw [hperiod]
    ring
  · intro i j hij hj
    exact mul_le_mul_of_nonneg_left (X.ordered i j hij hj) (by positivity)
  · intro j hj
    rw [radian_arc]
    exact (X.arc_bounds hj).2
  · intro j hj
    exact CollarChains.Realization.complex_rod (X.anchor_left_rod hj)
  · intro j hj
    exact CollarChains.Realization.complex_rod (X.anchor_right_rod hj)
  · intro i hi
    exact CollarChains.Realization.complex_rod ((length_vsub_swap _ _).trans_le (X.bii_rods hw hi).2.1)
  · intro i hi
    exact CollarChains.Realization.complex_rod ((length_vsub_swap _ _).trans_le (X.bii_rods hw hi).2.2.1)
  · intro i hi
    exact CollarChains.Realization.complex_rod (X.bii_rods hw hi).2.2.2
  · change 1 ≤ sumOn (List.range 5) X.delta
    exact (X.winding hw).ge
  · intro i len shift g₀ g₁ hc
    have h : i < 5 ∧ 2 ≤ len ∧ len ≤ 5 ∧ g₀ = guard p i ∧
        g₁ = guard p ((i + len - 1) % 5) ∧ 0 < shift ∧ shift < 12 ∧
        shift = (g₁ + 12 - g₀) % 12 := of_decide_eq_true hc
    rcases h with ⟨hi, hlen0, hlen1, rfl, rfl, hshift0, hshift1, hshift⟩
    have hb := b12_route_checked hp hi ⟨hlen0, hlen1⟩
    have hs : shift = (ofParameter p).routeLength i len := hshift.trans hb.2.1.symm
    rw [hs]
    have hroute := X.route_identity hw hi (by omega) hb.2.2.1 hb.1
    have hguard (j : ℕ) : (ofParameter p).guard j = guard p j := rfl
    simp only [CollarChains.Realization.ownerArg, hguard] at hroute
    simp only [radian_arc]
    simpa only [radianTurn, ofParameter,
      CollarChains.Realization.delta, increment, boundaryPoint, circlePoint] using hroute
  · intro i ns hc
    have h : (i < 5 ∧ ns ≠ [] ∧ ns.Nodup) ∧
        ns.all (fun v => (outerNeighbors p i).contains v) = true := by
      simpa only [primitiveCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
    have hn : ns.all (fun v => (DiskCovering.N17.Lower.Classification.WeakScalar.neighbors (ofParameter p) i).contains v) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have hm : j ∈ outerNeighbors p i := by
        simpa only [List.contains_iff_mem] using List.all_eq_true.mp h.2 j hj
      simpa only [List.contains_iff_mem] using original_neighbors hp h.1.1 hm
    have hcheck : (DiskCovering.N17.Lower.Classification.WeakScalar.Primitive.fan i ns).check (ofParameter p) = true := by
      change (decide (i < 5 ∧ ns ≠ [] ∧ ns.Nodup) &&
        ns.all (fun j => (DiskCovering.N17.Lower.Classification.WeakScalar.neighbors (ofParameter p) i).contains j)) = true
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, hn⟩
    have hb := DiskCovering.N17.Lower.Classification.WeakScalar.fan_budget X hcheck
    have he : sumOn ns (responsibility (radianTurn X)) = sumOn ns X.arc :=
      sumOn_congr ns (fun j _ => radian_arc X j)
    rw [he]
    exact hb.le
  · intro m hm he hf
    have hg := checked_ear_geometry hp X hm he
    rw [radian_ear]
    exact (X.ear_arc_bound hm hg.1 hg.2).le
  · intro i m hi hm he hguard hnot hf
    have hg := checked_ear_geometry hp X hm he
    have hr := X.ear_owner_rods hm hg.1 hg.2
    have hmember : guard p i ∈ X.earOwners m := by simpa only [earOwners_eq] using hguard
    simp only [CollarChains.Realization.earOwners, List.mem_cons, List.not_mem_nil, or_false] at hmember
    have hgap : 2 * Real.pi * X.earFinish m - 2 * Real.pi * X.turn (X.earLeft m) =
        2 * Real.pi * earResponsibility (radianTurn X) m := by
      rw [radian_ear, X.ear_arc_forward hm]
      ring
    rcases hmember with hleft | hmid | hright
    · refine ⟨2 * Real.pi * X.turn (X.earLeft m), 2 * Real.pi * X.earFinish m, ?_, ?_, ?_⟩
      · rw [hgap]
      · rw [hleft]
        exact CollarChains.Realization.complex_rod hr.1
      · rw [hleft]
        exact CollarChains.Realization.complex_rod hr.2.2.1
    · exact (hnot hmid).elim
    · refine ⟨2 * Real.pi * X.earFinish m, 2 * Real.pi * X.turn (X.earLeft m), ?_, ?_, ?_⟩
      · have heq : 2 * Real.pi * X.turn (X.earLeft m) - 2 * Real.pi * X.earFinish m =
            -(2 * Real.pi * earResponsibility (radianTurn X) m) := by linarith
        rw [heq, Real.cos_neg]
      · rw [hright]
        exact CollarChains.Realization.complex_rod hr.2.1
      · rw [hright]
        exact CollarChains.Realization.complex_rod hr.2.2.2

end
end DiskCovering.N17.Lower.Classification.ActualScalar
