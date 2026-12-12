module

public import DiskCovering.N18.Lower.Classification.IndexedRepresentative
public import DiskCovering.N18.Lower.Residual.CensusDomain
public import DiskCovering.N18.Lower.Residual.Completion
public import DiskCovering.N18.Lower.Candidate.Completion
public import DiskCovering.N18.Lower.Classification.ModelRealization

@[expose] public section

/-!
Physical assembly from the cap/fan graph to the actual finite forest.
Every centre and every common face point is transported by the single
52-vertex literal permutation.  One rotation, optionally followed by one
reflection, normalizes the same complete position family.  The accompanying
angle vector is transported by precisely the reflected anchor rule used in
the complete DBM check.
-/

namespace DiskCovering.N18.Lower.Residual.Forest.CensusDomain
open Root (radius radius_lt_U radius_nonneg)
open Geometry.Basic (length length_le_of_sq_le vsub)
open Classification.Census Geometry.UnitDiskVoronoi
noncomputable section

private theorem inverse_cycle_arithmetic (B s j : Nat) (r : Bool)
    (hs : s<B) (hj : j<B) :
    (if r then
      (s+B-((((s+B-1-j)%B)+1)%B))%B
    else (s+((j+B-s)%B))%B) = j := by
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : j + B - s < B
    · rw [Nat.mod_eq_of_lt h, show s + (j + B - s) = j + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rw [Nat.mod_eq_sub_mod (show B ≤ j + B - s by omega),
        Nat.mod_eq_of_lt (show j + B - s - B < B by omega),
        show s + (j + B - s - B) = j by omega, Nat.mod_eq_of_lt hj]
  · simp only [ite_true]
    let a := s + B - 1 - j
    change (s + B - (((a % B) + 1) % B)) % B = j
    have cancel (p : Nat) (hp : p < B) (ha : a = p ∨ a = p + B) :
        (s + B - ((p + 1) % B)) % B = j := by
      dsimp [a] at ha
      by_cases h : p + 1 < B
      · rw [Nat.mod_eq_of_lt h]
        rcases ha with ha | ha
        · rw [show s + B - (p + 1) = j by omega, Nat.mod_eq_of_lt hj]
        · rw [show s + B - (p + 1) = j + B by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
      · rw [show p + 1 = B by omega, Nat.mod_self, Nat.sub_zero,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs, show s = j by omega]
    by_cases h : a < B
    · rw [Nat.mod_eq_of_lt h]
      exact cancel a h (Or.inl rfl)
    · have hsmall : a - B < B := by dsimp [a]; omega
      rw [Nat.mod_eq_sub_mod (show B ≤ a by omega), Nat.mod_eq_of_lt hsmall]
      exact cancel (a - B) hsmall (Or.inr (by omega))

theorem anchorPreimage_inverse {t : LiteralTransport} (h : t.Valid)
    (hB : 0 < t.B) (j : Fin t.B) :
    t.anchor (anchorPreimage t.B hB (t.center 0) t.reflected j).val = j.val := by
  have hs := literal_shift_lt h
  have harith := inverse_cycle_arithmetic t.B (t.center 0) j.val t.reflected hs j.isLt
  unfold Classification.Census.LiteralTransport.anchor
  cases hr : t.reflected
  · simp only [Bool.false_eq_true,ite_false,anchorPreimage,Fin.val_mk]
    rw [h.outer_cycle _ (Nat.mod_lt _ hB)]
    simpa only [hr,Bool.false_eq_true,ite_false] using harith
  · simp only [ite_true,anchorPreimage,Fin.val_mk]
    rw [h.outer_cycle _ (Nat.mod_lt _ hB)]
    simpa only [hr,ite_true] using harith

theorem normalize_pushed_anchor {t : LiteralTransport} (h : t.Valid)
    (hB : 0 < t.B) (z : Nat → Point) (θ : Fin t.B → ℝ)
    (hz : ∀ i, z i.val = turnPoint (θ i)) (j : Fin t.B) :
    (anchorFrame t.B hB (t.center 0) t.reflected).frame (liftTheta hB θ)
      (t.pushPositions h z j.val) =
        turnPoint (transportedTheta t.B hB (t.center 0) t.reflected θ j) := by
  let m := anchorFrame t.B hB (t.center 0) t.reflected
  let i := anchorPreimage t.B hB (t.center 0) t.reflected j
  have hi : t.anchor i.val = j.val := anchorPreimage_inverse h hB j
  have hz' : t.pushPositions h z j.val = turnPoint (θ i) := by
    rw [← hi, t.pushPositions_anchor h z i.isLt, hz i]
  rw [hz']
  have hp := m.frame_point (liftTheta hB θ) j.val
  rw [show m.index j.val = i.val from anchorFrame_index hB (literal_shift_lt h) t.reflected j,
    liftTheta_apply] at hp
  exact hp

private theorem list_getD_mem {α : Type*} (l : List α) (d : α) {i : Nat} (hi : i<l.length) :
    l.getD i d ∈ l := by
  rw [← List.getElem_eq_getD (h := hi) d]
  exact List.mem_of_getElem rfl

private theorem graph_edge_mem {a : Nat} (g : Graph a) (e : Fin g.edges.length) :
    g.edges.getD e.val (0,0) ∈ auxiliaryRods (a+1) g.faces :=
  list_getD_mem _ _ e.isLt

def routePoint (i : Fin angularDomain.length)
    {r : ℝ} (P : ModelRealization (modelAt i.val) r)
    (v : Vertex) : Point :=
  let t := transportAt i.val
  let ht := (route_match i).valid
  let hB := P.angles.boundary_pos
  let m := anchorFrame t.B hB (t.center 0) t.reflected
  m.frame (liftTheta hB P.theta) (t.pushPositions ht P.point v.val)

theorem routePoint_anchor (i : Fin angularDomain.length)
    {r : ℝ} (P : ModelRealization (modelAt i.val) r)
    (j : Fin ((entry (routeAt i.val).target).anchors+1)) :
    routePoint i P (vertex j.val) = turnPoint (targetTheta i P.angles P.theta j) := by
  let t := transportAt i.val
  have ht : t.Valid := (route_match i).valid
  have hB := (route_domain_data i P.angles.boundary_pos).1
  change (entry (routeAt i.val).target).anchors + 1 = t.B at hB
  have hsmall : t.B ≤ 13 := by rcases ht.boundary with h | h | h <;> omega
  have hj : j.val<52 := by have := j.isLt; omega
  let j' : Fin t.B := ⟨j.val,by rw [← hB]; exact j.isLt⟩
  let m := anchorFrame t.B P.angles.boundary_pos (t.center 0) t.reflected
  change m.frame (liftTheta P.angles.boundary_pos P.theta)
    (t.pushPositions ht P.point (j.val % 52)) =
      turnPoint (transportedTheta t.B P.angles.boundary_pos (t.center 0) t.reflected P.theta j')
  rw [Nat.mod_eq_of_lt hj]
  exact normalize_pushed_anchor ht P.angles.boundary_pos P.point P.theta P.anchors j'

private theorem certified_target_binding (c : CertifiedCase) {B : Nat} {faces : Faces}
    (h : c.anchors + 1 = B ∧ c.graph.faces = faces) :
    (Target.ofCertified c).anchors + 1 = B ∧ (Target.ofCertified c).graph.faces = faces :=
  h

private theorem noncandidate_target_binding (i : Fin 5058) :
    (Target.ofCertified (DiskCovering.N18.Lower.Residual.Forest.Data.noncandidateCase i)).anchors + 1 = (graphAt i.val).B ∧
      (Target.ofCertified (DiskCovering.N18.Lower.Residual.Forest.Data.noncandidateCase i)).graph.faces = (graphAt i.val).faces := by
  have h := certified_target_binding (noncandidateCase i) (noncandidate_census_binding i)
  unfold noncandidateCase at h
  exact h

theorem entry_binding (i : Fin 5059) :
    (entry i.val).anchors+1 = (graphAt i.val).B ∧
      (entry i.val).graph.faces = (graphAt i.val).faces := by
  by_cases hi : i.val < 5058
  · rw [entry, dite_eq_left hi]
    exact noncandidate_target_binding ⟨i.val, hi⟩
  · have heq : i.val = 5058 := by omega
    rw [heq, entry, dite_eq_right (by decide : ¬(5058 < 5058))]
    exact ⟨DiskCovering.N18.Lower.Candidate.candidate_census_binding.1.symm, DiskCovering.N18.Lower.Candidate.candidate_census_binding.2⟩

theorem routePoint_rods (i : Fin angularDomain.length)
    {r : ℝ} (P : ModelRealization (modelAt i.val) r) :
    ∀ e : Fin (entry (routeAt i.val).target).graph.edges.length,
      length (vsub (routePoint i P ((entry (routeAt i.val).target).graph.source e))
        (routePoint i P ((entry (routeAt i.val).target).graph.target e))) ≤ r := by
  let t := transportAt i.val
  have ht : t.Valid := (route_match i).valid
  have hB := (route_domain_data i P.angles.boundary_pos).1
  have hentry := entry_binding (route_match i).index
  have hfaces : (entry (routeAt i.val).target).graph.faces = t.target := hentry.2
  have hz : RodsSatisfied t.B t.target (t.pushPositions ht P.point) r :=
    Classification.Census.LiteralTransport.pushforward_rods ht P.rods
  intro e
  let pair := (entry (routeAt i.val).target).graph.edges.getD e.val (0,0)
  have he : pair ∈ auxiliaryRods t.B t.target := by
    have he' := graph_edge_mem (entry (routeAt i.val).target).graph e
    rw [hB,hfaces] at he'
    exact he'
  have hb := ht.target_bounds pair he
  let m := anchorFrame t.B P.angles.boundary_pos (t.center 0) t.reflected
  let θ := liftTheta P.angles.boundary_pos P.theta
  change length (vsub
    (m.frame θ (t.pushPositions ht P.point (pair.1 % 52)))
    (m.frame θ (t.pushPositions ht P.point (pair.2 % 52)))) ≤ r
  rw [Nat.mod_eq_of_lt hb.1, Nat.mod_eq_of_lt hb.2, m.frame_length]
  exact length_le_of_sq_le P.radius_nonneg (hz pair he)

/-- The complete geometric realization used by every node and every leaf of
the actual target tree. -/
def routeRealization (i : Fin angularDomain.length)
    {r : ℝ} (P : ModelRealization (modelAt i.val) r) :
    Realization (entry (routeAt i.val).target).graph r where
  point := routePoint i P
  theta := targetTheta i P.angles P.theta
  theta_zero := targetTheta_zero i P.angles P.theta
  base := by
    have h := routePoint_anchor i P 0
    rw [targetTheta_zero] at h
    have hv : vertex 0 = (0 : Vertex) := Fin.ext rfl
    simpa only [Fin.val_zero, hv, turnPoint, mul_zero, Real.cos_zero, Real.sin_zero] using h
  anchors := routePoint_anchor i P
  rods := routePoint_rods i P

private theorem certified_target_excludes (c : CertifiedCase) {r : ℝ}
    (R : Realization (Target.ofCertified c).graph r) (hr : r < radius)
    (hm : (Target.ofCertified c).matrix.Contains R.theta) : False :=
  c.excludes R (hr.trans radius_lt_U).le hm

private theorem entry_excludes (i : Nat) {r : ℝ} :
    ∀ (R : Realization (entry i).graph r), r < radius →
      (entry i).matrix.Contains R.theta → False := by
  by_cases hi : i < 5058
  · rw [entry, dite_eq_left hi]
    exact certified_target_excludes (DiskCovering.N18.Lower.Residual.Forest.Data.noncandidateCase ⟨i, hi⟩)
  · rw [entry, dite_eq_right hi]
    exact DiskCovering.N18.Lower.Candidate.excludes

theorem indexed_model_impossible (i : Fin angularDomain.length)
    {r : ℝ} (hr : r<radius) (P : ModelRealization (modelAt i.val) r) : False :=
  entry_excludes (routeAt i.val).target (routeRealization i P) hr
    (target_domain_contains i P.angles P.theta P.angles_eq)

/-- End-to-end finite exclusion of an actual cap/fan realization.  The
geometry is responsible only for producing the admissible model, its actual
positions and its actual short-window angles. -/
theorem model_impossible {m : NormalForm} {r : ℝ} (hr : r<radius)
    (hm : Admissible m) (P : ModelRealization m r) : False := by
  obtain ⟨i, model, domain⟩ := Classification.RepresentativeTransport.reaches_of_source_rows
    angularDomain m (admissible_mem_angularDomain hm P.angles)
    (fun row => (routeAt row.val).target)
    (fun i (R : Realization (entry i).graph r) => (entry i).matrix.Contains R.theta)
    (fun row binding => by
      have same : modelAt row.val = m := (modelAt_get row).trans binding
      let original : ModelRealization (modelAt row.val) r := same.symm ▸ P
      exact ⟨routeRealization row original,
        target_domain_contains row original.angles original.theta original.angles_eq⟩)
  exact entry_excludes i model hr domain


end
end DiskCovering.N18.Lower.Residual.Forest.CensusDomain
