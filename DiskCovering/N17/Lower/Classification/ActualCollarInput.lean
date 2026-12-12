module

public import DiskCovering.N17.Lower.Classification.ActualCollarGeometry
meta import DiskCovering.N17.Lower.Classification.ActualCollarGeometry
public import DiskCovering.N17.Lower.Classification.ActualWeakScalarInput
meta import DiskCovering.N17.Lower.Classification.ActualWeakScalarInput
public import DiskCovering.N17.Lower.Classification.BareNetworkTransport
meta import DiskCovering.N17.Lower.Classification.BareNetworkTransport

@[expose] public section

/-! Literal original-node transport into the common collar geometry.

The finite gates inspect every actual mixed-face rod. They include all
1,145 B12 parameters and every surviving scalar branch of the complete
weak B11/B13 enumeration. The radial and angle conclusions are supplied
by ActualCollarGeometry, not by these finite gates.
-/

namespace DiskCovering.N17.Lower.Classification.CollarChains
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.N17.Lower.Classification.DirectCertificate
open DiskCovering.Geometry.UnitDiskVoronoi

def directBinding (p : DiskCovering.N17.Lower.Classification.DirectCertificate.Parameter) : Bool :=
  let faces := fullFaces p
  let edges := rods faces
  (ofParameter p).mixedFaces.all (fun f =>
    let row := faces.idxOf f
    faces.contains f && (faceVertices f).all (fun v =>
      edges.contains (sortedEdge (29 + row) (12 + v))))

def directBindings : Bool := DiskCovering.N17.Lower.Classification.DirectCertificate.domain.all directBinding

set_option maxHeartbeats 0 in
theorem directBindings_true : directBindings = true := by native_decide

def bareFace (f : List ℕ) : Face :=
  sortedFace (f[0]?.getD 0) (f[1]?.getD 0) (f[2]?.getD 0)

def bareFaces (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) : List Face := (DiskCovering.N17.Lower.Classification.BareRoles.faces p).map bareFace

def bareBinding (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) : Bool :=
  decide (p.b = 11 ∨ p.b = 13) &&
  (DiskCovering.N17.Lower.Classification.WeakScalar.ofBare p).mixedFaces.all (fun f => (bareFaces p).contains f &&
    (faceVertices f).all (fun v =>
      (DiskCovering.N17.Lower.Classification.BareRoles.rods p.b (DiskCovering.N17.Lower.Classification.BareRoles.faces p)).contains
        (sortedEdge (p.b + 17 + (bareFaces p).idxOf f) (p.b + v))))

def bareBindings : Bool := DiskCovering.N17.Lower.Classification.WeakBareReduced.actualRows.all (fun row =>
  match row.route with
  | .scalar _ _ _ => bareBinding row.parameter
  | _ => true)

set_option maxHeartbeats 0 in
theorem bareBindings_true : bareBindings = true := by native_decide

theorem scalar_bare_binding {row : DiskCovering.N17.Lower.Classification.WeakBareCertificate.Row}
    (hr : row ∈ DiskCovering.N17.Lower.Classification.WeakBareReduced.actualRows) {seed shift : ℕ} {reflected : Bool}
    (hs : row.route = .scalar seed shift reflected) : bareBinding row.parameter = true := by
  have h := List.all_eq_true.mp bareBindings_true row hr
  change (match row.route with
    | .scalar _ _ _ => bareBinding row.parameter
    | _ => true) = true at h
  rwa [hs] at h

noncomputable section

def startLift (b : ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then t (b - 1) - 1 else t (j - 1)

@[simp] theorem startLift_succ (b : ℕ) (t : ℕ → ℝ) (j : ℕ) :
    startLift b t (j + 1) = t j := by simp [startLift]

theorem startLift_period (b : ℕ) (t : ℕ → ℝ) (hb : 0 < b) :
    startLift b t b = startLift b t 0 + 1 := by
  simp [startLift, ne_of_gt hb]

theorem startLift_ordered (b : ℕ) (t : ℕ → ℝ) (hb : 0 < b)
    (hp : t b = t 0 + 1) (ho : ∀ i j, i ≤ j → j ≤ b → t i ≤ t j) :
    ∀ i j, i ≤ j → j ≤ b → startLift b t i ≤ startLift b t j := by
  intro i j hij hj
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j; exact le_rfl
    · have hlast := ho (b - 1) b (by omega) le_rfl
      have hfirst := ho 0 (j - 1) (by omega) (by omega)
      rw [hp] at hlast
      simp only [startLift, hj0, ite_true, ite_false]
      linarith
  · have hj0 : j ≠ 0 := by omega
    simp only [startLift, hi0, hj0, ite_false]
    exact ho (i - 1) (j - 1) (by omega) (by omega)

theorem startLift_arc (b : ℕ) (t : ℕ → ℝ) (hb : 0 < b)
    (hp : t b = t 0 + 1) (ha : ∀ j < b, t (j + 1) - t j ≤ arcTurnCap) :
    ∀ j < b, startLift b t (j + 1) - startLift b t j ≤ arcTurnCap := by
  intro j hj
  rw [startLift_succ]
  by_cases hj0 : j = 0
  · subst j
    have he : b - 1 + 1 = b := by omega
    have h := ha (b - 1) (by omega)
    rw [he, hp] at h
    simp only [startLift, ite_true]
    linarith
  · have he : j - 1 + 1 = j := by omega
    have h := ha (j - 1) (by omega)
    rw [he] at h
    simpa only [startLift, hj0, ite_false] using h

/-- Read the collar from the original rod table, using the same positions
for the shifted anchor turns, boundary rods, and actual face witnesses. -/
def ofOriginalRods (w : Word) (faces : List Face) (edges : List Edge)
    (node : ℕ → Point) (turn : ℕ → ℝ) {ρ : ℝ}
    (outer : w.outer = 11 ∨ w.outer = 12 ∨ w.outer = 13)
    (inner : w.inner = 17 - w.outer) (nonneg : 0 ≤ ρ) (below : ρ < structuralUpper)
    (anchors : ∀ j < w.outer, node j = boundaryPoint (turn j))
    (period : turn w.outer = turn 0 + 1)
    (ordered : ∀ i j, i ≤ j → j ≤ w.outer → turn i ≤ turn j)
    (gaps : ∀ j < w.outer, turn (j + 1) - turn j ≤ arcTurnCap)
    (rods : ∀ e ∈ edges, length (vsub (node e.1) (node e.2)) ≤ ρ)
    (boundary : ∀ j : Fin w.outer, sortedEdge j.val (w.outer + j.val) ∈ edges ∧
      sortedEdge j.val (w.outer + (j.val + 1) % w.outer) ∈ edges)
    (mixed : w.mixedFaces.all (fun f => faces.contains f &&
      (faceVertices f).all (fun v =>
        edges.contains (sortedEdge (w.outer + 17 + faces.idxOf f) (w.outer + v)))) = true) :
    Realization w ρ := by
  have positive : 0 < w.outer := by rcases outer with h | h | h <;> omega
  refine
    { node := node
      turn := startLift w.outer turn
      facePoint := fun f => node (w.outer + 17 + faces.idxOf f)
      outer_count := outer
      inner_count := inner
      radius_nonneg := nonneg
      radius_upper := below
      anchor := fun j hj => by simpa only [startLift_succ] using anchors j hj
      period := startLift_period w.outer turn positive
      ordered := startLift_ordered w.outer turn positive period ordered
      arc_upper := startLift_arc w.outer turn positive period gaps
      boundary_left := ?_
      boundary_right := ?_
      face_rod := ?_ }
  · intro j hj
    have h := rods _ (boundary ⟨j, hj⟩).1
    rwa [sorted_rod_length] at h
  · intro j hj
    have h := rods _ (boundary ⟨j, hj⟩).2
    rwa [sorted_rod_length] at h
  · intro f hf v hv
    have checked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mixed f hf)).2
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp checked v hv)
    have h := rods _ mem
    rwa [sorted_rod_length] at h

def ofDirectChecked (p : DiskCovering.N17.Lower.Classification.DirectCertificate.Parameter) (hb : directBinding p = true)
    {ρ : ℝ} (S : DiskCovering.N17.Lower.Classification.DirectCertificate.LiftedRealization (fullFaces p) ρ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper) : Realization (ofParameter p) ρ :=
  ofOriginalRods (ofParameter p) (fullFaces p) (rods (fullFaces p)) S.node S.turn
    (Or.inr (Or.inl rfl)) rfl hρ0 hρ S.anchor S.period S.ordered S.arc_upper S.rod
    (fun i => ⟨
      (DiskCovering.Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mpr (Or.inl ⟨i, Or.inl rfl⟩),
      (DiskCovering.Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mpr (Or.inl ⟨i, Or.inr rfl⟩)⟩)
    hb

def ofDirect (p : DiskCovering.N17.Lower.Classification.DirectCertificate.Parameter) (hp : p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.domain)
    {ρ : ℝ} (S : DiskCovering.N17.Lower.Classification.DirectCertificate.LiftedRealization (fullFaces p) ρ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper) : Realization (ofParameter p) ρ :=
  ofDirectChecked p (List.all_eq_true.mp directBindings_true p hp) S hρ0 hρ

def ofBare (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) (hb : bareBinding p = true) {ρ : ℝ}
    (S : DiskCovering.N17.Lower.Classification.BareRoles.LiftedRealization p ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper) :
    Realization (DiskCovering.N17.Lower.Classification.WeakScalar.ofBare p) ρ := by
  obtain ⟨count, mixed⟩ := Bool.and_eq_true_iff.mp hb
  have h : p.b = 11 ∨ p.b = 13 := of_decide_eq_true count
  exact ofOriginalRods (DiskCovering.N17.Lower.Classification.WeakScalar.ofBare p) (bareFaces p) (DiskCovering.N17.Lower.Classification.BareRoles.graph p).edges S.node S.turn
    (h.elim Or.inl (fun h13 => Or.inr (Or.inr h13))) rfl hρ0 hρ
    S.anchor S.period S.ordered S.arc_upper S.rod
    (fun i => ⟨DiskCovering.N17.Lower.Classification.BareRoles.mem_rods.mpr (Or.inl ⟨i, Or.inl rfl⟩),
      DiskCovering.N17.Lower.Classification.BareRoles.mem_rods.mpr (Or.inl ⟨i, Or.inr rfl⟩)⟩) mixed

end
end DiskCovering.N17.Lower.Classification.CollarChains
