module

public import DiskCovering.N20.Lower.Residual.CandidateInput
public import DiskCovering.N20.Lower.Residual.RawTreeAdapter
public import DiskCovering.N20.Lower.Candidate.AtRoot
public import DiskCovering.N20.Upper.FaceData
meta import DiskCovering.N20.Lower.Residual.CandidateInput
meta import DiskCovering.N20.Lower.Residual.RawTreeAdapter
meta import DiskCovering.N20.Lower.Candidate.AtRoot
meta import DiskCovering.N20.Upper.FaceData

@[expose] public section

/-! The actual 6171-node candidate tree, including all 102 LOCAL leaves.
LOCAL acceptance checks the original node number and containment of the
entire current box in the corresponding actual isolation box.  The 58-node
full network is restricted to the same 52 vertices and 83 rods of the actual
198-variable root before applying candidate isolation.
-/

namespace DiskCovering.N20.Lower.Residual.Forest.CandidateTree

open Classification.LiteralTransport Geometry.UnitDiskVoronoi
open Exact.Interval

def raw : RawRecord := DiskCovering.N20.Lower.Residual.Forest.ActualInput.candidate.getD 0 ⟨0,#[],0,#[],#[]⟩

def network : Network 20 13 25 where
  owner i := ⟨i.val,by omega⟩
  face := Upper.FaceData.allFaces

def expectedFaces : Array (ℕ × ℕ × ℕ) :=
  (List.ofFn (fun f : Fin 25 =>
    ((network.face f 0).val,(network.face f 1).val,(network.face f 2).val))).toArray

def difference : DifferenceBounds 12 :=
  matrixBounds 12 ((rawDifferenceMatrix raw).getD #[])

def nodes : Array (Node 12 CycleCertificate ℕ) :=
  (decodeNodes 12 raw.nodes).getD #[]

def localNodeId (k : Fin 102) : ℕ :=
  Candidate.LocalBoxes.nodeIds[k.val]'(by rw [Candidate.LocalBoxes.nodeIds_size]; exact k.isLt)

def localCheck (index : ℕ) (box : AngleBox 12) : Bool :=
  (List.finRange 102).any (fun k =>
    decide (localNodeId k = index ∧ ∀ i : Fin 12,
      (Candidate.LocalBoxes.angle k i).lo ≤ (box i).lo ∧
      (box i).hi ≤ (Candidate.LocalBoxes.angle k i).hi))

theorem localCheck_sound (index : ℕ) (box : AngleBox 12)
    (hc : localCheck index box = true) (u : Fin 12 → ℝ) (hu : InBox box u) :
    ∃ k : Fin 102, localNodeId k = index ∧
      ∀ i, Contains (Candidate.LocalBoxes.angle k i) (u i) := by
  have hc' : ∃ k ∈ List.finRange 102,
      localNodeId k = index ∧ ∀ i : Fin 12,
        (Candidate.LocalBoxes.angle k i).lo ≤ (box i).lo ∧
        (box i).hi ≤ (Candidate.LocalBoxes.angle k i).hi := by
    simpa only [localCheck, List.any_eq_true, decide_eq_true_eq] using hc
  obtain ⟨k,_,hid,hsub⟩ := hc'
  refine ⟨k,hid,fun i => ?_⟩
  constructor
  · exact (show ((Candidate.LocalBoxes.angle k i).lo : ℝ) ≤ ((box i).lo : ℝ) by
      exact_mod_cast (hsub i).1).trans (hu i).1
  · exact (hu i).2.trans (by exact_mod_cast (hsub i).2)

def check : Bool :=
  decide (raw.boundary = 13 ∧ raw.faces = expectedFaces ∧ raw.nodes.size = 6171) &&
  (rawDifferenceMatrix raw).isSome && (decodeNodes 12 raw.nodes).isSome &&
  treeCheck nodes difference (builtDirectCheck network (DiskCovering.N20.Lower.Residual.Forest.ForceBuilder.edges raw)) localCheck

/-- Check the full candidate tree and its original ordered faces. -/
theorem check_true : check = true := by
  native_decide

def activeFullFaceData : Array (Fin 25) :=
  #[2,3,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24]

def activeFullFace : Fin 19 → Fin 25 :=
  fun i => activeFullFaceData.getD i.val 0

def activeVertex (v : Root.Vertex) : ℕ :=
  if v.val < 33 then v.val
  else 33 + (activeFullFace ⟨v.val-33,by omega⟩).val

def activeRod (e : Root.Rod) : RodForce :=
  ⟨activeVertex (Root.edges e).1,activeVertex (Root.edges e).2,⟨0,0⟩,0⟩

theorem active_rod_binding : ∀ e : Root.Rod, RodBinding network (activeRod e) := by
  native_decide

def restrict {r : ℝ} (x : Realization network r) (v : Root.Vertex) : Point :=
  flatten x (activeVertex v)

theorem restrict_rods {r : ℝ} (x : Realization network r) (e : Root.Rod) :
    sqDist (restrict x (Root.edges e).1) (restrict x (Root.edges e).2) ≤ r^2 := by
  change sqDist (flatten x (activeRod e).source) (flatten x (activeRod e).target) ≤ r^2
  rcases active_rod_binding e with ⟨i,hs,ht⟩ | ⟨i,hs,ht⟩ | ⟨f,j,hs,ht⟩
  · rw [hs,ht,flatten_anchor,flatten_center]
    exact x.left_rod i
  · rw [hs,ht,flatten_anchor,flatten_center]
    exact x.right_rod i
  · rw [hs,ht,flatten_witness,flatten_center]
    exact x.face_rod f j

theorem restrict_zero {r : ℝ} (x : Realization network r) : restrict x 0 = x.anchor 0 := by
  simpa [restrict,activeVertex] using flatten_anchor x (0 : Fin 13)

theorem restrict_anchor {r : ℝ} (x : Realization network r) (a : Root.Anchor) :
    restrict x (Root.anchor a) = x.anchor a.succ := by
  have hlt : (Root.anchor a).val < 33 := by dsimp [Root.anchor]; omega
  have he : activeVertex (Root.anchor a) = a.succ.val := by
    unfold activeVertex
    rw [ite_eq_left hlt]
    rfl
  unfold restrict
  rw [he,flatten_anchor]

/-- Candidate exclusion on the complete actual common angular domain.  No
assumption bounds the free centers or face witnesses near the proposed root.
All such control in LOCAL branches is supplied by the root isolation theorem. -/
theorem excludes {r : ℝ} (x : Realization network r) (u : Fin 12 → ℝ)
    (hr : 0 ≤ r) (hstrict : r < DiskCovering.N20.radius)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hM : InDifference difference u) : False := by
  have ht : treeCheck nodes difference
      (builtDirectCheck network (DiskCovering.N20.Lower.Residual.Forest.ForceBuilder.edges raw)) localCheck = true := by
    have h := check_true
    simp only [check, Bool.and_eq_true, and_assoc] at h
    exact h.2.2.2
  apply checkedDirectTree_excludes network (DiskCovering.N20.Lower.Residual.Forest.ForceBuilder.edges raw) nodes difference
    localCheck ht x u hr (hstrict.le.trans DiskCovering.N20.Root.radius_lt_searchBound.le)
    hbase hangle hM
  intro index box hlocal hbox
  obtain ⟨k,_,hk⟩ := localCheck_sound index box hlocal u hbox
  apply DiskCovering.N20.Lower.Candidate.no_strict_local_realization k u hk (restrict x) (s := r)
  · intro a
    rw [restrict_anchor,hangle]
  · exact (restrict_zero x).trans hbase
  · exact hr
  · exact hstrict
  · exact restrict_rods x

end DiskCovering.N20.Lower.Residual.Forest.CandidateTree
