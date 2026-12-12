module

public import DiskCovering.N20.Lower.Residual.ActualRoutes

@[expose] public section

/-!
All 64431 supplied noncandidate records.  Every direct tree is checked on its
own graph; every reuse row retrieves the exact preceding source index stored
in the literal input, fixes the actual center map, refines the entire source
angle domain and reruns every source leaf with target-witness routes.

The semantic result concerns actual network realizations in the computed
angular domain.  The separate geometric census must supply the corresponding
row, complete center/face identification and angular-domain theorem.
-/

namespace DiskCovering.N20.Lower.Residual.Forest
open Classification.LiteralTransport Geometry.UnitDiskVoronoi

def labelAt (row : RawRecord) (f : ℕ) (j : Fin 3) : ℕ :=
  let t := row.faces.getD f (0,0,0)
  if j.val = 0 then t.1 else if j.val = 1 then t.2.1 else t.2.2

def RawRecord.ValidAt (row : RawRecord) (n : ℕ) : Prop :=
  row.boundary = n+1 ∧ row.faces.size = 37-n ∧
    12 ≤ n+1 ∧ n+1 ≤ 14 ∧
    ∀ f : Fin (37-n), ∀ j : Fin 3, labelAt row f.val j < 20

instance (row : RawRecord) (n : ℕ) : Decidable (row.ValidAt n) := by
  unfold RawRecord.ValidAt
  infer_instance

def networkAt (n : ℕ) (row : RawRecord) (h : row.ValidAt n) :
    Network 20 (n+1) (37-n) where
  owner i := ⟨i.val,by have hi := i.isLt; have hn := h.2.2.2.1; omega⟩
  face f j := ⟨labelAt row f.val j,h.2.2.2.2 f j⟩

def RowInDifferenceAt (n : ℕ) (row : RawRecord) (u : Fin n → ℝ) : Prop :=
  ∃ M, rawDifferenceMatrix row = some M ∧ InDifference (matrixBounds n M) u

def directCheckAt (n : ℕ) (row : RawRecord) : Bool :=
  if h : row.ValidAt n then
    match rawDifferenceMatrix row, decodeNodes n row.nodes with
    | some M, some nodes => treeCheck nodes (matrixBounds n M)
        (builtDirectCheck (networkAt n row h) (ForceBuilder.edges row)) (fun _ _ => false)
    | _, _ => false
  else false

theorem directCheckAt_sound (n : ℕ) (row : RawRecord) (h : row.ValidAt n)
    (hc : directCheckAt n row = true) {r : ℝ}
    (x : Realization (networkAt n row h) r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hM : RowInDifferenceAt n row u) : False := by
  obtain ⟨M,hMatrix,hM⟩ := hM
  cases hn : decodeNodes n row.nodes with
  | none => simp [directCheckAt,h,hMatrix,hn] at hc
  | some nodes =>
    have ht : treeCheck nodes (matrixBounds n M)
        (builtDirectCheck (networkAt n row h) (ForceBuilder.edges row))
        (fun _ _ => false) = true := by
      simpa [directCheckAt,h,hMatrix,hn] using hc
    apply checkedDirectTree_excludes (networkAt n row h) (ForceBuilder.edges row)
      nodes (matrixBounds n M) (fun _ _ => false) ht x u hr hrU hbase hangle hM
    intro _ _ hfalse
    simp at hfalse

def RawRecord.MapValid (row : RawRecord) : Prop :=
  row.reuse.size = 20 ∧ ∀ i : Fin 20, row.reuse.getD i.val 0 < 20

instance (row : RawRecord) : Decidable row.MapValid := by
  unfold RawRecord.MapValid
  infer_instance

def centerMapAt (row : RawRecord) (h : row.MapValid) : Fin 20 → Fin 20 :=
  fun i => ⟨row.reuse.getD i.val 0,h.2 i⟩

def reuseCheckAt (n : ℕ) (source target : RawRecord) : Bool :=
  if hs : source.ValidAt n then
    if ht : target.ValidAt n then
      if hm : target.MapValid then
        match rawDifferenceMatrix source, rawDifferenceMatrix target, decodeNodes n source.nodes with
        | some Ms, some Mt, some nodes =>
          let S := networkAt n source hs
          let T := networkAt n target ht
          let m := centerMapAt target hm
          let options := routeOptions S T m
          source.reuse.isEmpty && target.nodes.isEmpty &&
            refinesCheck (matrixBounds n Mt) (matrixBounds n Ms) &&
            treeCheck nodes (matrixBounds n Ms)
              (builtRoutedCheck S T (ForceBuilder.edges source) m options) (fun _ _ => false)
        | _, _, _ => false
      else false
    else false
  else false

theorem reuseCheckAt_sound (n : ℕ) (source target : RawRecord)
    (ht : target.ValidAt n) (hc : reuseCheckAt n source target = true)
    {r : ℝ} (x : Realization (networkAt n target ht) r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hM : RowInDifferenceAt n target u) : False := by
  obtain ⟨Mt,hMt,hM⟩ := hM
  by_cases hs : source.ValidAt n
  · by_cases hm : target.MapValid
    · cases hMs : rawDifferenceMatrix source with
      | none => simp [reuseCheckAt,hs,ht,hm,hMs,hMt] at hc
      | some Ms =>
        cases hn : decodeNodes n source.nodes with
        | none => simp [reuseCheckAt,hs,ht,hm,hMs,hMt,hn] at hc
        | some nodes =>
          have hchecks : source.reuse.isEmpty = true ∧ target.nodes.isEmpty = true ∧
              refinesCheck (matrixBounds n Mt) (matrixBounds n Ms) = true ∧
              treeCheck nodes (matrixBounds n Ms)
                (builtRoutedCheck (networkAt n source hs) (networkAt n target ht)
                  (ForceBuilder.edges source) (centerMapAt target hm)
                  (routeOptions (networkAt n source hs) (networkAt n target ht)
                    (centerMapAt target hm))) (fun _ _ => false) = true := by
            simpa only [reuseCheckAt,dite_eq_left hs,dite_eq_left ht,dite_eq_left hm,hMs,hMt,hn,
              Bool.and_eq_true,and_assoc] using hc
          exact checkedRoutedTree_excludes (networkAt n source hs) (networkAt n target ht)
            (ForceBuilder.edges source) (centerMapAt target hm)
            (routeOptions (networkAt n source hs) (networkAt n target ht) (centerMapAt target hm))
            nodes (matrixBounds n Ms) (matrixBounds n Mt) hchecks.2.2.1 hchecks.2.2.2
            x u hr hrU hbase hangle hM
    · simp [reuseCheckAt,hs,ht,hm] at hc
  · simp [reuseCheckAt,hs] at hc

/-- A row exclusion is about the physical network determined by this very row. -/
def RowExcluded (row : RawRecord) : Prop :=
  ∀ n (h : row.ValidAt n) {r : ℝ} (x : Realization (networkAt n row h) r)
    (u : Fin n → ℝ), 0 ≤ r → r ≤ (27084817843999 : ℝ)/10^14 →
    x.anchor 0 = (1,0) → (∀ i, x.anchor i.succ = boundaryPoint (u i)) →
    RowInDifferenceAt n row u → False

def recordCheck (offset : Nat) (rows : Array RawRecord) (i : Nat) (row : RawRecord) : Bool :=
  let n := row.boundary - 1
  row.shapeCheck (offset + i) &&
    (if row.reuse.isEmpty then directCheckAt n row
     else decide (offset ≤ row.sourceIndex ∧ row.sourceIndex < offset + i) &&
       match rows[row.sourceIndex - offset]? with
       | none => false
       | some source => reuseCheckAt n source row)

theorem excluded_of_recordCheck (offset : Nat) (rows : Array RawRecord)
    (i : Nat) (row : RawRecord) (hc : recordCheck offset rows i row = true) :
    RowExcluded row := by
  intro n h r x u hr hrU hbase hangle hM
  have hn : row.boundary - 1 = n := by have he := h.1; omega
  unfold recordCheck at hc
  rw [hn] at hc
  have hcheck := (Bool.and_eq_true_iff.mp hc).2
  cases hempty : row.reuse.isEmpty with
  | true =>
    exact directCheckAt_sound n row h (by simpa [hempty] using hcheck)
      x u hr hrU hbase hangle hM
  | false =>
    cases hsource : rows[row.sourceIndex - offset]? with
    | none => simp [hempty,hsource] at hcheck
    | some source =>
      simp only [hempty, Bool.false_eq_true, ite_false, hsource,
        Bool.and_eq_true] at hcheck
      have h' := hcheck.2
      exact reuseCheckAt_sound n source row h h' x u hr hrU hbase hangle hM

end DiskCovering.N20.Lower.Residual.Forest
