module

public import DiskCovering.N20.Lower.Residual.ForceBuilder
public import DiskCovering.N20.Lower.Residual.Transport

@[expose] public section

/-! Actual finite input adapters.  All graph labels and split axes are range
checked before they become `Fin` indices.  A source row's own ordered faces
determine its 58-node network and difference matrix.  The final semantic
theorem exposes the actual angular-domain obligation instead of presuming
that arbitrary covers have already been classified. -/

namespace DiskCovering.N20.Lower.Residual.Forest

open Classification.LiteralTransport Geometry.UnitDiskVoronoi

abbrev RawMatrix := Array (Array ℤ)

def matrixGet (M : RawMatrix) (i j : ℕ) : ℤ := (M.getD i #[]).getD j 0

def matrixMin (M : RawMatrix) (i j : ℕ) (value : ℤ) : RawMatrix :=
  M.set! i ((M.getD i #[]).set! j (min (matrixGet M i j) value))

def rawDifferenceMatrix (row : RawRecord) : Option RawMatrix := Id.run do
  let B := row.boundary
  if ¬ (12 ≤ B ∧ B ≤ 14) then return none
  if !(row.faces.all (fun (a,b,c) => decide (a < 20 ∧ b < 20 ∧ c < 20))) then
    return none
  let mut adj : Array (Finset ℕ) := Array.replicate 20 ∅
  for (a,b,c) in row.faces do
    adj := adj.set! a ((adj.getD a ∅) ∪ {b,c})
    adj := adj.set! b ((adj.getD b ∅) ∪ {a,c})
    adj := adj.set! c ((adj.getD c ∅) ∪ {a,b})
  let mut M : RawMatrix := Array.replicate B (Array.replicate B (10^9))
  for i in List.range B do
    M := matrixMin M i i 0
    let j := (i+1)%B
    M := matrixMin M i j (873043 - if j = 0 then 10000000 else 0)
    M := matrixMin M j i (if j = 0 then 10000000 else 0)
  for i in List.range B do
    let reach0 : Finset ℕ := {i,(i+1)%B}
    let reach1 := reach0 ∪ reach0.biUnion (fun v => adj.getD v ∅)
    let reach2 := reach1 ∪ reach1.biUnion (fun v => adj.getD v ∅)
    for j in List.range B do
      if i < j then
        let ends : Finset ℕ := {j,(j+1)%B}
        let cap : Option ℕ :=
          if (reach0 ∩ ends).Nonempty then some 873043
          else if (reach1 ∩ ends).Nonempty then some 1822179
          else if (reach2 ∩ ends).Nonempty then some 3019184 else none
        match cap with
        | none => pure ()
        | some c =>
          let k := j-i
          if c < min k (B-k)*873043 then
            let fw := k*873043 < 10000000-c
            let bw := (B-k)*873043 < 10000000-c
            if fw ∧ bw then return none
            if fw then M := matrixMin M i j c
            if bw then M := matrixMin M j i ((c : ℤ)-10000000)
  for k in List.range B do
    for i in List.range B do
      for j in List.range B do
        M := matrixMin M i j (matrixGet M i k + matrixGet M k j)
  if !((List.range B).all (fun i => decide (matrixGet M i i = 0))) then return none
  return some M

def matrixBounds (n : ℕ) (M : RawMatrix) : DifferenceBounds n :=
  fun i j => (matrixGet M i.val j.val : ℚ)/10000000

def decodeNode (n index : ℕ) : RawNode → Option (Node n CycleCertificate ℕ)
  | .dual c => some (.dual c)
  | .split axis mid left right =>
    if h : axis < n then some (.split ⟨axis,h⟩ mid left right) else none
  | .empty => some .empty
  | .localLeaf originalIndex =>
    if originalIndex = index then some (.localLeaf index) else none

def decodeNodes (n : ℕ) (nodes : Array RawNode) :
    Option (Array (Node n CycleCertificate ℕ)) := do
  (Array.range nodes.size).mapM (fun index => do decodeNode n index (← nodes[index]?))

def builtDirectCheck {n F : ℕ} (G : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (cycle : CycleCertificate) (b : AngleBox n) : Bool :=
  match ForceBuilder.build ed cycle b with
  | none => false
  | some c => directLeafCheck G c b

theorem builtDirect_sound {n F : ℕ} (G : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (cycle : CycleCertificate) (b : AngleBox n)
    (hc : builtDirectCheck G ed cycle b = true)
    {r : ℝ} (x : Realization G r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hu : InBox b u) : False := by
  cases hbuild : ForceBuilder.build ed cycle b with
  | none => simp [builtDirectCheck, hbuild] at hc
  | some c =>
    exact directLeaf_sound G c b (by simpa [builtDirectCheck,hbuild] using hc)
      x u hr hrU hbase hangle hu

theorem checkedDirectTree_excludes {n F : ℕ} (G : Network 20 (n+1) F)
    (ed : Array (ℕ × ℕ)) (nodes : Array (Node n CycleCertificate ℕ))
    (M : DifferenceBounds n) (localCheck : ℕ → AngleBox n → Bool)
    (hc : treeCheck nodes M (builtDirectCheck G ed) localCheck = true)
    {r : ℝ} (x : Realization G r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ (27084817843999 : ℝ)/10^14)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i))
    (hM : InDifference M u)
    (localSound : ∀ index b, localCheck index b = true → InBox b u → False) : False := by
  apply treeCheck_sound nodes M (builtDirectCheck G ed) localCheck
    (fun v => v = u) ?_ ?_ hc u rfl hM
  · intro data box v h hv hb
    subst v
    exact builtDirect_sound G ed data box h x u hr hrU hbase hangle hb
  · intro index box v h hv hb
    subst v
    exact localSound index box h hb

end DiskCovering.N20.Lower.Residual.Forest
