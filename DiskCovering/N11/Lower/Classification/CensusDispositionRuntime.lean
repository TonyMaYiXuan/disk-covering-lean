module

public import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks

@[expose] public section

/-! A row uses the same graph for every anchor pair, and the same Farkas row
is reused by many classified states. Cache graph adjacency and reachability
layers, and inherit Farkas arithmetic from the already checked table. The
kernel refinement below still proves the original `classifyRows` Bool. -/
namespace DiskCovering.N11.Lower.Classification

set_option maxHeartbeats 0

def graphAdjacency (s : CensusState11) : Array (List Edge) :=
  let edges := graphEdges s
  Array.ofFn fun i : Fin (nodeCount s) => edges.filter fun e => decide (e.1 = i.val)

def outgoingMemo (s : CensusState11) (adj : Array (List Edge)) (src : Nat) : List Edge :=
  match adj[src]? with
  | none => outgoingEdges s src
  | some edges => edges

theorem outgoingMemo_eq (s : CensusState11) (src : Nat) :
    outgoingMemo s (graphAdjacency s) src = outgoingEdges s src := by
  unfold outgoingMemo
  cases h : (graphAdjacency s)[src]? with
  | none => rfl
  | some edges =>
      obtain ⟨hi, hentry⟩ := Array.getElem?_eq_some_iff.mp h
      simpa only [graphAdjacency, Array.getElem_ofFn, outgoingEdges] using hentry.symm

def walkFrontierMemo (s : CensusState11) (adj : Array (List Edge)) (src : Nat) :
    Nat → List Nat
  | 0 => [src]
  | n + 1 => ((walkFrontierMemo s adj src n).flatMap fun u =>
      (outgoingMemo s adj u).map fun e => e.2).eraseDups

theorem walkFrontierMemo_eq (s : CensusState11) (src n : Nat) :
    walkFrontierMemo s (graphAdjacency s) src n = walkFrontier s src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [walkFrontierMemo, walkFrontier, walkFrontierStep, ih, outgoingMemo_eq]

def reachabilityLayers (s : CensusState11) (adj : Array (List Edge))
    (src last : Nat) : Array (List Nat) :=
  Array.ofFn fun k : Fin (last + 1) => walkFrontierMemo s adj src k.val

theorem reachabilityLayers_get (s : CensusState11) (src last k : Nat)
    (vertices : List Nat)
    (h : (reachabilityLayers s (graphAdjacency s) src last)[k]? = some vertices) :
    vertices = walkFrontier s src k := by
  obtain ⟨hi, hentry⟩ := Array.getElem?_eq_some_iff.mp h
  simpa only [reachabilityLayers, Array.getElem_ofFn, walkFrontierMemo_eq] using hentry.symm

def shortestWalkMemo (r : FarkasRow11) (layers : Array (List Nat)) (i j : Nat) : Bool :=
  let d := distanceAt r i j
  match layers[d]? with
  | none => false
  | some vertices => decide (j ∈ vertices) &&
      (List.range d).all fun k =>
        match layers[k]? with
        | none => false
        | some prior => decide (j ∉ prior)

theorem shortestWalkMemo_sound (s : CensusState11) (r : FarkasRow11)
    (layers : Array (List Nat)) (i j : Nat)
    (hlayers : ∀ k vertices, layers[k]? = some vertices →
      vertices = walkFrontier s i k)
    (h : shortestWalkMemo r layers i j = true) : shortestWalkCheck s r i j = true := by
  unfold shortestWalkMemo at h
  dsimp only at h
  cases hd : layers[distanceAt r i j]? with
  | none => simp only [hd, Bool.false_eq_true] at h
  | some vertices =>
      rw [hd] at h
      obtain ⟨hpath, hprior⟩ := Bool.and_eq_true_iff.mp h
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa only [hlayers _ _ hd] using hpath
      · apply List.all_eq_true.mpr
        intro k hk
        have hcheck := List.all_eq_true.mp hprior k hk
        cases hp : layers[k]? with
        | none => simp only [hp, Bool.false_eq_true] at hcheck
        | some prior => simpa only [hp, hlayers _ _ hp] using hcheck

def distanceMatrixMemo (s : CensusState11) (r : FarkasRow11) : Bool :=
  let adj := graphAdjacency s
  let last := r.distances.foldl max 0
  (List.range r.boundaryCount).all fun i =>
    let layers := reachabilityLayers s adj i last
    (List.range r.boundaryCount).all fun j => shortestWalkMemo r layers i j

theorem distanceMatrixMemo_sound (s : CensusState11) (r : FarkasRow11)
    (h : distanceMatrixMemo s r = true) : distanceMatrixCheck s r = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hrow := List.all_eq_true.mp h i hi
  apply List.all_eq_true.mpr
  intro j hj
  exact shortestWalkMemo_sound s r _ i j
    (reachabilityLayers_get s i _)
    (List.all_eq_true.mp hrow j hj)

def checkFarkasStateMemo (r : FarkasRow11) (s : CensusState11) : Bool :=
  decide (r.boundaryCount = s.boundaryCount ∧ nodeCount s ≤ 31 ∧
    (∀ i < r.boundaryCount, ∀ j < r.boundaryCount,
      distanceAt r i j < nodeCount s)) && distanceMatrixMemo s r

theorem farkasTable_member_checks (table : Array FarkasRow11) (B expected : Nat)
    (ht : checkFarkasTable table B expected = true) (r : FarkasRow11)
    (hr : r ∈ table.toList) :
    checkFarkasDimensions r = true ∧ checkFarkasArithmetic r = true := by
  have hall := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
  obtain ⟨i, hi, hentry⟩ := Array.mem_iff_getElem.mp (by simpa using hr)
  have hcheck := Array.all_eq_true.mp hall i hi
  rw [hentry] at hcheck
  exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).2,
    (Bool.and_eq_true_iff.mp hcheck).2⟩

theorem checkFarkasStateMemo_sound (r : FarkasRow11) (s : CensusState11)
    (hdim : checkFarkasDimensions r = true) (harith : checkFarkasArithmetic r = true)
    (h : checkFarkasStateMemo r s = true) : checkFarkasForState r s = true := by
  obtain ⟨hlocal, hdist⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hB, hn, hbounded⟩ := of_decide_eq_true hlocal
  apply decide_eq_true
  exact ⟨hB, hdim, harith, hn, hbounded, distanceMatrixMemo_sound s r hdist⟩

def classifyOneMemo (s : CensusState11) (key : Array Nat)
    (farkas : Array FarkasRow11) (survivors : List CensusState11) : Bool :=
  let survivor := survivorMem s survivors
  match lookupFarkasByDistance farkas key with
  | none => survivor
  | some f => !survivor && checkFarkasStateMemo f s

theorem classifyOneMemo_sound (s : CensusState11) (key : Array Nat)
    (farkas : Array FarkasRow11) (survivors : List CensusState11) (B expected : Nat)
    (ht : checkFarkasTable farkas B expected = true)
    (h : classifyOneMemo s key farkas survivors = true) :
    classifyOne s key farkas survivors = true := by
  cases hl : lookupFarkasByDistance farkas key with
  | none => simpa only [classifyOne, classifyOneMemo, hl] using h
  | some r =>
      have hr : r ∈ farkas.toList := List.mem_of_find?_eq_some hl
      obtain ⟨hdim, harith⟩ := farkasTable_member_checks farkas B expected ht r hr
      have hparts := Bool.and_eq_true_iff.mp (show
        (!survivorMem s survivors && checkFarkasStateMemo r s) = true by
          simpa only [classifyOneMemo, hl] using h)
      simpa only [classifyOne, hl] using Bool.and_eq_true_iff.mpr
        ⟨hparts.1, checkFarkasStateMemo_sound r s hdim harith hparts.2⟩

def classifyRowsMemo (rows : Array CensusState11) (keys : Array (Array Nat))
    (farkas : Array FarkasRow11) (survivors : List CensusState11) : Bool :=
  decide (keys.size = rows.size) &&
  (List.range rows.size).all fun i =>
    match rows[i]?, keys[i]? with
    | some s, some key => classifyOneMemo s key farkas survivors
    | _, _ => false

theorem classifyRowsMemo_sound (rows : Array CensusState11) (keys : Array (Array Nat))
    (farkas : Array FarkasRow11) (survivors : List CensusState11) (B expected : Nat)
    (ht : checkFarkasTable farkas B expected = true)
    (h : classifyRowsMemo rows keys farkas survivors = true) :
    classifyRows rows keys farkas survivors = true := by
  obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hlen, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hrow := List.all_eq_true.mp hall i hi
  cases hr : rows[i]? with
  | none => simpa only [hr] using hrow
  | some s =>
      cases hk : keys[i]? with
      | none => simpa only [hr, hk] using hrow
      | some key =>
          simpa only [hr, hk] using classifyOneMemo_sound s key farkas survivors B expected ht
            (by simpa only [hr, hk] using hrow)

end DiskCovering.N11.Lower.Classification
