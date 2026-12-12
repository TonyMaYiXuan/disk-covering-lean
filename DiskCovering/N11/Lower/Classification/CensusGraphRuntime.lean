module

public import DiskCovering.N11.Lower.Classification.CensusDispositionRuntime

@[expose] public section

/-! The classification key runs BFS from every boundary anchor. Build the
original neighbor lists once per graph, retaining their exact order, and reuse
them for every queue step and source. All definitions agree with the original
BFS for arbitrary states and queues, without a graph-validity assumption. -/
namespace DiskCovering.N11.Lower.Classification

def graphNeighbors (s : CensusState11) : Array (List Nat) :=
  let edges := graphEdges s
  Array.ofFn fun i : Fin (nodeCount s) => neighborsFrom edges i.val

def neighborsMemo (s : CensusState11) (adj : Array (List Nat)) (src : Nat) : List Nat :=
  match adj[src]? with
  | none => neighborsFrom (graphEdges s) src
  | some vertices => vertices

theorem neighborsMemo_eq (s : CensusState11) (src : Nat) :
    neighborsMemo s (graphNeighbors s) src = neighborsFrom (graphEdges s) src := by
  unfold neighborsMemo
  cases h : (graphNeighbors s)[src]? with
  | none => rfl
  | some vertices =>
      obtain ⟨hi, hentry⟩ := Array.getElem?_eq_some_iff.mp h
      simpa only [graphNeighbors, Array.getElem_ofFn] using hentry.symm

def bfsDistancesMemo (s : CensusState11) (adj : Array (List Nat))
    (dist : Array Nat) (queue : List Nat) : Nat → Array Nat
  | 0 => dist
  | fuel + 1 =>
      match queue with
      | [] => dist
      | u :: rest =>
          let du := dist[u]?.getD 999
          let (dist', discovered) := (neighborsMemo s adj u).foldl
            (fun (acc : Array Nat × List Nat) v =>
              if acc.1[v]?.getD 999 = 999 then
                (acc.1.set! v (du + 1), acc.2 ++ [v])
              else acc)
            (dist, [])
          bfsDistancesMemo s adj dist' (rest ++ discovered) fuel

theorem bfsDistancesMemo_eq (s : CensusState11) (fuel : Nat)
    (dist : Array Nat) (queue : List Nat) :
    bfsDistancesMemo s (graphNeighbors s) dist queue fuel =
      bfsDistancesFuel (graphEdges s) dist queue fuel := by
  induction fuel generalizing dist queue with
  | zero => rfl
  | succ fuel ih =>
      cases queue <;>
        simp only [bfsDistancesMemo, bfsDistancesFuel, neighborsMemo_eq, ih]

def graphAnchorDistanceMatrixMemo (s : CensusState11) : Array Nat :=
  let adj := graphNeighbors s
  let n := nodeCount s
  ((List.range s.boundaryCount).flatMap fun source =>
    let start := (Array.replicate n 999).set! source 0
    let ds := bfsDistancesMemo s adj start [source] (n + 1)
    (List.range s.boundaryCount).map fun target => ds[target]?.getD 999).toArray

theorem graphAnchorDistanceMatrixMemo_eq :
    graphAnchorDistanceMatrixMemo = graphAnchorDistanceMatrix := by
  funext s
  simp only [graphAnchorDistanceMatrixMemo, graphAnchorDistanceMatrix,
    bfsDistancesMemo_eq, bfsDistances]

end DiskCovering.N11.Lower.Classification
