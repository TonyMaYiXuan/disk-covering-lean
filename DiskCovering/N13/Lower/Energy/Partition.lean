module

public import DiskCovering.N13.Lower.Energy.Catalog
public import DiskCovering.N13.Lower.Combinatorics.Checker

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

abbrev Triple := Nat × Nat × Nat

def touches (b i : Nat) (t : Triple) : Bool :=
  [t.1,t.2.1,t.2.2].any fun v => v == i || v == (i+1)%b

/-- Bit zero denotes a direct contradiction. For each positive mask, the
bit indexed by that mask denotes a cap on the selected contiguous gaps. -/
def pairBit (b i j : Nat) : Nat := Id.run do
  let k := j-i
  if j ≤ i || min k (b-k) ≤ 2 then return 0
  let left := k*1127 < 7560
  let right := (b-k)*1127 < 7560
  if left && right then return 1
  let s := (2^k-1) * 2^i
  if left then return 2^s
  if right then return 2^(2^b-1-s)
  return 0

def contribution (b : Nat) (t : Triple) : Nat :=
  (List.range b).foldl (fun a i =>
    if touches b i t then
      (List.range b).foldl (fun v j => if touches b j t then v ||| pairBit b i j else v) a
    else a) 0

def signature (table : Array Nat) (b code : Nat) : Nat :=
  (Combinatorics.Orbit.faceIds b code).foldl (fun acc j => acc ||| table.getD j 0) 0

def key (c : Certificate) : Nat := c.masks.foldl (fun n m => n ||| 2^m) 0

def matching (c : Certificate) (b sig : Nat) : Bool :=
  c.boundary == b && key c == sig

def classify (table : Array Nat) (keys : List Nat) (b code : Nat) : Nat :=
  let sig := signature table b code
  if sig.testBit 0 then 0 else if sig ∈ keys then 1 else 2

def rowCheck (table : Array Nat) (keys : List Nat) (b : Nat) (r : Combinatorics.Orbit.Representative) : Bool :=
  decide (classify table keys b r.faces = r.kind)

def partitionCheck (b : Nat) (rows : List Combinatorics.Orbit.Representative) : Bool :=
  match decode catalogPayload with
  | none => false
  | some certs =>
      let keys := (certs.filter (fun c => c.boundary == b)).map key
      let table := Combinatorics.Orbit.triples.map (contribution b)
      rows.all (rowCheck table keys b)

/-- All classifications use the face data of the same row as the orbit audit. -/
theorem partition_sound {b : Nat} {rows : List Combinatorics.Orbit.Representative}
    (h : partitionCheck b rows = true) {r : Combinatorics.Orbit.Representative} (hr : r ∈ rows) :
    ∃ certs, decode catalogPayload = some certs ∧
      classify (Combinatorics.Orbit.triples.map (contribution b))
        ((certs.filter (fun c => c.boundary == b)).map key) b r.faces = r.kind := by
  unfold partitionCheck at h
  cases hd : decode catalogPayload with
  | none => simp [hd] at h
  | some certs =>
    rw [hd] at h
    have hc := List.all_eq_true.mp h r hr
    unfold rowCheck at hc
    exact ⟨certs,rfl,of_decide_eq_true hc⟩

end DiskCovering.N13.Lower.Energy.Metric
