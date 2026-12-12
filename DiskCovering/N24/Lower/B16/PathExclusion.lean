module

public import DiskCovering.N24.Lower.Exact.Kernels.RodWindows
public import DiskCovering.N24.Lower.B16.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PathExclusion
open DiskCovering.N24.Lower.Minimality (comparisonQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N24.Lower.Exact.Kernels.RodWindows Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Root.IntegerDifferenceClosure
open DiskCovering.N24.Lower.B16.StressPacket (V site)
abbrev I := Fin 16

structure Path where
  cap : Pair 16
  walk : List V
structure Row where
  word : List ℕ
  index : ℕ
  rods : List (V × V)
  paths : List Path
  iterations : ℕ
  diagonal : I

def base : Table := matrixOfFn fun i j : I =>
  if i=j then 0 else if (i.val+1)%16=j.val then 788880-(if j.val=0 then unit else 0)
  else if (j.val+1)%16=i.val then (if i.val=0 then unit else 0) else top

def walkCheck (rods : List (V × V)) : V → List V → V → Bool
  | i, [], j => decide (i=j)
  | i, h::t, j => decide ((i,h)∈rods ∨ (h,i)∈rods) && walkCheck rods h t j

def pin (i : I) : V := ⟨24+i.val,by omega⟩

def Path.check (rods : List (V × V)) (p : Path) : Bool :=
  decide (p.cap.i < p.cap.j ∧ p.cap.k.val ≠ 0 ∧ p.walk.length=p.cap.k.val) &&
    walkCheck rods (pin p.cap.i) p.walk (pin p.cap.j)

def Row.check (r : Row) := r.paths.all (Path.check r.rods) &&
  decide (read (rounds (r.paths.map Path.cap) r.iterations base) r.diagonal r.diagonal < 0)

def finRead (k : ℕ) : Reader (Fin k) := fun c => do
  let (i,c) ← readNat c
  if h : i<k then return (⟨i,h⟩,c) else none
def readEdge : Reader (V × V) := fun c => do
  let (i,c) ← finRead 80 c
  let (j,c) ← finRead 80 c
  return ((i,j),c)
def readPath : Reader Path := fun c => do
  let (i,c) ← finRead 16 c
  let (j,c) ← finRead 16 c
  let (w,c) ← readList (finRead 80) c
  if h : w.length < 9 then return (⟨⟨i,j,⟨w.length,h⟩⟩,w⟩,c) else none
def readRow : Reader Row := fun c => do
  let (word,c) ← readMany readNat 7 c
  let (j,c) ← readNat c
  let (e,c) ← readList readEdge c
  let (w,c) ← readList readPath c
  let (n,c) ← readNat c
  let (i,c) ← finRead 16 c
  return (⟨word,j,e,w,n,i⟩,c)
def decode (p : Payload) := parse p (readList readRow)

noncomputable section

theorem walk_sound {r : ℝ} (z : V → Point) {rods : List (V × V)}
    (h : ∀ e∈rods, length (vsub (z e.1) (z e.2)) ≤ r) (i j : V) (w : List V)
    (hw : walkCheck rods i w j = true) : Chain z r i w j := by
  induction w generalizing i with
  | nil =>
    change i = j
    exact of_decide_eq_true hw
  | cons k ks ih =>
    obtain ⟨he,hl⟩ := Bool.and_eq_true_iff.mp hw
    refine ⟨?_,ih k hl⟩
    rcases of_decide_eq_true he with a|a
    · exact h _ a
    · have H := h _ a
      have eq : length (vsub (z i) (z k)) = length (vsub (z k) (z i)) := by
        apply le_antisymm <;> apply (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mp <;>
          rw [length_sq,length_sq] <;> dsimp [sqNorm,vsub] <;> nlinarith
      exact eq ▸ H

/-- The only geometric inputs are positions, actual unit-circle lifts and upper bounds on named original rods. -/
theorem Row.sound (r : Row) (hc : r.check=true) (t : I → ℝ) (z : V → Point)
    (ht : ∀ i j, i<j → t j-t i ∈ Set.Icc (0:ℝ) 1)
    (hgap : Bounds (fun i => (unit:ℝ)*t i) base)
    (hpin : ∀ i, z (pin i)=boundaryPoint (t i))
    (hrod : ∀ e∈r.rods,length (vsub (z e.1) (z e.2))≤(comparisonQ:ℝ)) : False := by
  obtain ⟨hp,hd⟩ := Bool.and_eq_true_iff.mp hc
  apply negative_diagonal (rounds_sound _ _ _ hgap ?_) r.diagonal (of_decide_eq_true hd)
  intro p h
  obtain ⟨w,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨fine,path⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp w hm)
  obtain ⟨hij,hk,hn⟩ := of_decide_eq_true fine
  have H := chain_length z (comparisonQ:ℝ) _ _ w.walk (walk_sound z hrod _ _ _ path)
  rw [hpin,hpin,hn] at H
  have eq : length (vsub (boundaryPoint (t w.cap.i)) (boundaryPoint (t w.cap.j))) =
      length (vsub (boundaryPoint (t w.cap.j)) (boundaryPoint (t w.cap.i))) := by
    unfold length
    congr 1
    dsimp [sqNorm,vsub]
    ring
  rw [eq] at H
  have A := chord_alternative hk (ht _ _ hij) H
  rcases A with a|b
  · left
    unfold turnCap at a
    push_cast at a
    norm_num [unit] at a ⊢
    linarith
  · right
    unfold turnCap at b
    push_cast at b ⊢
    norm_num [unit] at b ⊢
    linarith

end
end DiskCovering.N24.Lower.B16.PathExclusion
