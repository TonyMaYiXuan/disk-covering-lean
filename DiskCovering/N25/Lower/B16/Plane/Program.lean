module

public import DiskCovering.N25.Lower.B16.Plane.Actual
public import DiskCovering.N25.Lower.Exact.LinearCertificate
public import DiskCovering.Energy.Graph.SparseGramData
public import DiskCovering.Exact.Certificate.PackedData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Program
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Exact.LinearCertificate DiskCovering.Exact.Certificate.CompactData

/-- The source index is the row of the original geometric builder, before
retaining just the positive prices in this complete contraction epoch. -/
structure Stage where
  core : Nat
  marked : Nat
  epoch : Nat
  last : Bool
  source : Array Nat
  bounds : Box
  rows : Array Row
  cuts : List Combination
  deriving Inhabited

def readRow : Reader Row := fun c => do
  let (f,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readPhaseEntry c
  let (b,c) ← DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  return (⟨f,b⟩,c)

def readCut : Reader Combination := fun c => do
  let (goal,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readPhaseEntry c
  let (terms,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readPhaseEntry c
  let (bound,c) ← DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  return (⟨goal,terms,bound⟩,c)

def readStage : Reader Stage := fun c => do
  let (k,c) ← readNat c
  let (d,c) ← readNat c
  let (t,c) ← readNat c
  let (tag,c) ← readNat c
  let (source,c) ← readArray readNat c
  let (lo,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  let (hi,c) ← readArray DiskCovering.Energy.Graph.Exact.SparseGram.readRational c
  let (rows,c) ← readArray readRow c
  let (cuts,c) ← readList readCut c
  if tag>1 then none else return (⟨k,d,t,tag==1,source,⟨lo,hi⟩,rows,cuts⟩,c)

def check (k d t : Nat) (closing : Bool) (s : Stage) : Bool :=
  decide (s.core=k ∧ s.marked=d ∧ s.epoch=t ∧ s.last=closing ∧
    s.source.size=s.rows.size ∧ s.bounds.lower.size=s.bounds.upper.size) &&
  s.cuts.all (checkCombination s.bounds s.rows) &&
  (if closing then match s.cuts with
    | [c] => decide (c.objective=#[] ∧ c.claimed<0)
    | _ => false
   else !s.cuts.isEmpty)

def Feasible (s : Stage) (x : Fin s.bounds.lower.size → ℝ) : Prop :=
  s.bounds.Contains x ∧ ∀ r∈s.rows.toList,r.Holds x

theorem cut_sound {k d t : Nat} {b : Bool} {s : Stage} (h : check k d t b s=true)
    (x : Fin s.bounds.lower.size → ℝ) (hx : Feasible s x) (c : Combination) (hc : c∈s.cuts) :
    c.row.Holds x := by
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact combination_sound s.bounds s.rows c (List.all_eq_true.mp hh c hc) x hx.1 hx.2

theorem closes {k d t : Nat} {s : Stage} (h : check k d t true s=true)
    (x : Fin s.bounds.lower.size → ℝ) (hx : Feasible s x) : False := by
  have ht := (Bool.and_eq_true_iff.mp h).2
  cases hcuts : s.cuts with
  | nil => simp [hcuts] at ht
  | cons c rest =>
    cases rest with
    | nil =>
      have hs : c.objective=#[] ∧ c.claimed<0 := of_decide_eq_true (by simpa [hcuts] using ht)
      have hc := cut_sound h x hx c (by rw [hcuts]; simp)
      change eval _ c.objective x ≤ (c.claimed : ℝ) at hc
      have hz (i : Nat) : coefficient #[] i=0 := by
        dsimp only [coefficient]
        exact Fin.sum_univ_zero _
      rw [hs.1] at hc
      simp only [eval,hz,Rat.cast_zero,zero_mul,Finset.sum_const_zero] at hc
      have hn : (c.claimed : ℝ)<0 := by exact_mod_cast hs.2
      exact (not_lt_of_ge hc) hn
    | cons b bs => simp [hcuts] at ht

structure Checked (k d t : Nat) (closing : Bool) where
  stage : Stage
  checked : check k d t closing stage=true

def ofBlock (k d t : Nat) (closing : Bool) (rows : List Stage) (hsize : rows.length=1)
    (hchecked : rows.all (check k d t closing)=true) : Checked k d t closing :=
  let i : Fin rows.length := ⟨0,by omega⟩
  ⟨rows.get i,List.all_eq_true.mp hchecked (rows.get i) (List.get_mem rows i)⟩

structure Schedule (k d steps : Nat) where
  stage : (i : Fin steps) → Checked k d i.val false
  final : Checked k d steps true

/-- All dependencies in a spatial certificate advance to a strictly later
epoch. The interior comparisons of an epoch stay on its one common vector. -/
structure Realization {k d n : Nat} (S : Schedule k d n) where
  point : (i : Fin n) → Fin (S.stage i).stage.bounds.lower.size → ℝ
  lastPoint : Fin S.final.stage.bounds.lower.size → ℝ
  firstUse : ∀ i : Fin n,
    (∀ j : Fin n,j.val < i.val → ∀ c∈(S.stage j).stage.cuts,c.row.Holds (point j)) →
    Feasible (S.stage i).stage (point i)
  lastUse : (∀ j : Fin n,∀ c∈(S.stage j).stage.cuts,c.row.Holds (point j)) →
    Feasible S.final.stage lastPoint

theorem refute {k d n : Nat} {S : Schedule k d n} (R : Realization S) : False := by
  have all : ∀ v : Nat,∀ i : Fin n,i.val=v →
      ∀ c∈(S.stage i).stage.cuts,c.row.Holds (R.point i) := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro i hv c hc
      apply cut_sound (S.stage i).checked (R.point i) _ c hc
      apply R.firstUse
      intro j hj
      exact ih j.val (hj.trans_le hv.le) j rfl
  exact closes S.final.checked R.lastPoint (R.lastUse (fun j => all j.val j rfl))

end DiskCovering.N25.Lower.B16.Plane.Program
