module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFinite
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreMasks

@[expose] public section

/-! A whole family of central graphs is covered by a union of physical source masks.
The global completion index has no owner word or ear coordinate. -/
namespace DiskCovering.N27.Classification.B15TenSharedCoverage
open B15TenFinite B15TenSharedCore Residual B15TenAnnulus Exact.TwoDeepGraph

structure Exterior where
  edges : Vector (Vector Bool 27) 27
  deriving DecidableEq, Repr

def Exterior.edge (o : Exterior) (a b : Fin 27) := (o.edges.get a).get b

@[noinline] def exterior (w : Fin 2967) (e : EarChoice) : Exterior where
  edges := (FiniteTable.materialize (annulusAdj w e)).rows

private theorem exterior_edge (w : Fin 2967) (e : EarChoice) :
    (exterior w e).edge = annulusAdj w e :=
  FiniteTable.materialize_get _

def pairMask (o : Exterior) (p : CoreRow) (a b : Fin 27) : Nat :=
  if a=b then p.full
  else if ha : 15 ≤ a.val then
    if hb : 15 ≤ b.val then p.edge ⟨a.val-15,by have := a.isLt; omega⟩ ⟨b.val-15,by have := b.isLt; omega⟩
    else if o.edge a b then p.full else 0
  else if o.edge a b then p.full else 0

private theorem pair_bit (w : Fin 2967) (e : EarChoice) (r : CoreRow) (checked : r.check = true) (i : Fin r.count) (a b : Fin 27) :
    (pairMask (exterior w e) r a b).testBit i.val =
      (decide (a=b) || adjacency w e (r.graph i) a b) := by
  by_cases hab : a=b
  · simp only [pairMask,ite_eq_left hab,full_bit r checked i,decide_eq_true hab,Bool.true_or]
  · simp only [pairMask,ite_eq_right hab,decide_eq_false hab,Bool.false_or,adjacency,exterior_edge]
    by_cases ha : 15 ≤ a.val <;> by_cases hb : 15 ≤ b.val <;>
      simp only [ha,hb,dite_eq_left,edge_bit r checked i] <;>
      cases annulusAdj w e a b <;> simp [full_bit r checked i]

def ruleMask (o : Exterior) (p : CoreRow) (need : List (Fin 27 × Fin 27)) : Nat :=
  meet p.full (need.map (fun ab => pairMask o p ab.1 ab.2))

def paid {P N M : ℕ} (t : Table P N M) (s : Fin M) (o : Exterior) (p : CoreRow) : Nat :=
  Exact.FiniteBitset.union ((t.late s).map (fun k => ruleMask o p (t.source k).required))

private theorem paid_sound {P N M : ℕ} (t : Table P N M) (s : Fin M) (r : CoreRow) (checked : r.check = true) (i : Fin r.count)
    (h : (paid t s (exterior (t.word s) (t.ear s)) r).testBit i.val = true) :
    t.covered s (r.graph i) = true := by
  obtain ⟨v,hv,hvbit⟩ := (Exact.FiniteBitset.mem_union _ _).mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  apply List.any_eq_true.mpr
  refine ⟨k,hk,List.all_eq_true.mpr ?_⟩
  intro ab hab
  have hb := (meet_bit _ (full_bit r checked i)).mp hvbit _
    (List.mem_map.mpr ⟨ab,hab,rfl⟩)
  simpa only [pair_bit _ _ r checked i] using hb

def rowGate {P N M : ℕ} (t : Table P N M) (s : Fin M) (o : Exterior) (key : Nat) : Bool :=
  match registry[key]? with
  | none => false
  | some p => decide (p.val.key = key ∧
      (p.val.full &&& paid t s o p.val) = p.val.full)

def gate {P N M : ℕ} (t : Table P N M) (s : Fin M) : Bool :=
  let o := exterior (t.word s) (t.ear s)
  (List.finRange (2^(t.chordCount s).val)).all fun code =>
    let flags := widenFlags (t.chordCount s) code
    if t.skeletonGood s flags then rowGate t s o (shellKey (t.shell s flags)) else true

theorem complete {P N M : ℕ} (t : Table P N M) (checked : ∀ s, gate t s = true)
    (s : Fin M) (flags : Fin 8192) (d : Exact.TwoDeepGraph.Data 10)
    (hs : d.shell = t.shell s flags) (hsk : t.skeletonGood s flags) (hg : Structural d) :
    t.covered s d = true := by
  let code := restrictFlags (t.chordCount s) flags
  let f := widenFlags (t.chordCount s) code
  have hsel : t.selected s f = t.selected s flags := selected_restrict t s flags
  have hsh : t.shell s f = t.shell s flags := shell_congr t s hsel
  have hsk' : t.skeletonGood s f := by simpa only [Table.skeletonGood,hsh,hsel] using hsk
  have accepted := List.all_eq_true.mp (checked s) code (List.mem_finRange code)
  change (if t.skeletonGood s f then rowGate t s (exterior (t.word s) (t.ear s))
    (shellKey (t.shell s f)) else true) = true at accepted
  rw [ite_eq_left hsk',hsh,← hs] at accepted
  unfold rowGate at accepted
  cases hrow : registry[shellKey d.shell]? with
  | none => simp [hrow] at accepted
  | some p =>
      simp only [hrow] at accepted
      have bound := of_decide_eq_true accepted
      obtain ⟨i,he⟩ := p.val.complete p.property d (shell_of_key _ _ bound.1).symm hg
      have eqMask := congrArg (fun z : Nat => z.testBit i.val) bound.2
      rw [Nat.testBit_and] at eqMask
      rw [full_bit p.val p.property i,Bool.true_and] at eqMask
      simpa only [he] using paid_sound t s p.val p.property i eqMask

end DiskCovering.N27.Classification.B15TenSharedCoverage
