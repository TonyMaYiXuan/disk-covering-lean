module

public import DiskCovering.N30.Lower.B18.OrderedChordEnergy

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered.Arcs

structure Limit where
  src : Fin 17
  dst : Fin 17
  ticks : Int
  deriving DecidableEq, Repr, Inhabited

def money : ℚ := 10^16
def turn : ℚ := 10^6
def Limit.cost (s : Limit) : ℚ := s.ticks/turn
def Limit.Holds (s : Limit) (x : Fin 17→ℝ) : Prop := x s.dst-x s.src ≤ (s.cost : ℝ)
def Allows (ss : List Limit) (x : Fin 17→ℝ) := ∀ s∈ss,s.Holds x

def src (a : Fin 136) : Fin 17 := ⟨a.val%17,Nat.mod_lt _ (by decide)⟩
def dst (a : Fin 136) : Fin 17 := ⟨(a.val%17+a.val/17+1)%17,Nat.mod_lt _ (by decide)⟩
def wrap (a : Fin 136) : Int := if dst a<src a then 1 else 0

def half (a : Fin 136) (cut : Int) (lower : Bool) : Limit :=
  if lower then ⟨dst a,src a,wrap a*1000000-cut⟩ else ⟨src a,dst a,cut-wrap a*1000000⟩

def gapLimits : List Limit := (List.finRange 17).flatMap fun i =>
  let j : Fin 17 := i + 1
  let w : Int := if j < i then 1000000 else 0
  [⟨i,j,70000-w⟩,⟨j,i,w⟩]

def pathLimits : List Limit := gapLimits ++ ([69,77,79,84] : List (Fin 136)).map fun i => half i 337280 false
def triangleLimits : List Limit := gapLimits ++ ([69,74,79,84] : List (Fin 136)).map fun i => half i 337280 false

inductive Tree where
  | leaf (i : Fin 68)
  | branch (arc : Fin 136) (cut : Int) (left right : Tree)
  deriving Repr

def follow (context : List Limit) (u : Fin 17) : List Nat → Option (Fin 17 × Int)
  | [] => some (u,0)
  | i::is => do
    let e ← context[i]?
    guard (e.src=u)
    let (v,k) ← follow context e.dst is
    return (v,e.ticks+k)

theorem follow_sound (ctx : List Limit) (x : Fin 17→ℝ) (hx : Allows ctx x)
    (path : List Nat) (u v : Fin 17) (k : Int) (h : follow ctx u path = some (v,k)) :
    x v-x u ≤ ((k : ℚ)/turn : ℚ) := by
  induction path generalizing u v k with
  | nil =>
    simp only [follow,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩:=h
    norm_num [turn]
  | cons i is ih =>
    cases he : ctx[i]? with
    | none => simp [follow,he] at h
    | some e =>
      by_cases hu : e.src=u
      · cases ha : follow ctx e.dst is with
        | none => simp [follow,he,hu,ha] at h
        | some val =>
          rcases val with ⟨a,b⟩
          simp [follow,he,hu,ha] at h
          obtain ⟨rfl,rfl⟩:=h
          have hb:=ih _ _ _ ha
          have hd:=hx e (List.mem_of_getElem? he)
          unfold Limit.Holds Limit.cost at hd
          rw [hu] at hd
          norm_num [turn] at hb hd ⊢
          push_cast at *
          linarith
      · simp [follow,he,hu] at h

end DiskCovering.N30.Lower.B17.Ordered.Arcs
