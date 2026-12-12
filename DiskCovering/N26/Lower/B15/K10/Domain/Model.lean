module

public import DiskCovering.N26.Lower.Minimality.NineAttached

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Minimality Macro.Residual.B15Macro Exact.Certificate.CompactStream DiskCovering.N26.Lower.Classification

def bounded : Nat → Nat → List (List Nat)
  | 0,s => if s=0 then [[]] else []
  | k+1,s => (List.range (min 4 s+1)).flatMap fun x => (bounded k (s-x)).map (x::·)

theorem bounded_mem (ws : List Nat) (h : ∀ x∈ws,x≤4) : ws∈bounded ws.length ws.sum := by
  induction ws with
  | nil => simp [bounded]
  | cons a tail ih =>
    have ha := h a (.head _)
    simp only [List.length_cons,List.sum_cons,bounded]
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
    rw [show a+tail.sum-a=tail.sum by omega]
    exact List.mem_map.mpr ⟨tail,ih (fun x hx => h x (.tail _ hx)),rfl⟩

def group (d : Nat) : List (List Nat) :=
  ((bounded 9 (15-d)).map (d::·)).filter Minimality.WordDomain.admitted

def macroTable := (refuted.filter fun p => decide (p.word.length=10 ∧ p.kind=0 ∧ p.indices=[])).map Macro.Residual.B15Macro.Pattern.word
def zeroPackets := Priced.Prices.Residual.B15Priced.packets.filter fun p => decide (p.spec.k=10 ∧ p.spec.mode=0)
def priceTable := zeroPackets.map fun p => p.spec.chart.word

def target (extra : List (List Nat)) (x : Nat) :=
  if x%3=0 then macroTable.toArray[(x/3/10)]?
  else if x%3=1 then priceTable.toArray[(x/3/10)]?
  else extra.toArray[(x/3/10)]?

def pairs (extra : List (List Nat)) : List (List Nat) → List Nat → Bool
  | [],[] => true
  | w::ws,x::xs => (target extra x == some (w.rotate (x/3%10))) && pairs extra ws xs
  | _,_ => false

def macroArr : Array (List Nat) := macroTable.toArray
def priceArr : Array (List Nat) := priceTable.toArray

def targetArr (extraArr : Array (List Nat)) (x : Nat) :=
  if x%3=0 then macroArr[(x/3/10)]?
  else if x%3=1 then priceArr[(x/3/10)]?
  else extraArr[(x/3/10)]?

def pairsArr (extraArr : Array (List Nat)) : List (List Nat) → List Nat → Bool
  | [],[] => true
  | w::ws,x::xs => (targetArr extraArr x == some (w.rotate (x/3%10))) && pairsArr extraArr ws xs
  | _,_ => false

def pairsFast (extra : List (List Nat)) (ws : List (List Nat)) (xs : List Nat) : Bool :=
  pairsArr extra.toArray ws xs

private theorem pairsArr_eq (extra : List (List Nat)) (ws : List (List Nat)) (xs : List Nat) :
    pairsArr extra.toArray ws xs = pairs extra ws xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [pairsArr, pairs, ih]
      rfl

@[csimp] theorem pairs_eq_fast : @pairs = @pairsFast := by
  funext extra ws xs
  exact (pairsArr_eq extra ws xs).symm

def checkGroup (d : Nat) (extra : List (List Nat)) (data : Payload) : Bool :=
  match parse data (readList readNat) with
  | some xs => pairs extra (group d) xs
  | none => false

theorem serves {extra ws : List (List Nat)} {xs : List Nat} {w : List Nat}
    (ok : pairs extra ws xs=true) (hw : w∈ws) : ∃ x, target extra x=some (w.rotate (x/3%10)) := by
  induction ws generalizing xs with
  | nil => exact (List.not_mem_nil hw).elim
  | cons head tail ih =>
    cases xs with
    | nil => simp [pairs] at ok
    | cons x rest =>
      obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp hw with rfl | m
      · exact ⟨x,eq_of_beq front⟩
      · exact ih back m

theorem selected {d : Nat} {w : List Nat} {extra : List (List Nat)} {data : Payload}
    (ok : checkGroup d extra data=true) (mem : w∈group d) :
    ∃ x, target extra x=some (w.rotate (x/3%10)) := by
  cases eq : parse data (readList readNat) with
  | none => simp [checkGroup,eq] at ok
  | some xs => exact serves (by simpa only [checkGroup,eq] using ok) mem

end DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
