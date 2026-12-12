module

public import DiskCovering.N29.Lower.B17.VariableFamily

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Ledger
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
structure Tariff where
  left : Nat
  right : Nat
  hops : Nat
  turn : ℚ
  deriving DecidableEq,Inhabited
def good (a : Tariff) := test a.left a.right a.hops a.turn
def seen (book : List Tariff) (a b n : Nat) (x : ℚ) := decide ((⟨a,b,n,x⟩ : Tariff)∈book)
def pin (book : List Tariff) (G : List (Nat×Nat)) (v : Station) : Bool :=
  if v.grade=0 then decide (v.key=v.reference%17 ∧ v.allowance=0)
  else pathTest G (v.reference%17) v.key v.path && decide (v.path.length-1≤v.grade) &&
    seen book 0 v.grade (v.path.length-1) v.allowance
def edge (book : List Tariff) (G : List (Nat×Nat)) (e : Edge) : Bool :=
  pin book G e.start && pin book G e.stop && (if e.path.isEmpty then decide (peak e≤e.price) else
    pathTest G e.start.key e.stop.key e.path &&
    seen book e.start.grade e.stop.grade (e.path.length-1) e.cap &&
    decide (peak e+e.cap<(e.carry:ℚ)+1 ∧ min (peak e) (e.cap+(e.carry:ℚ))≤e.price))
def cycle (book : List Tariff) (f : Family) := f.cycle.all (edge book f.legs) &&
    decide ((f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.start).Perm (f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.stop) ∧ (f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.price).sum<0)

theorem lookup {book : List Tariff} (ok : book.all good=true) {a b n : Nat} {x : ℚ}
    (got : seen book a b n x=true) : test a b n x=true :=
  List.all_eq_true.mp ok ⟨a,b,n,x⟩ (of_decide_eq_true got)
theorem pin_sound {book : List Tariff} (ok : book.all good=true) {G : List (Nat×Nat)} {v : Station}
    (paid : pin book G v=true) : anchorTest G v=true := by
  by_cases z : v.grade=0
  · simpa only [pin,anchorTest,ite_eq_left z] using paid
  · simp only [pin,ite_eq_right z] at paid
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp paid
    simp only [anchorTest,ite_eq_right z]
    exact Bool.and_eq_true_iff.mpr ⟨p,lookup ok q⟩
theorem edge_sound {book : List Tariff} (ok : book.all good=true) {G : List (Nat×Nat)} {e : Edge}
    (paid : edge book G e=true) : edgeTest G e=true := by
  obtain ⟨xy,route⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp xy
  apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pin_sound ok x,pin_sound ok y⟩,?_⟩
  by_cases z : e.path.isEmpty=true
  · simpa only [ite_eq_left z] using route
  · simp only [ite_eq_right z] at route ⊢
    obtain ⟨trip,budget⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨path,stamp⟩ := Bool.and_eq_true_iff.mp trip
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨path,lookup ok stamp⟩,budget⟩
theorem cycle_sound {book : List Tariff} (ok : book.all good=true) {f : Family}
    (paid : cycle book f=true) : cycleTest f.legs f.cycle=true := by
  obtain ⟨es,budget⟩ := Bool.and_eq_true_iff.mp paid
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun e em=>edge_sound ok (List.all_eq_true.mp es e em)),budget⟩
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Ledger
