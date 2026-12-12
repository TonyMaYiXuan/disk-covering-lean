module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderBank
public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SingleOrbits.ProviderProjection
open Geometry.Basic (cross sqNorm)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.Energy.Schur.Exact.HermitianSchur
namespace Old
abbrev Book := Single.Classification.SeventeenTen.SinglePair.Providers.Book
abbrev books := Single.Classification.SeventeenTen.SinglePair.Providers.books
def rows : Array Book := books.toArray
attribute [irreducible] rows
theorem member {i : Nat} {b : Book} (h : rows[i]?=some b) : b∈books := by
  simpa only [rows,List.mem_toArray] using Array.mem_of_getElem? h
end Old

/-- The first m slots are the ordered supporting owners. The following twelve are the
ten shell and two deep centers, whose original 85-site numbers are 34 through 45. -/
def coreSite (m : Nat) (i : Fin 60) : Option (Fin 85) :=
  if m≤ i.val ∧ i.val<m+12 then some (SparseSource.Box.Schur.node (34+(i.val-m))) else none

def coreAtom (m : Nat) : Atom 60 → Option (Atom 85)
  | .norm i => (coreSite m i).map Atom.norm
  | .rod i j => match coreSite m i,coreSite m j with
    | some a,some b => some (.rod a b)
    | some a,none | none,some a => some (.norm a)
    | none,none => none
  | .cross i j => do return .cross (← coreSite m i) (← coreSite m j)

def project (m : Nat) (l : Terms 60) : Terms 85 :=
  l.filterMap fun (q,a) => (coreAtom m a).map (fun k => (q,k))

def times (q : ℚ) (t : Terms 85) : Terms 85 := t.map (fun (x,k) => (q*x,k))

structure Ticket where
  ordinal : Nat
  owners : Nat
  divisor : Nat
  saving : ℚ
  window : SparseSource.Box.Schur.Record

def readTicket : CompactStream.Reader Ticket := fun p => do
  let (i,p) ← CompactStream.readNat p
  let (m,p) ← CompactStream.readNat p
  let (d,p) ← CompactStream.readNat p
  let (s,p) ← Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (w,p) ← SparseSource.Box.Schur.readRecordStream p
  return (⟨i,m,d,s,w⟩,p)

def tickets (p : CompactStream.Payload) : List Ticket :=
  (CompactStream.parse p (CompactStream.readList readTicket)).getD []

def form (c : SparseSource.Box.Schur.Record) := SparseSource.Box.form c.key c.earIndex c.data
def rebate (t : Ticket) : Terms 85 := [(-t.saving,.norm (SparseSource.Box.Schur.node 0))]
def rest (t : Ticket) (b : Old.Book) : Terms 85 :=
  SparseSource.Box.Schur.terms (form t.window) ++
    times (-(1/(t.divisor:ℚ))) (project t.owners b.terms) ++ rebate t

/-- The original event code records either no coincidence, a named coincident
pair, or the exact subset of the ten cyclic owner gaps which vanish. The single-fan
markers above 2047 retain ten slots. -/
def supportingCount (event : Nat) : Nat :=
  if event<2 ∨ 2048≤event then 10
  else if event<1024 then 9
  else 10-(List.range 10).countP (fun j => (event-1024).testBit j)

def checked (t : Ticket) : Bool :=
  match Old.rows[t.ordinal]? with
  | none => false
  | some b => decide (b.key=t.window.key ∧ t.owners=supportingCount b.event ∧ 7≤t.owners ∧ t.owners≤10 ∧
                      0<t.divisor ∧ 0<t.saving) && DiskCovering.Energy.Schur.Exact.HermitianSchur.check (rest t b)

noncomputable section

def placed (z : Fin 85→Point) (m : Nat) (i : Fin 60) : Point :=
  ((coreSite m i).map z).getD (0,0)

private theorem at_atom (z : Fin 85→Point) (m : Nat) (a : Atom 60) :
    ((coreAtom m a).map (DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval z)).getD 0 = a.eval (placed z m) := by
  cases a with
  | norm i =>
    cases h : coreSite m i <;> simp [placed,coreAtom,h,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sqNorm]
  | rod i j =>
    cases h : coreSite m i <;> cases g : coreSite m j <;>
      simp [placed,coreAtom,h,g,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist,sqNorm]
  | cross i j =>
    cases h : coreSite m i <;> cases g : coreSite m j <;>
      simp [placed,coreAtom,h,g,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,cross]

theorem projected (z : Fin 85→Point) (m : Nat) (l : Terms 60) :
    eval z (project m l)=eval (placed z m) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨q,a⟩
    have val := at_atom z m a
    cases h : coreAtom m a with
    | none =>
      simp [h] at val
      simp only [project,List.filterMap_cons,h,Option.map_none,eval] at ih ⊢
      rw [ih,←val];ring
    | some b =>
      simp [h] at val
      simp only [project,List.filterMap_cons,h,Option.map_some,eval] at ih ⊢
      rw [val,ih]

private theorem eval_times (z : Fin 85→Point) (q : ℚ) (l : Terms 85) :
    eval z (times q l)=(q:ℝ)*eval z l := by
  induction l with
  | nil => simp [times,eval]
  | cons a l ih =>
    rcases a with ⟨v,a⟩
    simp only [times,List.map_cons,eval] at ih ⊢
    push_cast; rw [ih];ring

theorem saving_pos (t : Ticket) (ok : checked t=true) : 0<t.saving := by
  cases h : Old.rows[t.ordinal]? with
  | none => simp [checked,h] at ok
  | some b =>
    simp only [checked,h,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2.2.2.2.2

theorem reserve (t : Ticket) (ok : checked t=true) (z : Fin 85→Point) :
    (t.saving:ℝ)*sqNorm (z (SparseSource.Box.Schur.node 0)) ≤ eval z (SparseSource.Box.Schur.terms (form t.window)) := by
  cases h : Old.rows[t.ordinal]? with
  | none => simp [checked,h] at ok
  | some b =>
    unfold checked at ok
    rw [h] at ok
    have paid := Bool.and_eq_true_iff.mp ok
    have bill := (List.all_eq_true.mp Single.Classification.SeventeenTen.SinglePair.Providers.verified b (Old.member h))
    have component := check_sound b.terms (Bool.and_eq_true_iff.mp bill).2 (placed z t.owners)
    have remaining := check_sound (rest t b) paid.2 z
    have coef : (0:ℝ)≤((1/(t.divisor:ℚ):ℚ):ℝ) := by positivity
    have credit := mul_nonneg coef component
    simp only [rest,SparseSource.Box.Schur.eval_append,eval_times,projected,rebate,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,
      Rat.cast_neg,add_zero] at remaining
    linarith only [credit,remaining]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SingleOrbits.ProviderProjection
