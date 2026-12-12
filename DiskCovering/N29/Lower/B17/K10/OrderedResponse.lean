module

public import DiskCovering.N29.Lower.B17.K10.BoxSchur
public import DiskCovering.N29.Lower.B17.K10.GeneralDual
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_sq length_vsub_swap sqNorm vsub)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

def anchored (p : Nat→Point) (k : Nat) := vsub (p k) (p 0)
def chord (a b : Nat) : Atom 85 :=
  if a=0 then .norm (node b) else if b=0 then .norm (node a) else .rod (node a) (node b)

theorem chord_eval (p : Nat→Point) (a b : Nat) (ha : a<85) (hb : b<85) :
    (chord a b).eval (coord (anchored p)) = length (vsub (p a) (p b))^2 := by
  rw [length_sq]
  unfold chord
  split_ifs with h k
  · subst a
    simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,at_node _ hb,anchored,sqNorm,vsub]
    ring
  · subst b
    simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,at_node _ ha,anchored]
  · simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,at_node _ ha,at_node _ hb,anchored,sqDist,sqNorm,vsub]
    ring

def network (sign : ℚ) (es : List Price) : Terms 85 :=
  es.map fun e=>(sign*e.weight,chord e.start e.stop)

theorem network_energy (sign : ℚ) (p : Nat→Point) (es : List Price)
    (ends : ∀ e∈es,e.start<85 ∧ e.stop<85) :
    eval (coord (anchored p)) (network sign es)=(sign:ℝ)*energy p es := by
  induction es with
  | nil => simp [network,eval,energy]
  | cons e es ih =>
    obtain ⟨hu,hv⟩:=ends e (by simp)
    have rest:=ih (fun v h=>ends v (List.mem_cons_of_mem _ h))
    change ((sign*e.weight:ℚ):ℝ)*(chord e.start e.stop).eval _+eval _ (network sign es)=_
    rw [chord_eval _ _ _ hu hv,rest]
    simp only [energy,Rat.cast_mul,Rat.cast_natCast]
    ring

structure Row where
  word : Central.Classification.SeventeenCentral.SourceRods.Word
  actual : List Price
  response : List Price
  deriving Inhabited

def verified (c : Row) :=
  let fs:=Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row c.word)
  decide (c.actual.length=151 ∧ c.response.length=136 ∧
    (∀ e∈c.actual,e.start<85 ∧ e.stop<85 ∧ e.cost=1 ∧ ((e.start,e.stop)∈fs ∨ (e.stop,e.start)∈fs)) ∧
    (∀ e∈c.response,e.start<17 ∧ e.stop<17)) &&
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check (network 1 c.actual ++ network (-1) c.response)

/-- Every original paid rod lies on this very sheet. Pinning the first anchor removes
the constant null direction before the full rounded Schur test is applied. -/
theorem pressure {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r) (c : Row)
    (same : s=c.word) (ok : verified c=true) :
    energy P.points c.response≤(pathCharge c.actual:ℝ)*r^2 := by
  obtain ⟨conditions,mat⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,rods,ports⟩:=of_decide_eq_true conditions
  have h := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (network 1 c.actual ++ network (-1) c.response) mat (coord (anchored P.points))
  have f (e) (he:e∈c.actual) : e.start<85 ∧ e.stop<85:=⟨(rods e he).1,(rods e he).2.1⟩
  have g (e) (he:e∈c.response) : e.start<85 ∧ e.stop<85 := by obtain ⟨a,b⟩:=ports e he;omega
  rw [eval_append,network_energy _ _ _ f,network_energy _ _ _ g] at h
  have hb:=priced_energy_bound (p:=P.points) hr c.actual (by
    intro e he
    obtain ⟨_,_,cost,source⟩:=rods e he
    rw [cost,Nat.cast_one,one_mul]
    rw [←same] at source
    rcases source with uv|vu
    · exact P.bounds _ uv
    · rw [length_vsub_swap];exact P.bounds _ vu)
  norm_num only [Rat.cast_neg,Rat.cast_one,one_mul,neg_one_mul] at h
  linarith only [h,hb]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered
