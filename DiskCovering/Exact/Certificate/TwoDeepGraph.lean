module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

@[expose] public section

/-! Finite graphs with one cyclic shell and two fixed interior labels.
The second interior neighbor set is determined by the first, the shell
graph, and the exact triangle incidences. This is a proved compression
of the same finite domain; no planar-region or contiguous-run grammar
is assumed. -/
namespace DiskCovering.Exact.Certificate.TwoDeepGraph
open scoped BigOperators
set_option maxRecDepth 100000

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bit_le_one (b : Bool) : bit b≤1 := by cases b <;> decide
theorem bit_eq_one_iff (b : Bool) : bit b=1 ↔ b=true := by cases b <;> decide

@[ext] structure Data (k : ℕ) where
  shell : Fin k → Fin k → Bool
  left : Fin k → Bool
  right : Fin k → Bool
  joined : Bool

def rim {k : ℕ} (a b : Fin k) : Bool :=
  decide (finRotate k a=b ∨ finRotate k b=a)

def target {k : ℕ} (a b : Fin k) : ℕ := if rim a b then 1 else 2

def thirds {k : ℕ} (s : Fin k → Fin k → Bool) (a b : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun c => s a c=true ∧ s b c=true)

def along {k : ℕ} (s : Fin k → Fin k → Bool) (x : Fin k → Bool)
    (a : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun b => s a b=true ∧ x b=true)

def shellCount {k : ℕ} (d : Data k) (a b : Fin k) : ℕ :=
  (thirds d.shell a b).card+bit (d.left a && d.left b)+bit (d.right a && d.right b)

def leftCount {k : ℕ} (d : Data k) (a : Fin k) : ℕ :=
  (along d.shell d.left a).card+bit (d.joined && d.right a)

def rightCount {k : ℕ} (d : Data k) (a : Fin k) : ℕ :=
  (along d.shell d.right a).card+bit (d.joined && d.left a)

def joinedCount {k : ℕ} (d : Data k) : ℕ :=
  (Finset.univ.filter (fun a => d.left a=true ∧ d.right a=true)).card

def leftDegree {k : ℕ} (d : Data k) : ℕ :=
  (Finset.univ.filter (fun a => d.left a=true)).card+bit d.joined

def rightDegree {k : ℕ} (d : Data k) : ℕ :=
  (Finset.univ.filter (fun a => d.right a=true)).card+bit d.joined

def shellDegree {k : ℕ} (d : Data k) (a : Fin k) : ℕ :=
  (Finset.univ.filter (fun c => d.shell a c=true)).card+bit (d.left a)+bit (d.right a)

def Data.swap {k : ℕ} (d : Data k) : Data k :=
  ⟨d.shell,d.right,d.left,d.joined⟩

def Data.adj {k : ℕ} (d : Data k) : Fin (k+2) → Fin (k+2) → Bool :=
  Fin.addCases
    (fun a => Fin.addCases (d.shell a) (fun j : Fin 2 => if j=0 then d.left a else d.right a))
    (fun i : Fin 2 => Fin.addCases
      (fun a => if i=0 then d.left a else d.right a)
      (fun j : Fin 2 => decide (i≠j) && d.joined))

def IncidenceValid {k : ℕ} (d : Data k) : Prop :=
  (∀ a,d.shell a a=false) ∧
  (∀ a b,d.shell a b=d.shell b a) ∧
  (∀ a b,rim a b=true → d.shell a b=true) ∧
  (∀ a b,d.shell a b=true → shellCount d a b=target a b) ∧
  (∀ a,d.left a=true → leftCount d a=2) ∧
  (∀ a,d.right a=true → rightCount d a=2) ∧
  (d.joined=true → joinedCount d=2)

instance {k : ℕ} (d : Data k) : Decidable (IncidenceValid d) := by
  unfold IncidenceValid
  infer_instance

/-- A positive right triangle is read from the exact remaining
incidence, without truncating a negative arithmetic residual. -/
def rightEdge {k : ℕ} (s : Fin k → Fin k → Bool) (x : Fin k → Bool)
    (a b : Fin k) : Bool :=
  s a b && decide ((thirds s a b).card+bit (x a && x b)+1=target a b)

def recoverRight {k : ℕ} (s : Fin k → Fin k → Bool) (x : Fin k → Bool)
    (a : Fin k) : Bool := decide (∃ b,rightEdge s x a b=true)

theorem rightEdge_exact {k : ℕ} {d : Data k} (h : IncidenceValid d)
    (a b : Fin k) :
    rightEdge d.shell d.left a b=true ↔
      d.shell a b=true ∧ d.right a=true ∧ d.right b=true := by
  simp only [rightEdge,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hs,hcount⟩
    have hc := h.2.2.2.1 a b hs
    unfold shellCount at hc
    have hb : bit (d.right a && d.right b)=1 := by omega
    have ht := (bit_eq_one_iff _).mp hb
    exact ⟨hs,(Bool.and_eq_true_iff.mp ht).1,(Bool.and_eq_true_iff.mp ht).2⟩
  · rintro ⟨hs,ha,hb⟩
    refine ⟨hs,?_⟩
    have hc := h.2.2.2.1 a b hs
    simpa only [shellCount,ha,hb,Bool.true_and,bit,ite_true] using hc

theorem right_has_shell_triangle {k : ℕ} {d : Data k} (h : IncidenceValid d)
    (a : Fin k) (ha : d.right a=true) :
    ∃ b,d.shell a b=true ∧ d.right b=true := by
  have hc := h.2.2.2.2.2.1 a ha
  have hb := bit_le_one (d.joined && d.left a)
  have hpos : 0<(along d.shell d.right a).card := by
    unfold rightCount at hc
    omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b,(Finset.mem_filter.mp hb).2⟩

theorem recoverRight_exact {k : ℕ} {d : Data k} (h : IncidenceValid d) :
    recoverRight d.shell d.left=d.right := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [recoverRight,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb⟩
    exact ((rightEdge_exact h a b).mp hb).2.1
  · intro ha
    obtain ⟨b,hab,hb⟩ := right_has_shell_triangle h a ha
    exact ⟨b,(rightEdge_exact h a b).mpr ⟨hab,ha,hb⟩⟩

def reconstruct {k : ℕ} (shell : Fin k → Fin k → Bool)
    (left : Fin k → Bool) (joined : Bool) : Data k :=
  ⟨shell,left,recoverRight shell left,joined⟩

theorem reconstruct_exact {k : ℕ} {d : Data k} (h : IncidenceValid d) :
    reconstruct d.shell d.left d.joined=d := by
  cases d with
  | mk shell left right joined =>
      have hr := recoverRight_exact h
      change recoverRight shell left=right at hr
      simp only [reconstruct,hr]

/-- Strict alternation of four distinct shell positions. -/
def Crossing {k : ℕ} (a b c d : Fin k) : Prop :=
  (a<c ∧ c<b ∧ b<d) ∨ (c<a ∧ a<d ∧ d<b) ∨
  (a<d ∧ d<b ∧ b<c) ∨ (d<a ∧ a<c ∧ c<b)

instance {k : ℕ} (a b c d : Fin k) : Decidable (Crossing a b c d) := by
  unfold Crossing
  infer_instance

def Noncrossing {k : ℕ} (s : Fin k → Fin k → Bool) : Prop :=
  ∀ a b c d,Crossing a b c d → s a b=true → s c d=false

def Unsplit {k : ℕ} (s : Fin k → Fin k → Bool) (x : Fin k → Bool) : Prop :=
  ∀ a b c d,Crossing a b c d → s a b=true → ¬(x c=true ∧ x d=true)

instance {k : ℕ} (s : Fin k → Fin k → Bool) : Decidable (Noncrossing s) := by
  unfold Noncrossing
  infer_instance
instance {k : ℕ} (s : Fin k → Fin k → Bool) (x : Fin k → Bool) :
    Decidable (Unsplit s x) := by unfold Unsplit; infer_instance

def Structural {k : ℕ} (d : Data k) : Prop :=
  IncidenceValid d ∧ Noncrossing d.shell ∧ Unsplit d.shell d.left ∧
    Unsplit d.shell d.right ∧ 4≤leftDegree d ∧ 4≤rightDegree d

instance {k : ℕ} (d : Data k) : Decidable (Structural d) := by
  unfold Structural
  infer_instance

def mask {k : ℕ} (n : Fin (2^k)) (j : Fin k) : Bool := decide ((n.val/2^j.val)%2=1)
def maskValue {k : ℕ} (x : Fin k → Bool) : ℕ := ∑ j,bit (x j)*2^j.val

private theorem maskValue_succ {k : ℕ} (x : Fin (k+1) → Bool) :
    maskValue x = bit (x 0) + 2 * maskValue (fun j : Fin k => x j.succ) := by
  unfold maskValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem maskValue_lt {k : ℕ} (x : Fin k → Bool) : maskValue x < 2^k := by
  induction k with
  | zero => simp [maskValue]
  | succ k ih =>
      rw [maskValue_succ, pow_succ]
      have ht := ih (fun j => x j.succ)
      have hb := bit_le_one (x 0)
      omega

theorem maskValue_testBit {k : ℕ} (x : Fin k → Bool) (j : Fin k) :
    (maskValue x).testBit j.val = x j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      rw [maskValue_succ, Nat.add_comm]
      have hb : bit (x 0) < 2 ^ (1 : ℕ) := by simpa using Nat.lt_succ_of_le (bit_le_one (x 0))
      have ht := Nat.testBit_two_pow_mul_add (maskValue (fun i : Fin k => x i.succ)) hb j.val
      rw [pow_one] at ht
      rw [ht]
      refine Fin.cases ?_ (fun i => ?_) j
      · cases h : x 0 <;> simp [bit, Nat.testBit_zero]
      · simpa using ih (fun i : Fin k => x i.succ) i

def encodeMask {k : ℕ} (_ : k≤12) (x : Fin k → Bool) : Fin (2^k) :=
  ⟨maskValue x, maskValue_lt x⟩

theorem mask_encode {k : ℕ} (hk : k≤12) (x : Fin k → Bool) :
    mask (encodeMask hk x)=x := by
  funext j
  exact (Nat.testBit_eq_decide_div_mod_eq.symm).trans (maskValue_testBit x j)

def encodeMask14 {k : ℕ} (_ : k≤14) (x : Fin k → Bool) : Fin (2^k) :=
  ⟨maskValue x, maskValue_lt x⟩

theorem mask_encode14 {k : ℕ} (hk : k≤14) (x : Fin k → Bool) :
    mask (encodeMask14 hk x)=x := by
  funext j
  exact (Nat.testBit_eq_decide_div_mod_eq.symm).trans (maskValue_testBit x j)


end DiskCovering.Exact.Certificate.TwoDeepGraph
