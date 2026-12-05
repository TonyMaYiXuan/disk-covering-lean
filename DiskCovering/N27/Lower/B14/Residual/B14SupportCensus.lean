module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.B14.Residual.B14SupportRepresentatives

@[expose] public section

/-!
The finite support language for fourteen owners and nine shell edges.
Both directions and folded walks are retained.  The relation to actual
owner indices and to the fourteen physical networks is supplied separately.
-/
namespace DiskCovering.N27.Residual.B14SupportCensus

open scoped BigOperators

abbrev Support := Fin 9 → Fin 14
abbrev Walk := Fin 8 → Fin 4

def shellNext (j : Fin 9) : Fin 9 := j + 1

/-- The only nonzero steps of cyclic span at most two. -/
def step : Fin 4 → Fin 14 := ![1, 2, 12, 13]

def stepNext (a : Fin 14) (d : Fin 4) : Fin 14 := a + step d

def Valid (u : Support) : Prop :=
  Function.Injective u ∧ ∀ j, ∃ d, stepNext (u j) d = u (shellNext j)

instance (u : Support) : Decidable (Valid u) := by
  unfold Valid
  infer_instance

def support (base : Fin 14) (w : Walk) (j : Fin 9) : Fin 14 :=
  Fin.induction (motive := fun _ : Fin 9 => Fin 14)
    base (fun i previous => stepNext previous (w i)) j

theorem support_zero (base : Fin 14) (w : Walk) : support base w 0 = base := by
  rfl

theorem support_succ (base : Fin 14) (w : Walk) (i : Fin 8) :
    support base w i.succ = stepNext (support base w i.castSucc) (w i) := by
  rfl

theorem shellNext_castSucc (i : Fin 8) : shellNext i.castSucc = i.succ := by
  fin_cases i <;> rfl

/-- The eight steps are chosen from the given support itself. The final
closing edge remains part of `Valid`; it is not assumed by the encoding. -/
theorem exists_walk (u : Support) (hu : Valid u) :
    ∃ base : Fin 14, ∃ w : Walk, support base w = u := by
  classical
  have hs (i : Fin 8) : ∃ d : Fin 4, stepNext (u i.castSucc) d = u i.succ := by
    simpa only [shellNext_castSucc] using hu.2 i.castSucc
  let w : Walk := fun i => (hs i).choose
  have hw (i : Fin 8) : stepNext (u i.castSucc) (w i) = u i.succ := (hs i).choose_spec
  refine ⟨u 0, w, ?_⟩
  funext j
  induction j using Fin.induction with
  | zero => exact support_zero _ _
  | succ i ih => rw [support_succ, ih, hw]

/-- Translating all owner labels preserves the complete finite condition. -/
theorem valid_translate_iff (base : Fin 14) (u : Support) :
    Valid (fun j => base + u j) ↔ Valid u := by
  constructor
  · intro h
    constructor
    · intro i j hij
      exact h.1 (congrArg (fun a : Fin 14 => base + a) hij)
    · intro j
      obtain ⟨d, hd⟩ := h.2 j
      refine ⟨d, ?_⟩
      apply add_left_cancel (a := base)
      simpa only [stepNext, add_assoc] using hd
  · intro h
    constructor
    · intro i j hij
      exact h.1 (add_left_cancel hij)
    · intro j
      obtain ⟨d, hd⟩ := h.2 j
      refine ⟨d, ?_⟩
      simpa only [stepNext, add_assoc] using congrArg (fun a : Fin 14 => base + a) hd

theorem support_translate (base : Fin 14) (w : Walk) :
    support base w = fun j => base + support 0 w j := by
  funext j
  induction j using Fin.induction with
  | zero => simp only [support_zero, add_zero]
  | succ i ih =>
      rw [support_succ, support_succ, ih]
      simp only [stepNext, add_assoc]

def shellRelabel (shift : Fin 9) (reverse : Bool) (j : Fin 9) : Fin 9 :=
  if reverse then shift - j else shift + j

/-- Reindex the nine shell edges, then use one rotation or reflection of
the owner cycle. The first owner index is normalized to zero. -/
def normalized (source : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) (j : Fin 9) : Fin 14 :=
  let v := representatives source (shellRelabel shift reverseShell j) -
    representatives source shift
  if reverseOwner then -v else v

def Classified (u : Support) : Prop :=
  ∃ source : Fin 14, ∃ shift : Fin 9, ∃ reverseShell reverseOwner : Bool,
    u = normalized source shift reverseShell reverseOwner

instance (u : Support) : Decidable (Classified u) := by
  unfold Classified
  infer_instance

/-- Only one common owner-cycle translation is used for every shell edge. -/
def Represented (u : Support) : Prop :=
  ∃ base : Fin 14, ∃ source : Fin 14, ∃ shift : Fin 9,
    ∃ reverseShell reverseOwner : Bool,
      u = fun j => base + normalized source shift reverseShell reverseOwner j

/-- A complete check of zero-based walks extends to every actual starting
owner without repeating the finite census fourteen times. -/
theorem represented_of_normalized_census
    (hcomplete : ∀ w : Walk, Valid (support 0 w) → Classified (support 0 w))
    {u : Support} (hu : Valid u) : Represented u := by
  obtain ⟨base, w, he⟩ := exists_walk u hu
  have ht : Valid (support 0 w) := by
    have hb : Valid (fun j => base + support 0 w j) := by
      rw [← support_translate, he]
      exact hu
    exact (valid_translate_iff base _).mp hb
  obtain ⟨source, shift, reverseShell, reverseOwner, hc⟩ := hcomplete w ht
  refine ⟨base, source, shift, reverseShell, reverseOwner, ?_⟩
  rw [← he, support_translate, hc]

/-- Mathlib's explicit radix equivalence enumerates every eight-step walk,
including all folded ones, without enumerating arbitrary support functions. -/
def walkOfCode (code : Fin (4 ^ 8)) : Walk :=
  finFunctionFinEquiv.symm code

def checkCode (code : Fin (4 ^ 8)) : Bool :=
  let u := support 0 (walkOfCode code)
  decide (Valid u → Classified u)

def checkBlock (block : Fin 16) : Bool :=
  FiniteRangeCheck.check checkCode (block.val * 4096) 4096

/-- The complete range of blocks checks every original radix code. -/
theorem normalized_of_blocks (h : ∀ block, checkBlock block = true)
    (w : Walk) (hw : Valid (support 0 w)) : Classified (support 0 w) := by
  have checked := FiniteRangeCheck.all_of_blocks checkCode 4096 16
    (by decide) (by decide) h (finFunctionFinEquiv w)
  have row : Valid (support 0 (walkOfCode (finFunctionFinEquiv w))) →
      Classified (support 0 (walkOfCode (finFunctionFinEquiv w))) :=
    of_decide_eq_true checked
  exact (by simpa only [walkOfCode, Equiv.symm_apply_apply] using row :
    Valid (support 0 w) → Classified (support 0 w)) hw

theorem represented_of_blocks (h : ∀ block, checkBlock block = true)
    {u : Support} (hu : Valid u) : Represented u :=
  represented_of_normalized_census (normalized_of_blocks h) hu

end DiskCovering.N27.Residual.B14SupportCensus
