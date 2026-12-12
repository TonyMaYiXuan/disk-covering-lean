module

public import DiskCovering.N27.Lower.Classification.SupportWordEncoding
meta import DiskCovering.N27.Lower.Classification.SupportWordEncoding
public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! Full original support-word census for the four phase parents.

The complete bounded-composition DFS covers every increment word (including
zero steps and the closing seam) with zero intermediate list allocation.
A valid word is accepted once its canonical dihedral code appears in the
original table; base-radix injectivity and modular prefix-sum arithmetic
then recover both the exact reframed word and the full global owner/shell
frame binding. No external Python result is assumed by any theorem. -/
namespace DiskCovering.N27.Lower.Classification.SupportWordCensus

open DiskCovering.N27.Lower.Classification.SupportWordEncoding DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.SupportAccounting
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def support {k : ℕ} (b : ℕ) (hb : 0 < b) (w : Fin k → ℕ) (i : Fin k) : Fin b :=
  ⟨«prefix» w i.val % b, Nat.mod_lt _ hb⟩

/-- Original fixed-length big-endian word representation. -/
def code {k : ℕ} (radix : ℕ) (w : Fin k → ℕ) : ℕ :=
  ∑ i, w i * radix ^ (k - 1 - i.val)

def decode (radix k encoded : ℕ) (i : Fin k) : ℕ :=
  encoded / radix ^ (k - 1 - i.val) % radix

def sourceWord (b k : ℕ) (index : Fin (DiskCovering.N27.Lower.Classification.SupportWordData.table b k).size) : Fin k → ℕ :=
  decode (b - 11) k ((DiskCovering.N27.Lower.Classification.SupportWordData.table b k)[index.val])

def sourceSupport (b k : ℕ) (hb : 0 < b)
    (index : Fin (DiskCovering.N27.Lower.Classification.SupportWordData.table b k).size) : Fin k → Fin b :=
  support b hb (sourceWord b k index)

/-- Binary search in the sorted original code table. Soundness checks
that every returned index actually holds the wanted code. -/
def findCodeAux (data : Array ℕ) (wanted : ℕ) : ℕ → ℕ → ℕ → Option (Fin data.size)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if hmid : mid < data.size then
          let value := data[mid]
          if value = wanted then some ⟨mid, hmid⟩
          else if value < wanted then findCodeAux data wanted fuel (mid + 1) hi
          else findCodeAux data wanted fuel lo mid
        else none
      else none

def findCode (data : Array ℕ) (wanted : ℕ) : Option (Fin data.size) :=
  findCodeAux data wanted (data.size + 1) 0 data.size

theorem findCodeAux_eq (data : Array ℕ) (wanted fuel lo hi : ℕ) (idx : Fin data.size)
    (h : findCodeAux data wanted fuel lo hi = some idx) :
    data[idx.val] = wanted := by
  induction fuel generalizing lo hi with
  | zero => simp [findCodeAux] at h
  | succ fuel ih =>
    unfold findCodeAux at h
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1] at h
      by_cases h2 : (lo + hi) / 2 < data.size
      · rw [dite_eq_left h2] at h
        dsimp only at h
        by_cases h3 : data[(lo + hi) / 2] = wanted
        · rw [ite_eq_left h3] at h
          injection h with heq
          subst heq
          exact h3
        · rw [ite_eq_right h3] at h
          by_cases h4 : data[(lo + hi) / 2] < wanted
          · rw [ite_eq_left h4] at h; exact ih _ _ h
          · rw [ite_eq_right h4] at h; exact ih _ _ h
      · rw [dite_eq_right h2] at h; cases h
    · rw [ite_eq_right h1] at h; cases h

theorem findCode_eq (data : Array ℕ) (wanted : ℕ) (idx : Fin data.size)
    (h : findCode data wanted = some idx) :
    data[idx.val] = wanted :=
  findCodeAux_eq data wanted (data.size + 1) 0 data.size idx h

section RadixArithmetic

theorem code_succ {k : ℕ} (radix : ℕ) (w : Fin (k + 1) → ℕ) :
    code radix w = w 0 * radix ^ k + code radix (fun j : Fin k => w j.succ) := by
  simp only [code, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  omega

theorem code_castSucc {k : ℕ} (radix : ℕ) (w : Fin (k + 1) → ℕ) :
    code radix w = code radix (fun j : Fin k => w j.castSucc) * radix + w (Fin.last k) := by
  simp only [code, Fin.sum_univ_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, mul_one, Fin.val_castSucc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.mul_assoc, ← Nat.pow_succ]
  congr 2
  have := j.isLt
  omega

theorem code_lt {k : ℕ} {radix : ℕ} (_hrad : 0 < radix) (w : Fin k → ℕ)
    (hdig : ∀ i, w i < radix) : code radix w < radix ^ k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code_succ]
    have htail := ih (fun j => w j.succ) (fun j => hdig j.succ)
    have h0 := hdig 0
    have hle : (w 0 + 1) * radix ^ k ≤ radix * radix ^ k :=
      Nat.mul_le_mul_right _ h0
    rw [Nat.add_mul, one_mul] at hle
    rw [Nat.pow_succ']
    omega

theorem decode_code {k : ℕ} {radix : ℕ} (hrad : 0 < radix) (w : Fin k → ℕ)
    (hdig : ∀ i, w i < radix) (i : Fin k) : decode radix k (code radix w) i = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hsplit := code_succ radix w
    have htail := code_lt hrad (fun j : Fin k => w j.succ) (fun j => hdig j.succ)
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold decode
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hsplit]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hrad),
        Nat.div_eq_of_lt htail, zero_add, Nat.mod_eq_of_lt (hdig 0)]
    · unfold decode
      have hexp : k + 1 - 1 - j.succ.val = k - 1 - j.val := by
        simp only [Fin.val_succ]; omega
      rw [hexp, hsplit]
      have hpow : radix ^ k = radix ^ (j.val + 1) * radix ^ (k - 1 - j.val) := by
        rw [← Nat.pow_add]; congr 1; have := j.isLt; omega
      rw [hpow, ← Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos hrad)]
      have hmul : w 0 * radix ^ (j.val + 1) = (w 0 * radix ^ j.val) * radix := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hmul, Nat.add_mul_mod_self_right]
      exact ih (fun j => w j.succ) (fun j => hdig j.succ) j

def rot1 (radix powTop x : ℕ) : ℕ :=
  (x % powTop) * radix + x / powTop

def revCodeAux (radix : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => revCodeAux radix n (x / radix) (acc * radix + x % radix)

def revCode (radix k x : ℕ) : ℕ :=
  revCodeAux radix k x 0

def minRotAux (radix powTop : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, best => best
  | steps + 1, cur, best =>
      let best' := if cur < best then cur else best
      minRotAux radix powTop steps (rot1 radix powTop cur) best'

def dihedralMin (radix k powTop x : ℕ) : ℕ :=
  let m1 := minRotAux radix powTop k x x
  minRotAux radix powTop k (revCode radix k x) m1

theorem rot1_code {k : ℕ} [NeZero k] {radix : ℕ} (hk : k ≤ 12) (hrad : 0 < radix)
    (w : Fin k → ℕ) (hdig : ∀ i, w i < radix) :
    rot1 radix (radix ^ (k - 1)) (code radix w) = code radix (fun i => w (finRotate k i)) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsplit := code_succ radix w
    have htail := code_lt hrad (fun j : Fin m => w j.succ) (fun j => hdig j.succ)
    have hdiv : code radix w / radix ^ m = w 0 := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hrad),
        Nat.div_eq_of_lt htail, zero_add]
    have hmod : code radix w % radix ^ m = code radix (fun j : Fin m => w j.succ) := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htail]
    unfold rot1
    rw [hdiv, hmod, code_castSucc]
    have hlast : finRotate (m + 1) (Fin.last m) = 0 := by
      apply Fin.ext
      rw [shellNext_val hk]
      simp
    have hcast (j : Fin m) : finRotate (m + 1) j.castSucc = j.succ := by
      apply Fin.ext
      rw [shellNext_val hk]
      simp only [Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
    simp only [hlast, hcast]

theorem revCodeAux_code {k : ℕ} {radix : ℕ} (hrad : 0 < radix)
    (w : Fin k → ℕ) (hdig : ∀ i, w i < radix) (acc : ℕ) :
    revCodeAux radix k (code radix w) acc =
      acc * radix ^ k + code radix (fun i : Fin k => w ⟨k - 1 - i.val, by omega⟩) := by
  induction k generalizing acc with
  | zero => simp [revCodeAux, code]
  | succ k ih =>
    have hsplit := code_castSucc radix w
    have hlast := hdig (Fin.last k)
    have hdiv : code radix w / radix = code radix (fun j : Fin k => w j.castSucc) := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ hrad,
        Nat.div_eq_of_lt hlast, zero_add]
    have hmod : code radix w % radix = w (Fin.last k) := by
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlast]
    rw [revCodeAux, hdiv, hmod, ih (fun j => w j.castSucc) (fun j => hdig j.castSucc)]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]
    congr 1
    symm
    rw [code_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (· * radix ^ k) (congrArg w (Fin.ext (by simp)))
    · exact congrArg (code radix) (funext fun j => congrArg w (Fin.ext (by simp; omega)))

theorem revCode_code {k : ℕ} {radix : ℕ} (hrad : 0 < radix)
    (w : Fin k → ℕ) (hdig : ∀ i, w i < radix) :
    revCode radix k (code radix w) =
      code radix (fun i : Fin k => w ⟨k - 1 - i.val, by omega⟩) := by
  simpa [revCode] using revCodeAux_code hrad w hdig 0

end RadixArithmetic

variable {k : ℕ} [NeZero k]

/-- Reversing a support-edge word moves the GAP to the preceding edge.
The corresponding physical vertex shift is handled by shellVertex. -/
def reframedWord (w : Fin k → ℕ) (f : Fin k × Bool) (i : Fin k) : ℕ :=
  if f.2 then w ((finRotate k).symm (shellEdge f.1 f.2 i))
  else w (shellEdge f.1 f.2 i)

omit [NeZero k] in
/-- The canonical gap at edge i belongs to the actual outer sector at
its mapped terminal VERTEX. Reflection exchanges the endpoints, hence
the same preceding-sector formula handles both directions and the seam. -/
theorem reframedWord_sector_index (hk : k ≤ 12) (hk3 : 3 ≤ k)
    (w : Fin k → ℕ) (shift i : Fin k) (reverse : Bool) :
    reframedWord w (shift, reverse) i =
      w ((finRotate k).symm (shellVertex shift reverse (finRotate k i))) := by
  have h := (of_decide_eq_true shellFrame_checked) ⟨k, by omega⟩ hk3 shift i reverse
  cases reverse
  · change shellVertex shift false i = shellEdge shift false i ∧
      shellVertex shift false (finRotate k i) = finRotate k (shellEdge shift false i) at h
    simp only [reframedWord, Bool.false_eq_true, ↓reduceIte, h.2, Equiv.symm_apply_apply]
  · change shellVertex shift true i = finRotate k (shellEdge shift true i) ∧
      shellVertex shift true (finRotate k i) = shellEdge shift true i at h
    simp only [reframedWord, ↓reduceIte, h.2]

private theorem finRotate_symm_val (hk : k ≤ 12) (i : Fin k) :
    ((finRotate k).symm i).val = (i.val + k - 1) % k := by
  have h1 : (finRotate k ((finRotate k).symm i)).val = i.val := by simp
  rw [shellNext_val hk] at h1
  have hlt1 := ((finRotate k).symm i).isLt
  have hlt2 := i.isLt
  by_cases hlast : ((finRotate k).symm i).val + 1 < k
  · rw [Nat.mod_eq_of_lt hlast] at h1
    have hval : ((finRotate k).symm i).val = i.val - 1 := by omega
    rw [hval]
    have heq : i.val + k - 1 = (i.val - 1) + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
  · have hval : ((finRotate k).symm i).val = k - 1 := by omega
    rw [hval, show k - 1 + 1 = k by omega, Nat.mod_self] at h1
    rw [hval, ← h1, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]

private theorem shellEdge_zero_false (i : Fin k) :
    shellEdge (0 : Fin k) false i = i := by
  apply Fin.ext
  simp [shellEdge, ownerMap, Nat.mod_eq_of_lt i.isLt]

private theorem shellEdge_at_zero (shift : Fin k) (reverse : Bool) :
    shellEdge shift reverse ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ = shift := by
  apply Fin.ext
  cases reverse <;> simp [shellEdge, ownerMap, Nat.mod_eq_of_lt shift.isLt]

private theorem shellEdge_zero_true_symm (hk : k ≤ 12) (i : Fin k) :
    ((finRotate k).symm (shellEdge (0 : Fin k) true i)).val = k - 1 - i.val := by
  rw [finRotate_symm_val hk]
  simp only [shellEdge, ownerMap, Fin.val_zero, zero_add, ite_true]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
  · rw [Nat.mod_eq_of_lt (by omega : k - i.val < k)]
    have heq : k - i.val + k - 1 = (k - 1 - i.val) + k := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [NeZero k] in
private theorem shellEdge_false_rot (hk : k ≤ 12) (shift i : Fin k) :
    shellEdge shift false (finRotate k i) = shellEdge (finRotate k shift) false i ∧
    shellEdge shift false (finRotate k i) = finRotate k (shellEdge shift false i) := by
  constructor <;> apply Fin.ext
  · simp only [shellEdge, ownerMap, Bool.false_eq_true, ↓reduceIte, shellNext_val hk,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    congr 1; omega
  · simp only [shellEdge, ownerMap, Bool.false_eq_true, ↓reduceIte, shellNext_val hk,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem shellEdge_true_rot (hk : k ≤ 12) (shift i : Fin k) :
    shellEdge shift true (finRotate k i) = shellEdge ((finRotate k).symm shift) true i ∧
    finRotate k (shellEdge shift true (finRotate k i)) = shellEdge shift true i := by
  have hs := shift.isLt
  have hi := i.isLt
  have h1 : (shift.val + k - (i.val + 1) % k) % k =
      ((shift.val + k - 1) % k + k - i.val) % k := by
    by_cases hi1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi1]
      by_cases hs0 : shift.val = 0
      · rw [hs0, zero_add]
        have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega : k - 1 < k)
        rw [this]
        have heq : k - 1 + k - i.val = (k - (i.val + 1)) + k := by omega
        rw [heq, Nat.add_mod_right]
      · have hmod : (shift.val + k - 1) % k = shift.val - 1 := by
          have : shift.val + k - 1 = (shift.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : shift.val - 1 < k)]
        rw [hmod]; congr 1; omega
    · have hik : i.val + 1 = k := by omega
      rw [hik, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right]
      by_cases hs0 : shift.val = 0
      · rw [hs0, zero_add]
        have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega : k - 1 < k)
        rw [this]
        have heq : k - 1 + k - i.val = k := by omega
        rw [heq, Nat.mod_self, Nat.zero_mod]
      · have hmod : (shift.val + k - 1) % k = shift.val - 1 := by
          have : shift.val + k - 1 = (shift.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : shift.val - 1 < k)]
        rw [hmod]
        have heq : shift.val - 1 + k - i.val = shift.val := by omega
        rw [heq]
  constructor <;> apply Fin.ext
  · simp only [shellEdge, ownerMap, ↓reduceIte, shellNext_val hk, finRotate_symm_val hk]
    exact h1
  · simp only [shellEdge, ownerMap, ↓reduceIte, shellNext_val hk, Nat.mod_add_mod]
    by_cases hi1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi1]
      congr 1; omega
    · have hik : i.val + 1 = k := by omega
      rw [hik, Nat.mod_self, Nat.sub_zero]
      have heq : shift.val + k + 1 = (shift.val + k - i.val) + k := by omega
      rw [heq, Nat.add_mod_right]

private theorem reframedWord_rot (hk : k ≤ 12) (w : Fin k → ℕ)
    (shift : Fin k) (reverse : Bool) :
    (fun i => reframedWord w (shift, reverse) (finRotate k i)) =
      reframedWord w (if reverse then (finRotate k).symm shift else finRotate k shift, reverse) := by
  funext i
  cases reverse
  · simp only [reframedWord, Bool.false_eq_true, ↓reduceIte, (shellEdge_false_rot hk shift i).1]
  · simp only [reframedWord, ↓reduceIte, (shellEdge_true_rot hk shift i).1]

private theorem minRotAux_mem {radix : ℕ} (hk : k ≤ 12) (hrad : 0 < radix)
    (w : Fin k → ℕ) (hdig : ∀ i, w i < radix) (steps : ℕ)
    (shift : Fin k) (reverse : Bool) (best : ℕ)
    (hbest : ∃ f : Fin k × Bool, best = code radix (reframedWord w f)) :
    ∃ f : Fin k × Bool,
      minRotAux radix (radix ^ (k - 1)) steps (code radix (reframedWord w (shift, reverse))) best =
        code radix (reframedWord w f) := by
  induction steps generalizing shift best with
  | zero => exact hbest
  | succ steps ih =>
    unfold minRotAux
    have hdig' : ∀ i, reframedWord w (shift, reverse) i < radix := by
      intro i; unfold reframedWord; split_ifs <;> exact hdig _
    have hrot : rot1 radix (radix ^ (k - 1)) (code radix (reframedWord w (shift, reverse))) =
        code radix (reframedWord w
          (if reverse then (finRotate k).symm shift else finRotate k shift, reverse)) := by
      rw [rot1_code hk hrad _ hdig', reframedWord_rot hk w shift reverse]
    rw [hrot]
    refine ih _ _ ?_
    split_ifs
    · exact ⟨(shift, reverse), rfl⟩
    · exact hbest

private theorem dihedralMin_mem {radix : ℕ} (hk : k ≤ 12) (hrad : 0 < radix)
    (w : Fin k → ℕ) (hdig : ∀ i, w i < radix) :
    ∃ f : Fin k × Bool,
      dihedralMin radix k (radix ^ (k - 1)) (code radix w) =
        code radix (reframedWord w f) := by
  unfold dihedralMin
  have hw0 : w = reframedWord w (0, false) := by
    funext i; simp [reframedWord, shellEdge_zero_false]
  have hwrev : (fun i : Fin k => w ⟨k - 1 - i.val, by omega⟩) = reframedWord w (0, true) := by
    funext i
    simp only [reframedWord, ite_true]
    apply congrArg w
    apply Fin.ext
    exact (shellEdge_zero_true_symm hk i).symm
  have hm1 : ∃ f : Fin k × Bool,
      minRotAux radix (radix ^ (k - 1)) k (code radix w) (code radix w) =
        code radix (reframedWord w f) := by
    simpa only [← hw0] using
      minRotAux_mem hk hrad w hdig k 0 false (code radix (reframedWord w (0, false))) ⟨(0, false), rfl⟩
  rw [revCode_code hrad w hdig, hwrev]
  exact minRotAux_mem hk hrad w hdig k 0 true _ hm1

structure Frame (b k : ℕ) where
  index : Fin (DiskCovering.N27.Lower.Classification.SupportWordData.table b k).size
  shift : Fin k
  reverse : Bool

def Frame.Binds {b : ℕ} (f : Frame b k) (hb : 0 < b) (w : Fin k → ℕ) : Prop :=
  ∀ i, ownerMap (support b hb w f.shift) f.reverse (sourceSupport b k hb f.index i) =
    support b hb w (shellEdge f.shift f.reverse i)

instance {b : ℕ} (f : Frame b k) (hb : 0 < b) (w : Fin k → ℕ) :
    Decidable (f.Binds hb w) := by
  unfold Frame.Binds
  infer_instance

/-- Preserve both physical support identities and EVERY original gap.
The reflected gap is at shift-i-1, as required by the vertex +1 map. -/
def Frame.Matches {b : ℕ} (f : Frame b k) (hb : 0 < b) (w : Fin k → ℕ) : Prop :=
  f.Binds hb w ∧ ∀ i, sourceWord b k f.index i = reframedWord w (f.shift, f.reverse) i

instance {b : ℕ} (f : Frame b k) (hb : 0 < b) (w : Fin k → ℕ) :
    Decidable (f.Matches hb w) := by
  unfold Frame.Matches
  infer_instance

omit [NeZero k] in
private theorem prefix_finRotate_mod {b : ℕ} (hk : k ≤ 12) (w : Fin k → ℕ)
    (hsum : (∑ i, w i) = b) (j : Fin k) :
    «prefix» w (finRotate k j).val % b = («prefix» w j.val + w j) % b := by
  rw [shellNext_val hk]
  have hj := j.isLt
  by_cases hlt : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, prefix_succ]
  · have heq : j.val + 1 = k := by omega
    rw [heq, Nat.mod_self, prefix_zero, Nat.zero_mod, ← prefix_succ, heq, prefix_full, hsum, Nat.mod_self]

private theorem binds_of_reframedWord {b : ℕ} (hb : 0 < b) (hk : k ≤ 12)
    (w : Fin k → ℕ) (hsum : (∑ i, w i) = b) (shift : Fin k) (reverse : Bool)
    (i : Fin k) :
    ownerMap (support b hb w shift) reverse
      (support b hb (reframedWord w (shift, reverse)) i) =
      support b hb w (shellEdge shift reverse i) := by
  suffices h : ∀ n (hn : n < k),
      ownerMap (support b hb w shift) reverse
        (support b hb (reframedWord w (shift, reverse)) ⟨n, hn⟩) =
        support b hb w (shellEdge shift reverse ⟨n, hn⟩) from h i.val i.isLt
  intro n
  induction n with
  | zero =>
    intro hn
    apply Fin.ext
    rw [shellEdge_at_zero]
    cases reverse <;> simp [ownerMap, support, Nat.mod_eq_of_lt (Nat.mod_lt _ hb)]
  | succ n ih =>
    intro hn
    let i0 : Fin k := ⟨n, by omega⟩
    have hi1 : (⟨n + 1, hn⟩ : Fin k) = finRotate k i0 := by
      apply Fin.ext
      rw [shellNext_val hk]
      exact (Nat.mod_eq_of_lt hn).symm
    have hih := congrArg Fin.val (ih (by omega))
    apply Fin.ext
    cases reverse
    · simp only [ownerMap, support, Bool.false_eq_true, ↓reduceIte] at hih ⊢
      have hp : «prefix» (reframedWord w (shift, false)) (n + 1) =
          «prefix» (reframedWord w (shift, false)) n + w (shellEdge shift false i0) := by
        simpa [reframedWord] using prefix_succ (reframedWord w (shift, false)) i0
      rw [hp, hi1, (shellEdge_false_rot hk shift i0).2, prefix_finRotate_mod hk w hsum]
      calc
        («prefix» w shift.val % b +
            («prefix» (reframedWord w (shift, false)) n + w (shellEdge shift false i0)) % b) % b
          = ((«prefix» w shift.val % b + «prefix» (reframedWord w (shift, false)) n % b) % b +
              w (shellEdge shift false i0)) % b := by
            simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        _ = («prefix» w (shellEdge shift false i0).val % b + w (shellEdge shift false i0)) % b := by
            rw [hih]
        _ = («prefix» w (shellEdge shift false i0).val + w (shellEdge shift false i0)) % b := by
            simp only [Nat.mod_add_mod]
    · simp only [ownerMap, support, ↓reduceIte] at hih ⊢
      let i1 : Fin k := ⟨n + 1, hn⟩
      have hrot : finRotate k (shellEdge shift true i1) = shellEdge shift true i0 := by
        change finRotate k (shellEdge shift true ⟨n + 1, hn⟩) = _
        rw [hi1]; exact (shellEdge_true_rot hk shift i0).2
      have hgap : reframedWord w (shift, true) i0 = w (shellEdge shift true i1) := by
        simp only [reframedWord, ↓reduceIte]
        congr 1
        rw [← hrot, Equiv.symm_apply_apply]
      have hp : «prefix» (reframedWord w (shift, true)) (n + 1) =
          «prefix» (reframedWord w (shift, true)) n + w (shellEdge shift true i1) := by
        rw [← hgap]
        exact prefix_succ (reframedWord w (shift, true)) i0
      have hstep : «prefix» w (shellEdge shift true i0).val % b =
          («prefix» w (shellEdge shift true i1).val + w (shellEdge shift true i1)) % b := by
        rw [← hrot]
        exact prefix_finRotate_mod hk w hsum (shellEdge shift true i1)
      rw [hp]
      set A := «prefix» w shift.val % b
      set P := «prefix» (reframedWord w (shift, true)) n % b
      set W := w (shellEdge shift true i1)
      set E1 := «prefix» w (shellEdge shift true i1).val % b
      have hA : A < b := Nat.mod_lt _ hb
      have hP : P < b := Nat.mod_lt _ hb
      have hE1 : E1 < b := Nat.mod_lt _ hb
      have hE0 : (A + b - P) % b = (E1 + W) % b := by
        rw [hih, hstep]
        simp only [E1, Nat.mod_add_mod]
      have hQ : (E1 + («prefix» (reframedWord w (shift, true)) n + W) % b) % b = A := by
        calc
          (E1 + («prefix» (reframedWord w (shift, true)) n + W) % b) % b
            = ((E1 + W) % b + P) % b := by
              simp only [E1, P, Nat.add_mod_mod, Nat.mod_add_mod]
              congr 1; omega
          _ = ((A + b - P) % b + P) % b := by rw [← hE0]
          _ = (A + b - P + P) % b := by simp only [Nat.mod_add_mod]
          _ = (A + b) % b := by congr 1; omega
          _ = A := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hA]
      set Q := («prefix» (reframedWord w (shift, true)) n + W) % b
      change (E1 + Q) % b = A at hQ
      have hQlt : Q < b := Nat.mod_lt _ hb
      by_cases hsumlt : E1 + Q < b
      · have hAQ : A = E1 + Q := by rw [← hQ, Nat.mod_eq_of_lt hsumlt]
        have heq : A + b - Q = E1 + b := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hE1]
      · have hmod : (E1 + Q) % b = E1 + Q - b := by
          conv_lhs => rw [show E1 + Q = (E1 + Q - b) + b by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : E1 + Q - b < b)]
        have hAQ : A = E1 + Q - b := hQ.symm.trans hmod
        have heq : A + b - Q = E1 := by omega
        rw [heq, Nat.mod_eq_of_lt hE1]

/-- B17 keeps the full ORIGINAL superset: the newly proved two-step bound
is not used to silently shrink either original B17 table. -/
def Valid (b : ℕ) (hb : 0 < b) (w : Fin k → ℕ) : Prop :=
  DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed b k (used (support b hb w)).card
    (repeated (support b hb w)).card ∧
    (b = 16 → ∀ i, w i + w (finRotate k i) ≤ b - 10)

instance (b : ℕ) (hb : 0 < b) (w : Fin k → ℕ) : Decidable (Valid b hb w) := by
  unfold Valid
  infer_instance

section StreamingCensus

def allDigits (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allDigits f n

theorem allDigits_sound (f : ℕ → Bool) (n d : ℕ)
    (h : allDigits f n = true) (hd : d ≤ n) : f d = true := by
  induction n with
  | zero =>
    have : d = 0 := by omega
    subst this
    exact h
  | succ n ih =>
    simp only [allDigits, Bool.and_eq_true] at h
    by_cases he : d = n + 1
    · subst he; exact h.1
    · exact ih h.2 (by omega)

def dfsCheck (b k cap radix powTop : ℕ) (table : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | 1, total, _, _, _, usedCnt, repCnt, first, prev, enc =>
      if total ≤ cap then
        if b = 16 ∧ (6 < prev + total ∨ 6 < total + first) then true
        else if decide (DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed b k usedCnt repCnt) then
          (findCode table (dihedralMin radix k powTop (enc * radix + total))).isSome
        else true
      else true
  | rem + 2, total, curPos, usedMask, repMask, usedCnt, repCnt, first, prev, enc =>
      if total ≤ cap * (rem + 2) then
        allDigits (fun d =>
          if d ≤ total then
            if b = 16 ∧ rem + 2 < k ∧ 6 < prev + d then true
            else
              let nextPos := (curPos + d) % b
              let bit := 1 <<< nextPos
              let isUsed := usedMask.testBit nextPos
              let isRep := repMask.testBit nextPos
              let usedMask' := usedMask ||| bit
              let repMask' := if isUsed then repMask ||| bit else repMask
              let usedCnt' := if isUsed then usedCnt else usedCnt + 1
              let repCnt' := if isUsed && !isRep then repCnt + 1 else repCnt
              let first' := if rem + 2 = k then d else first
              dfsCheck b k cap radix powTop table (rem + 1) (total - d) nextPos
                usedMask' repMask' usedCnt' repCnt' first' d (enc * radix + d)
          else true) cap
      else true

def check (b k : ℕ) [NeZero k] (_hb : 0 < b) : Bool :=
  let cap := b - 12
  let radix := b - 11
  let powTop := radix ^ (k - 1)
  dfsCheck b k cap radix powTop (DiskCovering.N27.Lower.Classification.SupportWordData.table b k) k b 0 1 0 1 0 0 0 0

private def prefixCode {m : ℕ} (radix : ℕ) (w : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if h : n < m then prefixCode radix w n * radix + w ⟨n, h⟩ else prefixCode radix w n

private theorem prefixCode_eq {m : ℕ} (radix : ℕ) (w : Fin m → ℕ) (n : ℕ) (hn : n ≤ m) :
    prefixCode radix w n = code radix (fun j : Fin n => w ⟨j.val, by omega⟩) := by
  induction n with
  | zero => simp [prefixCode, code]
  | succ n ih =>
    have hlt : n < m := by omega
    simp only [prefixCode, hlt, dite_true, ih (by omega)]
    rw [code_castSucc]
    rfl

private theorem prefixCode_full {m : ℕ} (radix : ℕ) (w : Fin m → ℕ) :
    prefixCode radix w m = code radix w := by
  simpa using prefixCode_eq radix w m le_rfl

private def occSet {b m : ℕ} (hb : 0 < b) (w : Fin m → ℕ) (t : ℕ) (o : Fin b) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j.val ≤ t ∧ support b hb w j = o

private theorem occSet_succ {b m : ℕ} (hb : 0 < b) (w : Fin m → ℕ)
    (t : ℕ) (ht : t + 1 < m) (o : Fin b) :
    occSet hb w (t + 1) o =
      if support b hb w ⟨t + 1, ht⟩ = o then insert ⟨t + 1, ht⟩ (occSet hb w t o)
      else occSet hb w t o := by
  ext j
  split_ifs with heq
  · simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ⟨hle, hs⟩
      by_cases hj : j.val = t + 1
      · left; exact Fin.ext hj
      · right; exact ⟨by omega, hs⟩
    · rintro (rfl | ⟨hle, hs⟩)
      · exact ⟨le_rfl, heq⟩
      · exact ⟨by omega, hs⟩
  · simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hle, hs⟩
      have hj : j.val ≠ t + 1 := by
        intro h
        have hfin : j = ⟨t + 1, ht⟩ := Fin.ext h
        rw [hfin] at hs
        exact heq hs
      exact ⟨by omega, hs⟩
    · intro ⟨hle, hs⟩
      exact ⟨by omega, hs⟩

private theorem testBit_or_one_shiftLeft (mask p q : ℕ) :
    (mask ||| (1 <<< p)).testBit q = (mask.testBit q || decide (q = p)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : q < p
  · simp [Nat.not_le.mpr hlt, Nat.ne_of_lt hlt]
  · have hge : p ≤ q := by omega
    by_cases heq : q = p
    · subst heq; simp
    · have hgt : 0 < q - p := by omega
      have h1 : (1 : ℕ).testBit (q - p) = false := by
        cases hq : q - p with
        | zero => omega
        | succ r => simp [Nat.testBit_succ]
      simp [hge, heq, h1]

private theorem card_filter_or_bit {b : ℕ} (mask : ℕ) (q : Fin b) :
    (Finset.univ.filter fun o : Fin b => (mask ||| (1 <<< q.val)).testBit o.val = true).card =
      if mask.testBit q.val then
        (Finset.univ.filter fun o : Fin b => mask.testBit o.val = true).card
      else
        (Finset.univ.filter fun o : Fin b => mask.testBit o.val = true).card + 1 := by
  have hset : (Finset.univ.filter fun o : Fin b => (mask ||| (1 <<< q.val)).testBit o.val = true) =
      insert q (Finset.univ.filter fun o : Fin b => mask.testBit o.val = true) := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h
  rw [hset]
  split_ifs with hbit
  · rw [Finset.insert_eq_of_mem (by simp [hbit])]
  · rw [Finset.card_insert_of_notMem (by simp [hbit])]

private theorem suffix_sum_le_mul {m : ℕ} (w : Fin m → ℕ) (cap idx : ℕ)
    (hcap : ∀ i, w i ≤ cap) (hidx : idx ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => idx ≤ i.val), w i) ≤ cap * (m - idx) := by
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m => idx ≤ i.val), cap :=
      Finset.sum_le_sum fun i _ => hcap i
    _ = (Finset.univ.filter (fun i : Fin m => idx ≤ i.val)).card * cap := by simp
    _ = (m - idx) * cap := by
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin m => i.val < idx)).card = idx := by
        have hbij : (Finset.univ.filter (fun i : Fin m => i.val < idx)) =
            (Finset.univ : Finset (Fin idx)).image (fun j => ⟨j.val, by omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < idx))
          (Finset.univ.filter (fun i : Fin m => idx ≤ i.val)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : (Finset.univ.filter (fun i : Fin m => i.val < idx)) ∪
          (Finset.univ.filter (fun i : Fin m => idx ≤ i.val)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (lt_or_ge _ _)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcard] at htot
      omega
    _ = cap * (m - idx) := Nat.mul_comm _ _

private theorem prefix_add_suffix {m : ℕ} (w : Fin m → ℕ) (idx : ℕ) :
    «prefix» w idx + (∑ i ∈ Finset.univ.filter (fun i : Fin m => idx ≤ i.val), w i) =
      ∑ i : Fin m, w i := by
  unfold «prefix»
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < idx))
      (Finset.univ.filter (fun i : Fin m => idx ≤ i.val)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : (Finset.univ.filter (fun i : Fin m => i.val < idx)) ∪
      (Finset.univ.filter (fun i : Fin m => idx ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge _ _)
  rw [← Finset.sum_union hdisj, hunion]

omit [NeZero k] in
private theorem dfsCheck_sound {b : ℕ} (hb : 0 < b) (hk : k ≤ 12) (hk2 : 2 ≤ k)
    (w : Fin k → ℕ) (hsum : (∑ i, w i) = b) (hcap : ∀ i, w i ≤ b - 12)
    (hvalid : Valid b hb w) :
    ∀ (rem : ℕ) (hrem1 : 1 ≤ rem) (hremk : rem ≤ k)
      (total curPos usedMask repMask usedCnt repCnt first prev enc : ℕ),
      total = b - «prefix» w (k - rem) →
      curPos = «prefix» w (k - rem) % b →
      (∀ o : Fin b, usedMask.testBit o.val = true ↔ (occSet hb w (k - rem) o).Nonempty) →
      (∀ o : Fin b, repMask.testBit o.val = true ↔ 2 ≤ (occSet hb w (k - rem) o).card) →
      usedCnt = (Finset.univ.filter fun o : Fin b => usedMask.testBit o.val = true).card →
      repCnt = (Finset.univ.filter fun o : Fin b => repMask.testBit o.val = true).card →
      (0 < k - rem → first = w ⟨0, by omega⟩) →
      (0 < k - rem → prev = w ⟨k - rem - 1, by omega⟩) →
      enc = prefixCode (b - 11) w (k - rem) →
      dfsCheck b k (b - 12) (b - 11) ((b - 11) ^ (k - 1)) (DiskCovering.N27.Lower.Classification.SupportWordData.table b k)
        rem total curPos usedMask repMask usedCnt repCnt first prev enc = true →
      (findCode (DiskCovering.N27.Lower.Classification.SupportWordData.table b k)
        (dihedralMin (b - 11) k ((b - 11) ^ (k - 1)) (code (b - 11) w))).isSome = true := by
  intro rem
  induction rem with
  | zero => intro hrem1; omega
  | succ rem' ih =>
    cases rem' with
    | zero =>
      intro _ _ total curPos usedMask repMask usedCnt repCnt first prev enc htot _
        hused hrep huc hrc hfirst hprev henc hdfs
      have hidx : k - 1 < k := by omega
      have htot_eq : total = w ⟨k - 1, hidx⟩ := by
        have hp : «prefix» w ((k - 1) + 1) = «prefix» w (k - 1) + w ⟨k - 1, hidx⟩ := by
          simpa only [Fin.val_mk] using prefix_succ w ⟨k - 1, hidx⟩
        have hfull : «prefix» w ((k - 1) + 1) = b := by
          rw [show (k - 1) + 1 = k by omega, prefix_full, hsum]
        have htot' : total = b - «prefix» w (k - 1) := by simpa using htot
        omega
      have htot_le : total ≤ b - 12 := htot_eq ▸ hcap ⟨k - 1, hidx⟩
      have hadj : ¬ (b = 16 ∧ (6 < prev + total ∨ 6 < total + first)) := by
        rintro ⟨hb16, hor⟩
        have hpv := hprev (by omega)
        have hfv := hfirst (by omega)
        have hpair := hvalid.2 hb16
        rcases hor with hlt | hlt
        · have h1 := hpair ⟨k - 2, by omega⟩
          have hrot : finRotate k ⟨k - 2, by omega⟩ = ⟨k - 1, hidx⟩ := by
            apply Fin.ext; rw [shellNext_val hk]
            simp only
            exact (Nat.mod_eq_of_lt (by omega : k - 2 + 1 < k)).trans (by omega)
          rw [hrot] at h1
          have hprev_eq : prev = w ⟨k - 2, by omega⟩ := by
            simpa [show k - 1 - 1 = k - 2 by omega] using hpv
          omega
        · have h1 := hpair ⟨k - 1, hidx⟩
          have hrot : finRotate k ⟨k - 1, hidx⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [shellNext_val hk]
            rw [show k - 1 + 1 = k by omega, Nat.mod_self]
          rw [hrot] at h1
          omega
      have hocc_all (o : Fin b) : occSet hb w (k - 1) o =
          Finset.univ.filter fun j : Fin k => support b hb w j = o := by
        ext j; simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have := j.isLt; omega
      have hused_set : (Finset.univ.filter fun o : Fin b => usedMask.testBit o.val = true) =
          used (support b hb w) := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hused o, hocc_all o,
          Finset.Nonempty, used, Finset.mem_image]
      have hrep_set : (Finset.univ.filter fun o : Fin b => repMask.testBit o.val = true) =
          repeated (support b hb w) := by
        ext o
        unfold repeated used DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrep o, hocc_all o,
          Finset.mem_image]
        constructor
        · intro h2
          refine ⟨?_, h2⟩
          obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by omega : 0 < (Finset.univ.filter fun j : Fin k => support b hb w j = o).card)
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        · exact And.right
      have huc_eq : usedCnt = (used (support b hb w)).card := by rw [huc, hused_set]
      have hrc_eq : repCnt = (repeated (support b hb w)).card := by rw [hrc, hrep_set]
      have hallow : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed b k usedCnt repCnt := by
        rw [huc_eq, hrc_eq]; exact hvalid.1
      have henc_full : enc * (b - 11) + total = code (b - 11) w := by
        have hk_eq := congrArg (prefixCode (b - 11) w) (show k = (k - 1) + 1 by omega)
        simp only [prefixCode, hidx, dite_true] at hk_eq
        rw [henc, htot_eq, ← prefixCode_full (b - 11) w, hk_eq]
      unfold dfsCheck at hdfs
      rw [ite_eq_left htot_le, ite_eq_right hadj, ite_eq_left (decide_eq_true hallow), henc_full] at hdfs
      exact hdfs
    | succ r =>
      intro _ hremk total curPos usedMask repMask usedCnt repCnt first prev enc htot hcur
        hused hrep huc hrc hfirst hprev henc hdfs
      set idx := k - (r + 2)
      have hidx : idx < k := by omega
      have hidx1 : idx + 1 < k := by omega
      have hsuf_eq : total = ∑ i ∈ Finset.univ.filter (fun i : Fin k => idx ≤ i.val), w i := by
        have hps := prefix_add_suffix w idx
        omega
      have htot_bound : total ≤ (b - 12) * (r + 2) := by
        rw [hsuf_eq]
        simpa [show k - idx = r + 2 by omega] using suffix_sum_le_mul w (b - 12) idx hcap (by omega)
      unfold dfsCheck at hdfs
      rw [ite_eq_left htot_bound] at hdfs
      let d := w ⟨idx, hidx⟩
      have hd_cap : d ≤ b - 12 := hcap ⟨idx, hidx⟩
      have hstep := allDigits_sound _ (b - 12) d hdfs hd_cap
      have hp_succ : «prefix» w (idx + 1) = «prefix» w idx + d := prefix_succ w ⟨idx, hidx⟩
      have hp_le : «prefix» w (idx + 1) ≤ b := by
        have hps := prefix_add_suffix w (idx + 1); omega
      have hd_le : d ≤ total := by omega
      rw [ite_eq_left hd_le] at hstep
      have hadj : ¬ (b = 16 ∧ r + 2 < k ∧ 6 < prev + d) := by
        rintro ⟨hb16, hlt_k, hgt⟩
        have hidx_pos : 0 < idx := by omega
        have hpv := hprev hidx_pos
        have hpair := hvalid.2 hb16 ⟨idx - 1, by omega⟩
        have hrot : finRotate k ⟨idx - 1, by omega⟩ = ⟨idx, hidx⟩ := by
          apply Fin.ext; rw [shellNext_val hk]
          simp only
          exact (Nat.mod_eq_of_lt (by omega : idx - 1 + 1 < k)).trans (by omega)
        rw [hrot] at hpair
        have hprev_eq : prev = w ⟨idx - 1, by omega⟩ := hpv
        dsimp only [d] at hgt
        omega
      rw [ite_eq_right hadj] at hstep
      set nextPos := (curPos + d) % b
      have hnextPos : nextPos = «prefix» w (idx + 1) % b := by
        change (curPos + d) % b = _
        rw [hcur, hp_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsup_next : support b hb w ⟨idx + 1, hidx1⟩ = ⟨nextPos, Nat.mod_lt _ hb⟩ := by
        apply Fin.ext; exact hnextPos.symm
      have hnext_not_mem (o : Fin b) : ⟨idx + 1, hidx1⟩ ∉ occSet hb w idx o := by
        simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hidx_next : k - (r + 1) = idx + 1 := by omega
      apply ih (by omega) (by omega) (total - d) nextPos
        (usedMask ||| (1 <<< nextPos))
        (if usedMask.testBit nextPos then repMask ||| (1 <<< nextPos) else repMask)
        (if usedMask.testBit nextPos then usedCnt else usedCnt + 1)
        (if usedMask.testBit nextPos && !repMask.testBit nextPos then repCnt + 1 else repCnt)
        (if r + 2 = k then d else first) d (enc * (b - 11) + d)
      · rw [hidx_next]; omega
      · rw [hidx_next]; exact hnextPos
      · intro o
        rw [hidx_next, occSet_succ hb w idx hidx1 o, hsup_next, testBit_or_one_shiftLeft,
          Bool.or_eq_true, decide_eq_true_eq, hused o]
        split_ifs with heq
        · subst heq; simp [Finset.insert_nonempty]
        · have hne : o.val ≠ nextPos := fun h => heq (Fin.ext h.symm)
          simp [hne]
      · intro o
        rw [hidx_next, occSet_succ hb w idx hidx1 o, hsup_next]
        split_ifs with hbit heq heq
        · rw [testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, hrep o]
          have h1 : 1 ≤ (occSet hb w idx o).card :=
            Finset.card_pos.mpr ((hused o).mp (by simpa [← heq] using hbit))
          rw [Finset.card_insert_of_notMem (hnext_not_mem o)]
          have : o.val = nextPos := by simpa using congrArg Fin.val heq.symm
          simp only [this, or_true, true_iff]
          exact Nat.succ_le_succ h1
        · rw [testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, hrep o]
          have hne : o.val ≠ nextPos := fun h => heq (Fin.ext h.symm)
          simp [hne]
        · rw [hrep o, Finset.card_insert_of_notMem (hnext_not_mem o)]
          have hne : ¬ (occSet hb w idx o).Nonempty := by
            intro hne
            have ht := (hused o).mpr hne
            have : o.val = nextPos := by simpa using congrArg Fin.val heq.symm
            rw [this] at ht; exact hbit ht
          have h0 : (occSet hb w idx o).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
          omega
        · exact hrep o
      · have hcf := card_filter_or_bit (b := b) usedMask ⟨nextPos, Nat.mod_lt _ hb⟩
        rw [huc]; simpa using hcf.symm
      · by_cases hu : usedMask.testBit nextPos = true
        · have hcf := card_filter_or_bit (b := b) repMask ⟨nextPos, Nat.mod_lt _ hb⟩
          rw [ite_eq_left hu, hcf, hrc]
          by_cases hr : repMask.testBit nextPos = true <;> simp [hu, hr]
        · simp [hu, hrc]
      · intro _
        split_ifs with h0
        · have hidx0 : idx = 0 := by omega
          exact congrArg w (Fin.ext hidx0)
        · exact hfirst (by omega)
      · intro _
        exact congrArg w (Fin.ext (by simp only; omega))
      · rw [hidx_next, henc]
        simp only [prefixCode, hidx, dite_true]; rfl
      · exact hstep

theorem check_sound_matches {b : ℕ} (hb : 0 < b) (hb12 : 12 ≤ b) (hk : k ≤ 12) (hk2 : 2 ≤ k)
    (hcheck : check b k hb = true) (w : Fin k → ℕ)
    (hsum : (∑ i, w i) = b) (hcap : ∀ i, w i ≤ b - 12) (hvalid : Valid b hb w) :
    ∃ f : Frame b k, f.Matches hb w := by
  have hfound : (findCode (DiskCovering.N27.Lower.Classification.SupportWordData.table b k)
      (dihedralMin (b - 11) k ((b - 11) ^ (k - 1)) (code (b - 11) w))).isSome = true := by
    apply dfsCheck_sound hb hk hk2 w hsum hcap hvalid k (by omega) le_rfl b 0 1 0 1 0 0 0 0
    · simp
    · simp
    · intro o
      simp only [Nat.sub_self, occSet, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have htb : (1 : ℕ).testBit o.val = decide (o.val = 0) := by
        cases ho : o.val with
        | zero => simp
        | succ r => simp [Nat.testBit_succ]
      rw [htb, decide_eq_true_eq]
      constructor
      · intro h0
        refine ⟨⟨0, by omega⟩, le_rfl, Fin.ext ?_⟩
        simp [support, h0]
      · rintro ⟨j, hj0, hjs⟩
        have hj : j.val = 0 := by omega
        have := congrArg Fin.val hjs
        simpa [support, hj] using this.symm
    · intro o
      simp only [Nat.sub_self, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_le]
      have hsub : occSet hb w 0 o ⊆ {⟨0, by omega⟩} := by
        intro j hj
        simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_singleton]
        exact Fin.ext (by simp only; omega)
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hcard
      omega
    · have hset : (Finset.univ.filter fun o : Fin b => (1 : ℕ).testBit o.val = true) =
          {⟨0, hb⟩} := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases ho : o.val with
        | zero => simp [Fin.ext_iff, ho]
        | succ r => simp [Nat.testBit_succ, Fin.ext_iff, ho]
      rw [hset, Finset.card_singleton]
    · simp
    · intro h; omega
    · intro h; omega
    · simp [prefixCode]
    · exact hcheck
  obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hfound
  have htable := findCode_eq _ _ idx hidx
  have hrad : 0 < b - 11 := by omega
  have hdig : ∀ i, w i < b - 11 := fun i => by have := hcap i; omega
  obtain ⟨⟨shift, reverse⟩, hmin⟩ := dihedralMin_mem hk hrad w hdig
  refine ⟨⟨idx, shift, reverse⟩, ?_, ?_⟩
  · intro i
    have hsw : sourceWord b k idx = reframedWord w (shift, reverse) := by
      funext j
      unfold sourceWord
      rw [htable, hmin]
      exact decode_code hrad (reframedWord w (shift, reverse))
        (fun l => by unfold reframedWord; split_ifs <;> exact hdig _) j
    change ownerMap (support b hb w shift) reverse (support b hb (sourceWord b k idx) i) = _
    rw [hsw]
    exact binds_of_reframedWord hb hk w hsum shift reverse i
  · intro i
    unfold sourceWord
    rw [htable, hmin]
    exact decode_code hrad (reframedWord w (shift, reverse))
      (fun l => by unfold reframedWord; split_ifs <;> exact hdig _) i

theorem b16k9_checked : check 16 9 (by decide) = true := by native_decide
theorem b16k10_checked : check 16 10 (by decide) = true := by native_decide
theorem b17k8_checked : check 17 8 (by decide) = true := by native_decide
theorem b17k9_checked : check 17 9 (by decide) = true := by native_decide

theorem checked {b : ℕ} (hb : 0 < b) (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent b k) :
    check b k hb = true := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact b16k9_checked
  · exact b16k10_checked
  · exact b17k8_checked
  · exact b17k9_checked

theorem complete_matches {b : ℕ} (hb : 0 < b) (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent b k)
    (w : Fin k → ℕ) (hsum : (∑ i, w i) = b) (hcap : ∀ i, w i ≤ b - 12)
    (hvalid : Valid b hb w) : ∃ f : Frame b k, f.Matches hb w := by
  have hb12 : 12 ≤ b := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hk12 : k ≤ 12 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hk2 : 2 ≤ k := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact check_sound_matches hb hb12 hk12 hk2 (checked hb hp) w hsum hcap hvalid

theorem complete {b : ℕ} (hb : 0 < b) (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent b k)
    (w : Fin k → ℕ) (hsum : (∑ i, w i) = b) (hcap : ∀ i, w i ≤ b - 12)
    (hvalid : Valid b hb w) : ∃ f : Frame b k, f.Binds hb w := by
  obtain ⟨f, hmatch⟩ := complete_matches hb hp w hsum hcap hvalid
  exact ⟨f, hmatch.1⟩

end StreamingCensus

/-- Bind the arithmetic owner representation to the SINGLE common angle
frame used by source consumption, including reflected switch endpoints. -/
def ownerBindingCheck (b : ℕ) [NeZero b] : Bool := decide
  (∀ (base i : Fin b) (reverse : Bool), ownerMap base reverse i = Residual.PhaseClosure.OwnerFrames.owner base reverse i)

theorem owner_binding_sixteen : ownerBindingCheck 16 = true := by decide +kernel
theorem owner_binding_seventeen : ownerBindingCheck 17 = true := by decide +kernel

theorem ownerMap_eq_owner {b : ℕ} [NeZero b] (hb : b = 16 ∨ b = 17)
    (base : Fin b) (reverse : Bool) (i : Fin b) :
    ownerMap base reverse i = Residual.PhaseClosure.OwnerFrames.owner base reverse i := by
  have h : ownerBindingCheck b = true := by
    rcases hb with rfl | rfl
    · exact owner_binding_sixteen
    · exact owner_binding_seventeen
  exact (of_decide_eq_true h) base i reverse

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

/-- The full original-word entrance for the CALLER'S SAME cyclic lift.
Both canonical frame formulas and the raw increment-word match are kept,
so an actual outer fan using this L need not choose another lift. -/
theorem actual_original_word_of_lift
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (L : DiskCovering.N27.Lower.Classification.SupportRunOrder.ActualSupportLift C D) :
    ∃ f : Frame C.ownerCycle.count D.size,
      f.Matches C.ownerCycle.count_pos L.increment ∧
      (let base := Residual.PhaseClosure.OwnerFrames.composeShift (C.supportCycleIndex D 0)
          L.reverse (wordSupport L f.shift)
       let reverse := Residual.PhaseClosure.OwnerFrames.composeReverse L.reverse f.reverse
       (Residual.PhaseClosure.OwnerFrames.frame base reverse).check = true ∧
       (∀ i, Residual.PhaseClosure.OwnerFrames.owner base reverse
         (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
           C.supportCycleIndex D (shellEdge f.shift f.reverse i)) ∧
       (∀ i, (D.outsideFace (shellEdge f.shift f.reverse i)).val =
         {D.vertex (shellVertex f.shift f.reverse i),
           D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
           C.ownerCycle.owner (Residual.PhaseClosure.OwnerFrames.owner base reverse
             (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))})) := by
  have hp' : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.ownerCycle.count D.size := by
    simpa only [C.ownerCycle_count] using hp
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rcases hp' with h | h | h | h <;> omega
  have hm : C.ownerCycle.count ≤ 18 := by omega
  have hcounts := wordSupport_counts hm L
  have hvalid : Valid C.ownerCycle.count C.ownerCycle.count_pos L.increment := by
    constructor
    · change DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed C.ownerCycle.count D.size
        (used (wordSupport L)).card (repeated (wordSupport L)).card
      rw [hcounts.1, hcounts.2]
      have hpat := DiskCovering.N27.Lower.Classification.SupportPatternBounds.actual_cycle_counts C D hp
      rwa [← C.ownerCycle_count] at hpat
    · intro _ i
      exact DiskCovering.N27.Lower.Classification.SupportWordBounds.adjacent_steps C D hB L i
  obtain ⟨f, hmatch⟩ := complete_matches C.ownerCycle.count_pos hp' L.increment L.increment_sum
    (DiskCovering.N27.Lower.Classification.SupportWordBounds.single_step C D hB L) hvalid
  have hf := hmatch.1
  change ∀ i, ownerMap (wordSupport L f.shift) f.reverse
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
        wordSupport L (shellEdge f.shift f.reverse i) at hf
  let base := Residual.PhaseClosure.OwnerFrames.composeShift (C.supportCycleIndex D 0)
    L.reverse (wordSupport L f.shift)
  let reverse := Residual.PhaseClosure.OwnerFrames.composeReverse L.reverse f.reverse
  have hbind (i : Fin D.size) : Residual.PhaseClosure.OwnerFrames.owner base reverse
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
        C.supportCycleIndex D (shellEdge f.shift f.reverse i) := by
    change Residual.PhaseClosure.OwnerFrames.owner
      (Residual.PhaseClosure.OwnerFrames.composeShift (C.supportCycleIndex D 0) L.reverse (wordSupport L f.shift))
      (Residual.PhaseClosure.OwnerFrames.composeReverse L.reverse f.reverse) _ = _
    rw [Residual.PhaseClosure.OwnerFrames.owner_composition hB]
    rw [← ownerMap_eq_owner hB (wordSupport L f.shift) f.reverse, hf]
    rw [← ownerMap_eq_owner hB (C.supportCycleIndex D 0) L.reverse]
    exact prefix_recovers_support hm L (shellEdge f.shift f.reverse i)
  refine ⟨f, hmatch, Residual.PhaseClosure.OwnerFrames.frame_checked hB base reverse, hbind, ?_⟩
  intro i
  have hbind' (j : Fin D.size) :
      ownerEquiv hm base reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index j) =
          C.supportCycleIndex D (shellEdge f.shift f.reverse j) := by
    change ownerMap base reverse _ = _
    rw [ownerMap_eq_owner hB]
    exact hbind j
  have h := framed_oii C D f.shift f.reverse (ownerEquiv hm base reverse)
    (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index) hbind' i
  change (D.outsideFace (shellEdge f.shift f.reverse i)).val =
    {D.vertex (shellVertex f.shift f.reverse i),
      D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
      C.ownerCycle.owner (ownerMap base reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))} at h
  simpa only [ownerMap_eq_owner hB] using h

/-- Every arbitrary actual cover in the four parents reaches an ORIGINAL
word index. The same base/reversal works for every owner, every OII face,
and the original closed angle frame. No canonical-frame premise remains. -/
theorem actual_original_word (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ f : Frame C.ownerCycle.count D.size,
      ∃ base : Fin C.ownerCycle.count, ∃ reverse : Bool,
        (Residual.PhaseClosure.OwnerFrames.frame base reverse).check = true ∧
        (∀ i, Residual.PhaseClosure.OwnerFrames.owner base reverse
          (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
            C.supportCycleIndex D (shellEdge f.shift f.reverse i)) ∧
        (∀ i, (D.outsideFace (shellEdge f.shift f.reverse i)).val =
          {D.vertex (shellVertex f.shift f.reverse i),
            D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
            C.ownerCycle.owner (Residual.PhaseClosure.OwnerFrames.owner base reverse
              (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))}) := by
  have hp' : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.ownerCycle.count D.size := by
    simpa only [C.ownerCycle_count] using hp
  have hB : C.ownerCycle.count = 16 ∨ C.ownerCycle.count = 17 := by
    rcases hp' with h | h | h | h <;> omega
  have hm : C.ownerCycle.count ≤ 18 := by omega
  obtain ⟨L, hsum, hcap, hpair, hpattern⟩ := DiskCovering.N27.Lower.Classification.SupportWordBounds.actual_word_constraints C D hp hdeep
  have hcounts := wordSupport_counts hm L
  have hvalid : Valid C.ownerCycle.count C.ownerCycle.count_pos L.increment := by
    constructor
    · change DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed C.ownerCycle.count D.size
        (used (wordSupport L)).card (repeated (wordSupport L)).card
      rw [hcounts.1, hcounts.2]
      rwa [← C.ownerCycle_count] at hpattern
    · intro _ i
      exact hpair i
  obtain ⟨f, hf⟩ := complete C.ownerCycle.count_pos hp' L.increment hsum hcap hvalid
  change ∀ i, ownerMap (wordSupport L f.shift) f.reverse
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
        wordSupport L (shellEdge f.shift f.reverse i) at hf
  let base := Residual.PhaseClosure.OwnerFrames.composeShift (C.supportCycleIndex D 0) L.reverse (wordSupport L f.shift)
  let reverse := Residual.PhaseClosure.OwnerFrames.composeReverse L.reverse f.reverse
  have hbind (i : Fin D.size) : Residual.PhaseClosure.OwnerFrames.owner base reverse
      (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i) =
        C.supportCycleIndex D (shellEdge f.shift f.reverse i) := by
    change Residual.PhaseClosure.OwnerFrames.owner
      (Residual.PhaseClosure.OwnerFrames.composeShift (C.supportCycleIndex D 0) L.reverse (wordSupport L f.shift))
      (Residual.PhaseClosure.OwnerFrames.composeReverse L.reverse f.reverse) _ = _
    rw [Residual.PhaseClosure.OwnerFrames.owner_composition hB]
    rw [← ownerMap_eq_owner hB (wordSupport L f.shift) f.reverse, hf]
    rw [← ownerMap_eq_owner hB (C.supportCycleIndex D 0) L.reverse]
    exact prefix_recovers_support hm L (shellEdge f.shift f.reverse i)
  refine ⟨f, base, reverse, Residual.PhaseClosure.OwnerFrames.frame_checked hB base reverse, hbind, ?_⟩
  intro i
  have hbind' (j : Fin D.size) :
      ownerEquiv hm base reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index j) =
          C.supportCycleIndex D (shellEdge f.shift f.reverse j) := by
    change ownerMap base reverse _ = _
    rw [ownerMap_eq_owner hB]
    exact hbind j
  have h := framed_oii C D f.shift f.reverse (ownerEquiv hm base reverse)
    (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index) hbind' i
  change (D.outsideFace (shellEdge f.shift f.reverse i)).val =
    {D.vertex (shellVertex f.shift f.reverse i),
      D.vertex (shellVertex f.shift f.reverse (finRotate D.size i)),
      C.ownerCycle.owner (ownerMap base reverse
        (sourceSupport C.ownerCycle.count D.size C.ownerCycle.count_pos f.index i))} at h
  simpa only [ownerMap_eq_owner hB] using h












end
end DiskCovering.N27.Lower.Classification.SupportWordCensus
