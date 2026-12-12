module

public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.Exact.Kernels.Schur
open Geometry.Basic (cross length)

open Energy.Schur.Exact.HermitianSchur

variable {n : ℕ}

/-- All atoms of one row use the same labelled real configuration. -/
structure Row (n : ℕ) where
  terms : Terms n
  upper : ℚ

abbrev scale (w : ℚ) (ts : Terms n) : Terms n := Energy.Schur.SharedSchurKernel.scale w ts

theorem eval_scale (z : Fin n → Point) (w : ℚ) (ts : Terms n) :
    eval z (scale w ts) = (w : ℝ)*eval z ts :=
  Energy.Schur.SharedSchurKernel.eval_scale w z ts

theorem eval_append (z : Fin n → Point) (a b : Terms n) :
    eval z (a ++ b) = eval z a + eval z b :=
  Energy.Schur.SharedSchurKernel.eval_append z a b

def encodeTerm {n : ℕ} : ℚ × Atom n → Rat × Nat × Nat × Nat
  | (q, .norm a) => (q, 0, a.val, 0)
  | (q, .rod a b) => (q, 1, a.val, b.val)
  | (q, .cross a b) => (q, 2, a.val, b.val)

def nativeCheck {n : ℕ} (ts : Terms n) : Bool :=
  DiskCovering.N26.Lower.NativeKernel.hermitianSchurCheck n (ts.map encodeTerm)

private theorem commonDen_encode {n : ℕ} (ts : Terms n) :
    DiskCovering.N26.Lower.NativeKernel.commonDen (ts.map encodeTerm) = Energy.Schur.Exact.HermitianSchur.commonDen ts := by
  induction ts with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨q, k⟩
    cases k <;> simp [encodeTerm, DiskCovering.N26.Lower.NativeKernel.commonDen, Energy.Schur.Exact.HermitianSchur.commonDen, ih]

private theorem buildTablesAux_encode {n : ℕ} (M : Nat) (ts : Terms n) (st : HTable × HTable) :
    DiskCovering.N26.Lower.NativeKernel.buildTablesAux M (ts.map encodeTerm) st =
      Energy.Schur.Exact.HermitianSchur.buildTablesAux M ts st := by
  induction ts generalizing st with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨q, k⟩
    cases k <;> exact ih _

private theorem hActiveCountAux_eq {n : ℕ} (A B : HTable) (k : Fin n) (r : Nat) (hr : r ≤ n) (acc : Nat) :
    DiskCovering.N26.Lower.NativeKernel.hActiveCountAux n A B k.val r acc =
      acc + (((List.finRange n).drop (n - r)).filter
        (Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k)).length := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.hActiveCountAux, hnil]
  | succ r ih =>
    have hlt : n - (r + 1) < (List.finRange n).length := by simp; omega
    have hdrop : (List.finRange n).drop (n - (r + 1)) =
        ⟨n - (r + 1), by omega⟩ :: (List.finRange n).drop (n - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp [show n - (r + 1) + 1 = n - r by omega]
    rw [DiskCovering.N26.Lower.NativeKernel.hActiveCountAux, hdrop, List.filter_cons, ih (by omega)]
    have hact : DiskCovering.N26.Lower.NativeKernel.hActive A B k.val (n - (r + 1)) =
        Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k ⟨n - (r + 1), by omega⟩ := rfl
    rw [hact]
    cases Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k ⟨n - (r + 1), by omega⟩
    · simp
    · simp; omega

private theorem checkZeroRowAux_eq {n : ℕ} (A B : HTable) (k : Fin n) (r : Nat) (hr : r ≤ n) :
    DiskCovering.N26.Lower.NativeKernel.checkZeroRowAux n A B k.val r =
      ((List.finRange n).drop (n - r)).all (fun j =>
        if k.val < j.val then hView A k j == 0 && hView B k j == 0 else true) := by
  induction r with
  | zero =>
    have hnil : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simp [DiskCovering.N26.Lower.NativeKernel.checkZeroRowAux, hnil]
  | succ r ih =>
    have hlt : n - (r + 1) < (List.finRange n).length := by simp; omega
    have hdrop : (List.finRange n).drop (n - (r + 1)) =
        ⟨n - (r + 1), by omega⟩ :: (List.finRange n).drop (n - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp [show n - (r + 1) + 1 = n - r by omega]
    rw [DiskCovering.N26.Lower.NativeKernel.checkZeroRowAux, hdrop, List.all_cons, ih (by omega)]
    rfl

private theorem elimStep_eq {n : ℕ} (k : Fin n) (A B : HTable) (p : Int) (cnt : Nat) :
    DiskCovering.N26.Lower.NativeKernel.elimStep n k.val A B p cnt =
      (hOfMatrix (elimA (hView A) (hView B) k p cnt), hOfMatrix (elimB (hView A) (hView B) k p)) := by
  unfold DiskCovering.N26.Lower.NativeKernel.elimStep hOfMatrix
  simp only []
  set act : Array Bool := Array.ofFn (n := n) fun j =>
    decide (k.val < j.val) && ((A.getD k.val #[]).getD j.val 0 != 0 || (B.getD k.val #[]).getD j.val 0 != 0)
  have hact_get (i : Fin n) : act[i.val]! = Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k i := by
    have hi : i.val < act.size := by simp [act, i.isLt]
    rw [getElem!_pos act i.val hi]
    simp [act, Energy.Schur.Exact.HermitianSchur.hActive, hView]
  apply Prod.ext
  · apply congrArg Array.ofFn
    funext i
    by_cases hik : i.val ≤ k.val
    · simp only [hik, ↓reduceIte]
      apply Array.ext
      · simp
      · intro m hm1 hm2
        simp only [Array.getElem_replicate, Array.getElem_ofFn, elimA, hik, true_or, ↓reduceIte]
    · simp only [hik, ↓reduceIte, hact_get i]
      by_cases hai : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k i = true
      · simp only [hai, ↓reduceIte]
        apply congrArg Array.ofFn
        funext j
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte, elimA, or_true]
        · simp only [hjk, ↓reduceIte, elimA, hik, or_self]
          by_cases hij : i = j
          · subst hij
            simp only [beq_self_eq_true, ↓reduceIte, hai, hView]
            rfl
          · have hneq : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, hij, hact_get j, hai, Bool.true_and]
            by_cases haj : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k j = true
            · simp only [haj, ↓reduceIte]
              split_ifs <;> rfl
            · simp only [haj, Bool.false_eq_true, ↓reduceIte]; rfl
      · have haif : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k i = false :=
          Bool.eq_false_iff.mpr hai
        simp only [haif, Bool.false_eq_true, ↓reduceIte]
        apply congrArg Array.ofFn
        funext j
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte, elimA, or_true]
        · simp only [hjk, ↓reduceIte, elimA, hik, or_self, haif, Bool.false_and, Bool.false_eq_true]
          by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> rfl
  · apply congrArg Array.ofFn
    funext i
    by_cases hik : i.val ≤ k.val
    · simp only [hik, ↓reduceIte]
      apply Array.ext
      · simp
      · intro m hm1 hm2
        simp only [Array.getElem_replicate, Array.getElem_ofFn, elimB, hik, true_or, ↓reduceIte]
    · simp only [hik, ↓reduceIte, hact_get i]
      by_cases hai : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k i = true
      · simp only [hai, ↓reduceIte]
        apply congrArg Array.ofFn
        funext j
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte, elimB, or_true]
        · simp only [hjk, ↓reduceIte, elimB, hik, or_self]
          by_cases hij : i = j
          · subst hij
            simp only [beq_self_eq_true, ↓reduceIte]
          · have hneq : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, hij, hact_get j, hai, Bool.true_and]
            by_cases haj : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k j = true
            · simp only [haj, ↓reduceIte]
              split_ifs <;> rfl
            · simp only [haj, Bool.false_eq_true, ↓reduceIte]; rfl
      · have haif : Energy.Schur.Exact.HermitianSchur.hActive (hView A) (hView B) k i = false :=
          Bool.eq_false_iff.mpr hai
        simp only [haif, Bool.false_eq_true, ↓reduceIte]
        apply congrArg Array.ofFn
        funext j
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte, elimB, or_true]
        · simp only [hjk, ↓reduceIte, elimB, hik, or_self, haif, Bool.false_and, Bool.false_eq_true]
          by_cases hij : i = j
          · subst hij; simp only [beq_self_eq_true, ↓reduceIte]
          · have hneq : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, hij]; rfl

private theorem runSchur_eq {n : ℕ} (k : Nat) (st : HTable × HTable) :
    DiskCovering.N26.Lower.NativeKernel.runSchur n k st = Energy.Schur.Exact.HermitianSchur.runSchur (n := n) k st := by
  unfold DiskCovering.N26.Lower.NativeKernel.runSchur Energy.Schur.Exact.HermitianSchur.runSchur
  simp only []
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    set kf : Fin n := ⟨k, hk⟩
    have hp : DiskCovering.N26.Lower.NativeKernel.hView st.1 k k = hView st.1 kf kf := rfl
    rw [hp]
    by_cases hp0 : (hView st.1 kf kf == 0) = true
    · simp only [hp0, ↓reduceIte]
      have hz := checkZeroRowAux_eq st.1 st.2 kf n (le_refl n)
      simp only [Nat.sub_self, List.drop_zero] at hz
      change (if DiskCovering.N26.Lower.NativeKernel.checkZeroRowAux n st.1 st.2 kf.val n = true then
        DiskCovering.N26.Lower.NativeKernel.runSchur n (k + 1) st else false) = _
      rw [hz]
      by_cases hzr : ((List.finRange n).all fun j =>
          if k < j.val then hView st.1 kf j == 0 && hView st.2 kf j == 0 else true) = true
      · change (if ((List.finRange n).all fun j =>
            if k < j.val then hView st.1 kf j == 0 && hView st.2 kf j == 0 else true) = true then
          DiskCovering.N26.Lower.NativeKernel.runSchur n (k + 1) st else false) = _
        simp only [hzr, ↓reduceIte]
        exact runSchur_eq (k + 1) st
      · change (if ((List.finRange n).all fun j =>
            if k < j.val then hView st.1 kf j == 0 && hView st.2 kf j == 0 else true) = true then
          DiskCovering.N26.Lower.NativeKernel.runSchur n (k + 1) st else false) = _
        simp only [Bool.eq_false_iff.mpr hzr, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hp0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < hView st.1 kf kf
      · simp only [hpos, ↓reduceIte]
        have hcnt := hActiveCountAux_eq st.1 st.2 kf n (le_refl n) 0
        simp only [Nat.sub_self, List.drop_zero, zero_add] at hcnt
        change DiskCovering.N26.Lower.NativeKernel.runSchur n (k + 1)
          (DiskCovering.N26.Lower.NativeKernel.elimStep n kf.val st.1 st.2 (hView st.1 kf kf)
            (DiskCovering.N26.Lower.NativeKernel.hActiveCountAux n st.1 st.2 kf.val n 0)) = _
        rw [hcnt, elimStep_eq kf st.1 st.2]
        exact runSchur_eq (k + 1) _
      · simp only [hpos, ↓reduceIte]
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
termination_by n - k

theorem nativeCheck_eq {n : ℕ} (ts : Terms n) :
    nativeCheck ts = Energy.Schur.Exact.HermitianSchur.check ts := by
  unfold nativeCheck DiskCovering.N26.Lower.NativeKernel.hermitianSchurCheck Energy.Schur.Exact.HermitianSchur.check
  simp only [commonDen_encode, buildTablesAux_encode, runSchur_eq]
  rfl

variable {m : ℕ}

def form (src : Fin m → Row n) : List (Fin m × ℕ) → Terms n
  | [] => []
  | (j,p)::tail => scale p (src j).terms ++ form src tail

def budget (src : Fin m → Row n) : List (Fin m × ℕ) → ℚ
  | [] => 0
  | (j,p)::tail => p*(src j).upper + budget src tail

def check (src : Fin m → Row n) (w : List (Fin m × ℕ)) : Bool :=
  Energy.Schur.Exact.HermitianSchur.check (form src w) && decide (budget src w < 0)

def checkFast (src : Fin m → Row n) (w : List (Fin m × ℕ)) : Bool :=
  nativeCheck (form src w) && decide (budget src w < 0)

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext n m src w
  simp only [check, checkFast, nativeCheck_eq]

theorem upper_of_rows (src : Fin m → Row n) (w : List (Fin m × ℕ)) (z : Fin n → Point)
    (valid : ∀ j, eval z (src j).terms ≤ ((src j).upper : ℝ)) :
    eval z (form src w) ≤ (budget src w : ℝ) := by
  induction w with
  | nil => simp [form, budget, eval]
  | cons hd tl ih =>
    obtain ⟨j,p⟩ := hd
    simp only [form, budget, eval_append, eval_scale, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (valid j) (Nat.cast_nonneg p)) ih

theorem sound (src : Fin m → Row n) (w : List (Fin m × ℕ)) (accepted : check src w = true)
    (z : Fin n → Point) (valid : ∀ j, eval z (src j).terms ≤ ((src j).upper : ℝ)) : False := by
  obtain ⟨psd,neg⟩ := Bool.and_eq_true_iff.mp accepted
  have hpos := Energy.Schur.Exact.HermitianSchur.check_sound (form src w) psd z
  have hneg : budget src w < 0 := of_decide_eq_true neg
  have hreal : (budget src w : ℝ) < 0 := by exact_mod_cast hneg
  exact (not_le_of_gt hreal) (hpos.trans (upper_of_rows src w z valid))

end DiskCovering.N26.Lower.Exact.Kernels.Schur
