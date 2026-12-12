module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Checker
public import DiskCovering.N24.Lower.NativeKernel
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.GetD

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)

def tuple (a b c d e : Anchor) : Index := ![a,b,c,d,e]

def sorted (v : Index) : Index := fun i =>
  ((List.ofFn v).mergeSort (fun a b => decide (a ≤ b))).getD i.val 0

private theorem sorted_perm : ∀ v : Index, (List.ofFn v).Perm (List.ofFn (sorted v)) := by
  intro v
  let L := (List.ofFn v).mergeSort (fun a b => decide (a ≤ b))
  have hh : L.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have len : L.length=5 := hh.length_eq.trans (by simp)
  have heq : List.ofFn (sorted v)=L := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro n h₁ h₂
      rw [List.getElem_ofFn]
      change L.getD n 0 = L[n]
      exact List.getD_eq_getElem L 0 h₂
  rw [heq]
  exact hh.symm

theorem sorted_order (v : Index) :
    sorted v 0 ≤ sorted v 1 ∧ sorted v 1 ≤ sorted v 2 ∧
    sorted v 2 ≤ sorted v 3 ∧ sorted v 3 ≤ sorted v 4 := by
  let L := (List.ofFn v).mergeSort (fun a b => decide (a≤b))
  have len : L.length=5 := (List.mergeSort_perm _ _).length_eq.trans (by simp)
  have hL : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have inc (a b : Fin 5) (hab : a<b) : sorted v a ≤ sorted v b := by
    have ha : a.val<L.length := by omega
    have hb : b.val<L.length := by omega
    change L.getD a.val 0 ≤ L.getD b.val 0
    simpa [List.getD_eq_getElem?_getD,ha,hb] using (List.pairwise_iff_getElem.mp hL _ _ ha hb hab)
  exact ⟨inc 0 1 (by decide),inc 1 2 (by decide),inc 2 3 (by decide),inc 3 4 (by decide)⟩

theorem trig_sorted (s : Source) (v : Index) (p : Phase) : trigAt s (sorted v) p=trigAt s v p := by
  have h (mask : Nat) : multiplicity (sorted v) mask=multiplicity v mask := by
    unfold multiplicity
    exact ((sorted_perm v).filter _).length_eq.symm
  simp [trigAt,h]

theorem check_sorted (s : Source) (v : Index) : check s (sorted v)=check s v := by
  have htrig : trigAt s (sorted v) = trigAt s v := funext (trig_sorted s v)
  have hmode : modeValues s (sorted v) = modeValues s v := by
    simp only [modeValues, htrig]
  have hscalar : scalarTable s (sorted v) = scalarTable s v := by
    simp only [scalarTable, htrig]
  simp only [check, checkCached, hmode, hscalar]

def row (s : Source) (i : Anchor) : Bool :=
  let bins := prepareCells s
  (List.finRange 15).all fun j => decide (i>j) || (List.finRange 15).all fun k => decide (j>k) ||
    (List.finRange 15).all fun l => decide (k>l) || (List.finRange 15).all fun m =>
      decide (l>m) || checkCached s bins (tuple i j k l m)

theorem row_sound (s : Source) (i : Anchor) (ok : row s i=true)
    (j k l m : Anchor) (h₁ : i≤j) (h₂ : j≤k) (h₃ : k≤l) (h₄ : l≤m) :
    check s (tuple i j k l m)=true := by
  have hz : ∀ j : Anchor, j ∈ List.finRange 15 := fun j => List.mem_finRange j
  unfold row at ok
  have b := List.all_eq_true.mp ok j (hz j)
  simp only [decide_eq_false (not_lt_of_ge h₁),Bool.false_or] at b
  have c := List.all_eq_true.mp b k (hz k)
  simp only [decide_eq_false (not_lt_of_ge h₂),Bool.false_or] at c
  have d := List.all_eq_true.mp c l (hz l)
  simp only [decide_eq_false (not_lt_of_ge h₃),Bool.false_or] at d
  have e := List.all_eq_true.mp d m (hz m)
  simpa [not_lt_of_ge h₄,check] using e

theorem all_of_rows {s : Source} (hs : ∀ i, row s i=true) (v : Index) : check s v=true := by
  have h := sorted_order v
  have e := row_sound s _ (hs _) _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have heq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4) = sorted v := by
    funext i
    fin_cases i <;> rfl
  rwa [heq,check_sorted] at e

def packPhase (p : Phase) : Nat × Nat × Nat := (p.amplitude, p.positive, p.negative)
def packRounded (r : Rounded) : Int × Int × Int := (r.cosine, r.sine, r.error)

def packHessian (s : Source) : Array ((Nat × Nat × Nat) × (Int × Int × Int)) :=
  s.hessian.map fun m => (packPhase m.phase, packRounded m.value)

def packScalar (s : Source) : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)) :=
  s.scalar.map fun m => (packPhase m.phase, m.rods.map packRounded)

private theorem finRange_drop_self (n : Nat) : (List.finRange n).drop n = [] :=
  List.drop_eq_nil_of_le (by simp)

private theorem finRange_drop_succ {n r : Nat} (hr : r + 1 ≤ n) :
    (List.finRange n).drop (n - (r + 1)) =
      ⟨n - (r + 1), by omega⟩ :: (List.finRange n).drop (n - r) := by
  have hlt : n - (r + 1) < (List.finRange n).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt]
  congr 1
  · simp [List.getElem_finRange]
  · congr 1; omega

private theorem hActiveCountAux_eq {n : Nat} (A B : Array (Array Int)) (k : Fin n) :
    ∀ r (_hr : r ≤ n) (acc : Nat),
      DiskCovering.N24.Lower.NativeKernel.hActiveCountAux n A B k.val r acc =
        acc + (((List.finRange n).drop (n - r)).filter
          (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView A) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView B) k)).length
  | 0, _, acc => by simp [DiskCovering.N24.Lower.NativeKernel.hActiveCountAux, finRange_drop_self]
  | r + 1, hr, acc => by
      rw [DiskCovering.N24.Lower.NativeKernel.hActiveCountAux, hActiveCountAux_eq A B k r (by omega),
        finRange_drop_succ hr, List.filter_cons]
      have hact : DiskCovering.N24.Lower.NativeKernel.hActive A B k.val (n - (r + 1)) =
          DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView A) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView B)
            k ⟨n - (r + 1), by omega⟩ := rfl
      rw [hact]
      cases DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView A) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView B)
          k ⟨n - (r + 1), by omega⟩
      · simp
      · simp; omega

private theorem checkZeroRowAux_eq {n : Nat} (A B : Array (Array Int)) (k : Fin n) :
    ∀ r (_hr : r ≤ n),
      DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux n A B k.val r =
        ((List.finRange n).drop (n - r)).all (fun j =>
          if k.val < j.val then
            DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) A k j == 0 &&
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) B k j == 0
          else true)
  | 0, _ => by simp [DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux, finRange_drop_self]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux, checkZeroRowAux_eq A B k r (by omega),
        finRange_drop_succ hr, List.all_cons]
      rfl

private theorem elimA_eq {n : Nat} (A B : Array (Array Int)) (k : Fin n) (p : Int) (cnt : Nat)
    (i j : Fin n) :
    DiskCovering.N24.Lower.NativeKernel.elimA A B k.val p cnt i.val j.val =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView A) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView B)
        k p cnt i j := by
  unfold DiskCovering.N24.Lower.NativeKernel.elimA DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
  by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
  · have hb : (i.val ≤ k.val || j.val ≤ k.val) = true := by
      rcases h0 with h | h <;> simp [h]
    simp only [h0, hb, ↓reduceIte]
  · have hb : (i.val ≤ k.val || j.val ≤ k.val) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp h0
    simp only [h0, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    · have hne : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      simp only [hij, hne, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem elimB_eq {n : Nat} (A B : Array (Array Int)) (k : Fin n) (p : Int)
    (i j : Fin n) :
    DiskCovering.N24.Lower.NativeKernel.elimB A B k.val p i.val j.val =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView A) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView B)
        k p i j := by
  unfold DiskCovering.N24.Lower.NativeKernel.elimB DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
  by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
  · have hb : (i.val ≤ k.val || j.val ≤ k.val) = true := by
      rcases h0 with h | h <;> simp [h]
    simp only [h0, hb, ↓reduceIte]
  · have hb : (i.val ≤ k.val || j.val ≤ k.val) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp h0
    simp only [h0, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte]
    · have hne : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      simp only [hij, hne, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem runSchur_eq {n : Nat} :
    ∀ (m k : Nat) (_hm : n - k = m) (st : Array (Array Int) × Array (Array Int)),
      DiskCovering.N24.Lower.NativeKernel.runSchur n k st = DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur (n := n) k st
  | 0, k, hm, st => by
      have hge : ¬(k < n) := by omega
      rw [DiskCovering.N24.Lower.NativeKernel.runSchur, DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur]
      simp [hge]
  | m + 1, k, hm, st => by
      have hk : k < n := by omega
      have hnext : n - (k + 1) = m := by omega
      rw [DiskCovering.N24.Lower.NativeKernel.runSchur, DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur]
      simp only [hk, ↓reduceIte, ↓reduceDIte]
      change (if DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩ == 0 then
          if DiskCovering.N24.Lower.NativeKernel.checkZeroRow n st.1 st.2 k then
            DiskCovering.N24.Lower.NativeKernel.runSchur n (k + 1) st else false
        else if 0 < DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩ then
          let cnt := DiskCovering.N24.Lower.NativeKernel.hActiveCount n st.1 st.2 k
          let A' := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
            DiskCovering.N24.Lower.NativeKernel.elimA st.1 st.2 k (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩) cnt i.val j.val
          let B' := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
            DiskCovering.N24.Lower.NativeKernel.elimB st.1 st.2 k (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩) i.val j.val
          DiskCovering.N24.Lower.NativeKernel.runSchur n (k + 1) (A', B')
        else false) = _
      cases hp0 : (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩ == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hpos : 0 < DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩
        · simp only [hpos, ↓reduceIte]
          have hcnt : DiskCovering.N24.Lower.NativeKernel.hActiveCount n st.1 st.2 k =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) ⟨k, hk⟩ := by
            simpa only [DiskCovering.N24.Lower.NativeKernel.hActiveCount, DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount,
              Nat.sub_self, List.drop_zero, zero_add] using
              hActiveCountAux_eq st.1 st.2 ⟨k, hk⟩ n (le_refl n) 0
          have hA : (Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
              DiskCovering.N24.Lower.NativeKernel.elimA st.1 st.2 k (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩)
                (DiskCovering.N24.Lower.NativeKernel.hActiveCount n st.1 st.2 k) i.val j.val) =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) ⟨k, hk⟩
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) ⟨k, hk⟩)) := by
            rw [hcnt, DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix]
            congr 1; funext i; congr 1; funext j
            exact elimA_eq st.1 st.2 ⟨k, hk⟩ _ _ i j
          have hB : (Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
              DiskCovering.N24.Lower.NativeKernel.elimB st.1 st.2 k (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩)
                i.val j.val) =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1) (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) ⟨k, hk⟩
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ ⟨k, hk⟩)) := by
            rw [DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix]
            congr 1; funext i; congr 1; funext j
            exact elimB_eq st.1 st.2 ⟨k, hk⟩ _ i j
          rw [hA, hB]
          exact runSchur_eq m (k + 1) hnext _
        · simp only [hpos, ↓reduceIte]
      · simp only [↓reduceIte]
        have hz : DiskCovering.N24.Lower.NativeKernel.checkZeroRow n st.1 st.2 k =
            (List.finRange n).all (fun j =>
              if k < j.val then
                DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.1 ⟨k, hk⟩ j == 0 &&
                  DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) st.2 ⟨k, hk⟩ j == 0
              else true) := by
          simpa only [DiskCovering.N24.Lower.NativeKernel.checkZeroRow, Nat.sub_self, List.drop_zero] using
            checkZeroRowAux_eq st.1 st.2 ⟨k, hk⟩ n (le_refl n)
        rw [hz]
        split_ifs
        · exact runSchur_eq m (k + 1) hnext st
        · rfl

private theorem checkSymGoJ_eq {n : Nat} (M : Array (Array Int)) (i : Fin n) :
    ∀ s (_hs : s ≤ n),
      DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux.goJ n M i.val s =
        ((List.finRange n).drop (n - s)).all (fun j =>
          DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) M i j == DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) M j i)
  | 0, _ => by simp [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux.goJ, finRange_drop_self]
  | s + 1, hs => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux.goJ, checkSymGoJ_eq M i s (by omega),
        finRange_drop_succ hs, List.all_cons]
      rfl

private theorem checkSymmetricAux_eq {n : Nat} (M : Array (Array Int)) :
    ∀ r (_hr : r ≤ n),
      DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux n M r =
        ((List.finRange n).drop (n - r)).all (fun i =>
          (List.finRange n).all (fun j =>
            DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) M i j == DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (n := n) M j i))
  | 0, _ => by simp [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux, finRange_drop_self]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux, checkSymmetricAux_eq M r (by omega),
        finRange_drop_succ hr, List.all_cons]
      congr 1
      simpa only [Nat.sub_self, List.drop_zero] using
        checkSymGoJ_eq M ⟨n - (r + 1), by omega⟩ n (le_refl n)

private theorem trigScale_eq : DiskCovering.N24.Lower.NativeKernel.trigScale = trigScale := by
  norm_num [DiskCovering.N24.Lower.NativeKernel.trigScale, trigScale]

private theorem safety_eq : DiskCovering.N24.Lower.NativeKernel.safety = safety := by
  norm_num [DiskCovering.N24.Lower.NativeKernel.safety, safety]

private theorem rodLimit_eq : DiskCovering.N24.Lower.NativeKernel.rodLimit = rodLimit := by
  norm_num [DiskCovering.N24.Lower.NativeKernel.rodLimit, rodLimit]

private theorem hView_hOfMatrix_eq {n : Nat} (M : Fin n → Fin n → Int) (i j : Fin n) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.hView (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix M) i j = M i j := by
  simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView, DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix, Array.getD, i.isLt, j.isLt]

private theorem hOfMatrix_sub_diag_eq (A : Array (Array Int)) (margin : Int) :
    let a : Matrix (Fin 14) (Fin 14) Int := atEntry A
    let Mmat : Matrix (Fin 14) (Fin 14) Int := a - Matrix.diagonal fun _ => margin
    (Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
      if i.val == j.val then DiskCovering.N24.Lower.NativeKernel.hView A i.val j.val - margin
      else DiskCovering.N24.Lower.NativeKernel.hView A i.val j.val) =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat := by
  intro a Mmat
  unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
  apply congrArg Array.ofFn; funext i
  apply congrArg Array.ofFn; funext j
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp only [Mmat]
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    rfl
  · have hne : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Mmat]
    rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
    rfl

private theorem checkPositive14_eq (A : Array (Array Int)) (margin : Int) :
    DiskCovering.N24.Lower.NativeKernel.checkPositive14 A margin =
      DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positiveCheck (atEntry A) margin := by
  let a : Matrix (Fin 14) (Fin 14) Int := atEntry A
  let Mmat : Matrix (Fin 14) (Fin 14) Int := a - Matrix.diagonal fun _ => margin
  have hM := hOfMatrix_sub_diag_eq A margin
  have hsymIff : DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux 14 (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat) 14 = true ↔
      ∀ i j : Fin 14, Mmat i j = Mmat j i := by
    rw [checkSymmetricAux_eq _ 14 (le_refl 14)]
    simp only [Nat.sub_self, List.drop_zero, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq]
    constructor <;> intro h i j
    · have := h i j; rwa [hView_hOfMatrix_eq (M := Mmat), hView_hOfMatrix_eq (M := Mmat)] at this
    · rw [hView_hOfMatrix_eq (M := Mmat), hView_hOfMatrix_eq (M := Mmat)]; exact h i j
  have hschur : DiskCovering.N24.Lower.NativeKernel.runSchur 14 0
      (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat, DiskCovering.N24.Lower.NativeKernel.zeroMat 14) =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur (n := 14) 0
        (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat, DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero 14) :=
    runSchur_eq 14 0 rfl (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat, DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero 14)
  by_cases hm : 0 < margin
  · simp only [DiskCovering.N24.Lower.NativeKernel.checkPositive14, DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positiveCheck,
      DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt, hm, decide_true, Bool.true_and, ↓reduceIte]
    rw [hM, hschur]
    apply congrArg (fun b => b && DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur (n := 14) 0
      (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix Mmat, DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero 14))
    apply Bool.eq_iff_iff.mpr
    rw [hsymIff, decide_eq_true_eq]
    exact Iff.rfl
  · simp only [DiskCovering.N24.Lower.NativeKernel.checkPositive14, DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positiveCheck,
      hm, decide_false, Bool.false_and, ↓reduceIte]

private theorem mult5_eq (a b c d e : Anchor) (mask : Nat) :
    DiskCovering.N24.Lower.NativeKernel.mult5 a.val b.val c.val d.val e.val mask =
      multiplicity (tuple a b c d e) mask := by
  unfold DiskCovering.N24.Lower.NativeKernel.mult5 multiplicity tuple
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  cases ha : mask.testBit a.val <;> cases hb : mask.testBit b.val <;> cases hc : mask.testBit c.val <;>
    cases hd : mask.testBit d.val <;> cases he : mask.testBit e.val <;> simp [ha, hb, hc, hd, he]

private theorem trigAt5_eq (s : Source) (a b c d e : Anchor) (p : Phase) :
    DiskCovering.N24.Lower.NativeKernel.trigAt5 s.trig a.val b.val c.val d.val e.val (packPhase p) =
      trigAt s (tuple a b c d e) p := by
  simp only [DiskCovering.N24.Lower.NativeKernel.trigAt5, trigAt, packPhase, mult5_eq]

private theorem evalModeValues_eq (s : Source) (a b c d e : Anchor) :
    DiskCovering.N24.Lower.NativeKernel.evalModeValues s.trig (packHessian s) a.val b.val c.val d.val e.val =
      modeValues s (tuple a b c d e) := by
  unfold DiskCovering.N24.Lower.NativeKernel.evalModeValues packHessian modeValues
  rw [Array.map_map]
  congr 1
  funext m
  simp only [Function.comp_apply, trigAt5_eq, packRounded, DiskCovering.N24.Lower.NativeKernel.roundedLow, Rounded.low,
    trigScale_eq]

private theorem sumRodTerms_eq (eval : Array (Array (Int × Int × Int) × (Int × Int))) (e : Nat) :
    ∀ r (_hr : r ≤ eval.size) (acc : Int),
      DiskCovering.N24.Lower.NativeKernel.sumRodTerms eval e r acc =
        acc + ((eval.toList.drop (eval.size - r)).map fun p =>
          DiskCovering.N24.Lower.NativeKernel.roundedHigh (p.1.getD e (0, 0, 0)) p.2).sum
  | 0, _, acc => by
      simp only [DiskCovering.N24.Lower.NativeKernel.sumRodTerms, Nat.sub_zero,
        List.drop_eq_nil_of_le (by simp : eval.toList.length ≤ eval.size), List.map_nil,
        List.sum_nil, add_zero]
  | r + 1, hr, acc => by
      have hlt : eval.size - (r + 1) < eval.size := by omega
      have hdrop : eval.toList.drop (eval.size - (r + 1)) =
          eval[eval.size - (r + 1)] :: eval.toList.drop (eval.size - r) := by
        have hlen : eval.size - (r + 1) < eval.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hlen]
        congr 1
        congr 1; omega
      rw [DiskCovering.N24.Lower.NativeKernel.sumRodTerms, sumRodTerms_eq eval e r (by omega), hdrop,
        List.map_cons, List.sum_cons]
      have hget : eval.getD (eval.size - (r + 1)) (#[], (0, 0)) = eval[eval.size - (r + 1)] := by
        simp [Array.getD, hlt]
      rw [hget]
      omega

private theorem getD_map_packRounded (rods : Array Rounded) (e : Nat) :
    (rods.map packRounded).getD e (0, 0, 0) = packRounded (rods.getD e ⟨0, 0, 0⟩) := by
  by_cases h : e < rods.size
  · simp [Array.getD, h]
  · simp [Array.getD, h, packRounded]

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD, i.isLt]

private theorem scalarTable_getD (s : Source) (β : Index) (rod : Rod) :
    (scalarTable s β).getD rod.val 0 =
      ((s.scalar.map fun m => (m, trigAt s β m.phase)).toList.map fun p =>
        (p.1.rods.getD rod.val ⟨0, 0, 0⟩).high p.2).sum := by
  unfold scalarTable
  exact getD_ofFn _ rod 0

private theorem evalScalar_eq (s : Source) (a b c d e : Anchor) :
    ((packScalar s).map fun m =>
      (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 s.trig a.val b.val c.val d.val e.val m.1)) =
      s.scalar.map fun m => (m.rods.map packRounded, trigAt s (tuple a b c d e) m.phase) := by
  unfold packScalar
  rw [Array.map_map]
  apply congrArg (fun f => Array.map f s.scalar)
  funext m
  simp only [Function.comp_apply, trigAt5_eq]

private theorem sumRodTerms_scalar (s : Source) (a b c d e : Anchor) (rod : Rod) :
    let evalN := (packScalar s).map fun m =>
      (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 s.trig a.val b.val c.val d.val e.val m.1)
    DiskCovering.N24.Lower.NativeKernel.sumRodTerms evalN rod.val evalN.size 0 =
      (scalarTable s (tuple a b c d e)).getD rod.val 0 := by
  intro evalN
  rw [sumRodTerms_eq evalN rod.val evalN.size (le_refl _) 0, zero_add, Nat.sub_self, List.drop_zero,
    scalarTable_getD]
  apply congrArg List.sum
  have heval : evalN = s.scalar.map fun m =>
      (m.rods.map packRounded, trigAt s (tuple a b c d e) m.phase) := evalScalar_eq s a b c d e
  rw [heval, Array.toList_map, Array.toList_map, List.map_map, List.map_map]
  apply congrArg (fun f => List.map f s.scalar.toList)
  funext m
  simp only [Function.comp_apply, getD_map_packRounded, packRounded,
    DiskCovering.N24.Lower.NativeKernel.roundedHigh, Rounded.high, trigScale_eq]

private theorem checkRodsAux_eq (s : Source) (a b c d e : Anchor) :
    let evalN := (packScalar s).map fun m =>
      (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 s.trig a.val b.val c.val d.val e.val m.1)
    ∀ r (_hr : r ≤ 90),
      DiskCovering.N24.Lower.NativeKernel.checkRodsAux evalN r =
        ((List.finRange 90).drop (90 - r)).all (fun rod : Rod =>
          decide ((scalarTable s (tuple a b c d e)).getD rod.val 0 ≤ rodLimit)) := by
  intro evalN r hr
  induction r with
  | zero => simp only [DiskCovering.N24.Lower.NativeKernel.checkRodsAux, Nat.sub_zero, finRange_drop_self, List.all_nil]
  | succ r ih =>
      rw [DiskCovering.N24.Lower.NativeKernel.checkRodsAux, ih (by omega), finRange_drop_succ hr, List.all_cons]
      let rod : Rod := ⟨90 - (r + 1), by omega⟩
      have hsum := sumRodTerms_scalar s a b c d e rod
      have hhead : decide (DiskCovering.N24.Lower.NativeKernel.sumRodTerms evalN (90 - (r + 1)) evalN.size 0 ≤ DiskCovering.N24.Lower.NativeKernel.rodLimit) =
          decide ((scalarTable s (tuple a b c d e)).getD rod.val 0 ≤ rodLimit) := by
        rw [rodLimit_eq]
        exact congrArg (fun x => decide (x ≤ rodLimit)) hsum
      rw [hhead]

private theorem checkTuple5_eq (s : Source) (cells : Cells) (a b c d e : Anchor) :
    DiskCovering.N24.Lower.NativeKernel.checkTuple5 s.trig (packHessian s) (packScalar s) cells
      a.val b.val c.val d.val e.val = checkCached s cells (tuple a b c d e) := by
  unfold DiskCovering.N24.Lower.NativeKernel.checkTuple5 checkCached
  dsimp only
  have hA : DiskCovering.N24.Lower.NativeKernel.evalMatrixTable cells
      (DiskCovering.N24.Lower.NativeKernel.evalModeValues s.trig (packHessian s) a.val b.val c.val d.val e.val) =
      matrixTable cells (modeValues s (tuple a b c d e)) := by
    rw [evalModeValues_eq]; rfl
  rw [hA, safety_eq, checkPositive14_eq]
  have hrodIff : DiskCovering.N24.Lower.NativeKernel.checkRodsAux
      ((packScalar s).map fun m => (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 s.trig a.val b.val c.val d.val e.val m.1)) 90 = true ↔
      ∀ rod : Rod, (scalarTable s (tuple a b c d e)).getD rod.val 0 ≤ rodLimit := by
    rw [checkRodsAux_eq s a b c d e 90 (le_refl 90)]
    simp only [Nat.sub_self, List.drop_zero, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq]
  cases DiskCovering.Energy.Schur.TwoCurrentParallelKernel.positiveCheck
      (atEntry (matrixTable cells (modeValues s (tuple a b c d e)))) safety
  · rfl
  · simp only [↓reduceIte, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [hrodIff, decide_eq_true_eq]

private theorem checkRowLoopM_eq (s : Source) (cells : Cells) (a b c d : Anchor) :
    ∀ r (_hr : r ≤ 15),
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopM s.trig (packHessian s) (packScalar s) cells
        a.val b.val c.val d.val r =
        ((List.finRange 15).drop (15 - r)).all (fun m : Anchor =>
          decide (d > m) || checkCached s cells (tuple a b c d m))
  | 0, _ => by simp only [DiskCovering.N24.Lower.NativeKernel.checkRowLoopM, Nat.sub_zero, finRange_drop_self, List.all_nil]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkRowLoopM, checkRowLoopM_eq s cells a b c d r (by omega),
        finRange_drop_succ hr, List.all_cons]
      have h5 := checkTuple5_eq s cells a b c d ⟨15 - (r + 1), by omega⟩
      have hgt : decide (d.val > 15 - (r + 1)) = decide (d > (⟨15 - (r + 1), by omega⟩ : Anchor)) := rfl
      rw [h5, hgt]

private theorem checkRowLoopL_eq (s : Source) (cells : Cells) (a b c : Anchor) :
    ∀ r (_hr : r ≤ 15),
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopL s.trig (packHessian s) (packScalar s) cells
        a.val b.val c.val r =
        ((List.finRange 15).drop (15 - r)).all (fun l : Anchor =>
          decide (c > l) || (List.finRange 15).all fun m : Anchor =>
            decide (l > m) || checkCached s cells (tuple a b c l m))
  | 0, _ => by simp only [DiskCovering.N24.Lower.NativeKernel.checkRowLoopL, Nat.sub_zero, finRange_drop_self, List.all_nil]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkRowLoopL, checkRowLoopL_eq s cells a b c r (by omega),
        finRange_drop_succ hr, List.all_cons]
      have hM := checkRowLoopM_eq s cells a b c ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15)
      simp only [Nat.sub_self, List.drop_zero] at hM
      have hgt : decide (c.val > 15 - (r + 1)) = decide (c > (⟨15 - (r + 1), by omega⟩ : Anchor)) := rfl
      rw [hM, hgt]

private theorem checkRowLoopK_eq (s : Source) (cells : Cells) (a b : Anchor) :
    ∀ r (_hr : r ≤ 15),
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopK s.trig (packHessian s) (packScalar s) cells
        a.val b.val r =
        ((List.finRange 15).drop (15 - r)).all (fun k : Anchor =>
          decide (b > k) || (List.finRange 15).all fun l : Anchor =>
            decide (k > l) || (List.finRange 15).all fun m : Anchor =>
              decide (l > m) || checkCached s cells (tuple a b k l m))
  | 0, _ => by simp only [DiskCovering.N24.Lower.NativeKernel.checkRowLoopK, Nat.sub_zero, finRange_drop_self, List.all_nil]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkRowLoopK, checkRowLoopK_eq s cells a b r (by omega),
        finRange_drop_succ hr, List.all_cons]
      have hL := checkRowLoopL_eq s cells a b ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15)
      simp only [Nat.sub_self, List.drop_zero] at hL
      have hgt : decide (b.val > 15 - (r + 1)) = decide (b > (⟨15 - (r + 1), by omega⟩ : Anchor)) := rfl
      rw [hL, hgt]

private theorem checkRowLoopJ_eq (s : Source) (cells : Cells) (a : Anchor) :
    ∀ r (_hr : r ≤ 15),
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ s.trig (packHessian s) (packScalar s) cells a.val r =
        ((List.finRange 15).drop (15 - r)).all (fun j : Anchor =>
          decide (a > j) || (List.finRange 15).all fun k : Anchor =>
            decide (j > k) || (List.finRange 15).all fun l : Anchor =>
              decide (k > l) || (List.finRange 15).all fun m : Anchor =>
                decide (l > m) || checkCached s cells (tuple a j k l m))
  | 0, _ => by simp only [DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ, Nat.sub_zero, finRange_drop_self, List.all_nil]
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ, checkRowLoopJ_eq s cells a r (by omega),
        finRange_drop_succ hr, List.all_cons]
      have hK := checkRowLoopK_eq s cells a ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15)
      simp only [Nat.sub_self, List.drop_zero] at hK
      have hgt : decide (a.val > 15 - (r + 1)) = decide (a > (⟨15 - (r + 1), by omega⟩ : Anchor)) := rfl
      rw [hK, hgt]

theorem bernsteinRowNative_eq_row (s : Source) (i : Anchor) :
    DiskCovering.N24.Lower.NativeKernel.bernsteinRowNative s.trig (packHessian s) (packScalar s) (prepareCells s) i.val =
      row s i := by
  unfold DiskCovering.N24.Lower.NativeKernel.bernsteinRowNative row
  have hJ := checkRowLoopJ_eq s (prepareCells s) i 15 (le_refl 15)
  simpa only [Nat.sub_self, List.drop_zero] using hJ

/-! ### Soundness bridge from `bernsteinAllFast` (unboxed `Int64` + real symmetric Schur) -/

private theorem inAbsBound_spec {x b : Int} (h : DiskCovering.N24.Lower.NativeKernel.inAbsBound x b = true) :
    -b ≤ x ∧ x ≤ b := by
  simpa [DiskCovering.N24.Lower.NativeKernel.inAbsBound] using h

private theorem int64_toInt_ofInt_eq {x : Int}
    (hlo : -(9223372036854775808 : Int) ≤ x) (hhi : x < 9223372036854775808) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by change -(18446744073709551616 / 2 : Int) ≤ x; omega)
    (by change x < (18446744073709551616 + 1) / 2; omega)

private theorem int64_mul_toInt {a b : Int64}
    (hlo : -(9223372036854775808 : Int) ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 9223372036854775808) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_add_toInt {a b : Int64}
    (hlo : -(9223372036854775808 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 9223372036854775808) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_sub_toInt {a b : Int64}
    (hlo : -(9223372036854775808 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 9223372036854775808) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem trigScale64_toInt : DiskCovering.N24.Lower.NativeKernel.trigScale64.toInt = DiskCovering.N24.Lower.NativeKernel.trigScale := by
  unfold DiskCovering.N24.Lower.NativeKernel.trigScale64 DiskCovering.N24.Lower.NativeKernel.trigScale
  exact int64_toInt_ofInt_eq (by omega) (by omega)

private theorem int64_toUInt64_toNat (x : Int64) :
    (x.toUInt64.toNat : Int) = x.toInt + if x < 0 then DiskCovering.N24.Lower.NativeKernel.i64Pow64 else 0 := by
  have hlt : x < 0 ↔ x.toInt < 0 := by rw [Int64.lt_iff_toInt_lt]; rfl
  have hbv : x.toInt = x.toBitVec.toInt := rfl
  have hnat : x.toUInt64.toNat = x.toBitVec.toNat := rfl
  have hltPow : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [hbv, BitVec.toInt_eq_toNat_cond] at hlt ⊢
  rw [hnat]
  by_cases hneg : 2 * x.toBitVec.toNat < 2 ^ 64
  · have hnx : ¬(x < 0) := by
      intro hx; have := hlt.mp hx; simp only [hneg, ↓reduceIte] at this; omega
    simp only [hneg, hnx, ↓reduceIte, add_zero]
  · have hx : x < 0 := by
      apply hlt.mpr; simp only [hneg, ↓reduceIte]; omega
    simp only [hneg, hx, ↓reduceIte, DiskCovering.N24.Lower.NativeKernel.i64Pow64]
    omega

private theorem addI64ToI128_eq (hi : Int) (lo : UInt64) (x : Int64) :
    let res := DiskCovering.N24.Lower.NativeKernel.addI64ToI128 hi lo x
    DiskCovering.N24.Lower.NativeKernel.i128ToInt res.1 res.2 = DiskCovering.N24.Lower.NativeKernel.i128ToInt hi lo + x.toInt := by
  dsimp only [DiskCovering.N24.Lower.NativeKernel.addI64ToI128, DiskCovering.N24.Lower.NativeKernel.i128ToInt]
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hxlo : x.toUInt64.toNat < 2 ^ 64 := x.toUInt64.toBitVec.isLt
  have hadd : (lo + x.toUInt64).toNat = (lo.toNat + x.toUInt64.toNat) % 2 ^ 64 :=
    UInt64.toNat_add lo x.toUInt64
  have hlt : (lo + x.toUInt64) < lo ↔ (lo + x.toUInt64).toNat < lo.toNat := UInt64.lt_iff_toNat_lt
  have hx := int64_toUInt64_toNat x
  have hpow : (DiskCovering.N24.Lower.NativeKernel.i64Pow64 : Int) = 18446744073709551616 := rfl
  have hpow2 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [hpow2] at hlo hxlo hadd
  rw [hpow] at hx ⊢
  simp only [Int.ofNat_eq_natCast]
  by_cases hc : lo + x.toUInt64 < lo
  · have hwrap : lo.toNat + x.toUInt64.toNat ≥ 18446744073709551616 := by
      have := hlt.mp hc; rw [hadd] at this; omega
    have hmod : (lo + x.toUInt64).toNat = lo.toNat + x.toUInt64.toNat - 18446744073709551616 := by
      rw [hadd]; omega
    simp only [hc, ↓reduceIte, hmod]
    split_ifs at hx ⊢ <;> linarith [show ((lo.toNat + x.toUInt64.toNat - 18446744073709551616 : Nat) : Int) =
      (lo.toNat : Int) + (x.toUInt64.toNat : Int) - 18446744073709551616 by omega]
  · have hnowrap : lo.toNat + x.toUInt64.toNat < 18446744073709551616 := by
      have hge : ¬((lo + x.toUInt64).toNat < lo.toNat) := fun h => hc (hlt.mpr h)
      rw [hadd] at hge; omega
    have hmod : (lo + x.toUInt64).toNat = lo.toNat + x.toUInt64.toNat := by
      rw [hadd]; omega
    simp only [hc, ↓reduceIte, hmod]
    split_ifs at hx ⊢ <;> linarith [show ((lo.toNat + x.toUInt64.toNat : Nat) : Int) =
      (lo.toNat : Int) + (x.toUInt64.toNat : Int) by omega]

private theorem mul_abs_bound {x y bx by_ : Int}
    (hx : -bx ≤ x ∧ x ≤ bx) (hy : -by_ ≤ y ∧ y ≤ by_) :
    -(bx * by_) ≤ x * y ∧ x * y ≤ bx * by_ := by
  constructor <;> nlinarith

private theorem roundedLow64_eq {c s e cs1 cs2 : Int}
    (hc : -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ c ∧ c ≤ DiskCovering.N24.Lower.NativeKernel.hessBound)
    (hs : -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ s ∧ s ≤ DiskCovering.N24.Lower.NativeKernel.hessBound)
    (he : -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ e ∧ e ≤ DiskCovering.N24.Lower.NativeKernel.hessBound)
    (h1 : -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs1 ∧ cs1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (h2 : -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs2 ∧ cs2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound) :
    (DiskCovering.N24.Lower.NativeKernel.roundedLow64 (Int64.ofInt c) (Int64.ofInt s) (Int64.ofInt e)
      (Int64.ofInt cs1) (Int64.ofInt cs2)).toInt =
      DiskCovering.N24.Lower.NativeKernel.roundedLow (c, s, e) (cs1, cs2) ∧
    -(2100000000000000000 : Int) ≤ DiskCovering.N24.Lower.NativeKernel.roundedLow (c, s, e) (cs1, cs2) ∧
    DiskCovering.N24.Lower.NativeKernel.roundedLow (c, s, e) (cs1, cs2) ≤ 2100000000000000000 := by
  have hbH : DiskCovering.N24.Lower.NativeKernel.hessBound = 4200000000 := rfl
  have hbT : DiskCovering.N24.Lower.NativeKernel.trigBound = 200000000 := rfl
  have hbS : DiskCovering.N24.Lower.NativeKernel.trigScale = 100000000 := rfl
  rw [hbH] at hc hs he
  rw [hbT] at h1 h2
  have hc64 : (Int64.ofInt c).toInt = c := int64_toInt_ofInt_eq (by omega) (by omega)
  have hs64 : (Int64.ofInt s).toInt = s := int64_toInt_ofInt_eq (by omega) (by omega)
  have he64 : (Int64.ofInt e).toInt = e := int64_toInt_ofInt_eq (by omega) (by omega)
  have h164 : (Int64.ofInt cs1).toInt = cs1 := int64_toInt_ofInt_eq (by omega) (by omega)
  have h264 : (Int64.ofInt cs2).toInt = cs2 := int64_toInt_ofInt_eq (by omega) (by omega)
  have hp1 := mul_abs_bound hc h1
  have hp2 := mul_abs_bound hs h2
  have hp3 := mul_abs_bound he (show -(100000000 : Int) ≤ 100000000 ∧ 100000000 ≤ 100000000 by omega)
  have hm1 : (Int64.ofInt c * Int64.ofInt cs1).toInt = c * cs1 := by
    rw [int64_mul_toInt (by rw [hc64, h164]; omega) (by rw [hc64, h164]; omega), hc64, h164]
  have hm2 : (Int64.ofInt s * Int64.ofInt cs2).toInt = s * cs2 := by
    rw [int64_mul_toInt (by rw [hs64, h264]; omega) (by rw [hs64, h264]; omega), hs64, h264]
  have hm3 : (Int64.ofInt e * DiskCovering.N24.Lower.NativeKernel.trigScale64).toInt = e * DiskCovering.N24.Lower.NativeKernel.trigScale := by
    rw [int64_mul_toInt (by rw [he64, trigScale64_toInt, hbS]; omega)
      (by rw [he64, trigScale64_toInt, hbS]; omega), he64, trigScale64_toInt]
  have ha : (Int64.ofInt c * Int64.ofInt cs1 + Int64.ofInt s * Int64.ofInt cs2).toInt = c * cs1 + s * cs2 := by
    rw [int64_add_toInt (by rw [hm1, hm2]; omega) (by rw [hm1, hm2]; omega), hm1, hm2]
  have hsub : (DiskCovering.N24.Lower.NativeKernel.roundedLow64 (Int64.ofInt c) (Int64.ofInt s) (Int64.ofInt e)
      (Int64.ofInt cs1) (Int64.ofInt cs2)).toInt =
      c * cs1 + s * cs2 - e * DiskCovering.N24.Lower.NativeKernel.trigScale := by
    unfold DiskCovering.N24.Lower.NativeKernel.roundedLow64
    rw [int64_sub_toInt (by rw [ha, hm3, hbS]; omega) (by rw [ha, hm3, hbS]; omega), ha, hm3]
  refine ⟨hsub, ?_, ?_⟩ <;> (unfold DiskCovering.N24.Lower.NativeKernel.roundedLow; dsimp only; rw [hbS]; omega)

private theorem roundedHigh64_eq {c s e cs1 cs2 : Int}
    (hc : -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ c ∧ c ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (hs : -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ s ∧ s ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (he : -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ e ∧ e ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (h1 : -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs1 ∧ cs1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (h2 : -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs2 ∧ cs2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound) :
    (DiskCovering.N24.Lower.NativeKernel.roundedHigh64 (Int64.ofInt c) (Int64.ofInt s) (Int64.ofInt e)
      (Int64.ofInt cs1) (Int64.ofInt cs2)).toInt =
      DiskCovering.N24.Lower.NativeKernel.roundedHigh (c, s, e) (cs1, cs2) := by
  have hbSc : DiskCovering.N24.Lower.NativeKernel.scalBound = 10000000000 := rfl
  have hbT : DiskCovering.N24.Lower.NativeKernel.trigBound = 200000000 := rfl
  have hbS : DiskCovering.N24.Lower.NativeKernel.trigScale = 100000000 := rfl
  rw [hbSc] at hc hs he
  rw [hbT] at h1 h2
  have hc64 : (Int64.ofInt c).toInt = c := int64_toInt_ofInt_eq (by omega) (by omega)
  have hs64 : (Int64.ofInt s).toInt = s := int64_toInt_ofInt_eq (by omega) (by omega)
  have he64 : (Int64.ofInt e).toInt = e := int64_toInt_ofInt_eq (by omega) (by omega)
  have h164 : (Int64.ofInt cs1).toInt = cs1 := int64_toInt_ofInt_eq (by omega) (by omega)
  have h264 : (Int64.ofInt cs2).toInt = cs2 := int64_toInt_ofInt_eq (by omega) (by omega)
  have hp1 := mul_abs_bound hc h1
  have hp2 := mul_abs_bound hs h2
  have hp3 := mul_abs_bound he (show -(100000000 : Int) ≤ 100000000 ∧ 100000000 ≤ 100000000 by omega)
  have hm1 : (Int64.ofInt c * Int64.ofInt cs1).toInt = c * cs1 := by
    rw [int64_mul_toInt (by rw [hc64, h164]; omega) (by rw [hc64, h164]; omega), hc64, h164]
  have hm2 : (Int64.ofInt s * Int64.ofInt cs2).toInt = s * cs2 := by
    rw [int64_mul_toInt (by rw [hs64, h264]; omega) (by rw [hs64, h264]; omega), hs64, h264]
  have hm3 : (Int64.ofInt e * DiskCovering.N24.Lower.NativeKernel.trigScale64).toInt = e * DiskCovering.N24.Lower.NativeKernel.trigScale := by
    rw [int64_mul_toInt (by rw [he64, trigScale64_toInt, hbS]; omega)
      (by rw [he64, trigScale64_toInt, hbS]; omega), he64, trigScale64_toInt]
  have ha : (Int64.ofInt c * Int64.ofInt cs1 + Int64.ofInt s * Int64.ofInt cs2).toInt = c * cs1 + s * cs2 := by
    rw [int64_add_toInt (by rw [hm1, hm2]; omega) (by rw [hm1, hm2]; omega), hm1, hm2]
  unfold DiskCovering.N24.Lower.NativeKernel.roundedHigh64 DiskCovering.N24.Lower.NativeKernel.roundedHigh
  rw [int64_add_toInt (by rw [ha, hm3, hbS]; omega) (by rw [ha, hm3, hbS]; omega), ha, hm3]

private theorem trigAt5_64_eq (trig : Array (Int × Int))
    (htrig : ∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (a b c d e : Nat) (ph : Nat × Nat × Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let cs := DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e ph
    DiskCovering.N24.Lower.NativeKernel.trigAt5_64 trig64 a b c d e ph = (Int64.ofInt cs.1, Int64.ofInt cs.2) ∧
    -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs.1 ∧ cs.1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
    -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ cs.2 ∧ cs.2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound := by
  dsimp only [DiskCovering.N24.Lower.NativeKernel.trigAt5_64, DiskCovering.N24.Lower.NativeKernel.trigAt5]
  by_cases h : ph.1 * 36 + 6 * DiskCovering.N24.Lower.NativeKernel.mult5 a b c d e ph.2.1 + DiskCovering.N24.Lower.NativeKernel.mult5 a b c d e ph.2.2 < trig.size
  · have hb := htrig _ h
    simp [Array.getD, h, hb]
  · simp only [Array.getD, Array.size_map, h, ↓reduceDIte]
    exact ⟨rfl, by unfold DiskCovering.N24.Lower.NativeKernel.trigBound; omega⟩

private theorem evalModeValues64_eq (trig : Array (Int × Int))
    (hess : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (htrig : ∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (hhess : ∀ i (hi : i < hess.size),
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.1 ∧ hess[i].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.1 ∧ hess[i].2.2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.2 ∧ hess[i].2.2.2 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound)
    (a b c d e : Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let hess64 := hess.map fun m => (m.1, (Int64.ofInt m.2.1, Int64.ofInt m.2.2.1, Int64.ofInt m.2.2.2))
    let v64 := DiskCovering.N24.Lower.NativeKernel.evalModeValues64 trig64 hess64 a b c d e
    let v := DiskCovering.N24.Lower.NativeKernel.evalModeValues trig hess a b c d e
    v64.size = v.size ∧
    ∀ k, (v64.getD k 0).toInt = v.getD k 0 ∧
      -(2100000000000000000 : Int) ≤ v.getD k 0 ∧ v.getD k 0 ≤ 2100000000000000000 := by
  intro trig64 hess64 v64 v
  have hsz : v64.size = v.size := by
    simp [v64, v, hess64, DiskCovering.N24.Lower.NativeKernel.evalModeValues64, DiskCovering.N24.Lower.NativeKernel.evalModeValues]
  refine ⟨hsz, fun k => ?_⟩
  by_cases hk : k < hess.size
  · have hmk := hhess k hk
    have htk := trigAt5_64_eq trig htrig a b c d e hess[k].1
    have hrl := roundedLow64_eq ⟨hmk.1, hmk.2.1⟩ ⟨hmk.2.2.1, hmk.2.2.2.1⟩
      ⟨hmk.2.2.2.2.1, hmk.2.2.2.2.2⟩ ⟨htk.2.1, htk.2.2.1⟩ ⟨htk.2.2.2.1, htk.2.2.2.2⟩
    have hv64 : v64.getD k 0 = DiskCovering.N24.Lower.NativeKernel.roundedLow64
        (Int64.ofInt hess[k].2.1) (Int64.ofInt hess[k].2.2.1) (Int64.ofInt hess[k].2.2.2)
        (Int64.ofInt (DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e hess[k].1).1)
        (Int64.ofInt (DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e hess[k].1).2) := by
      simp [v64, hess64, DiskCovering.N24.Lower.NativeKernel.evalModeValues64, Array.getD, hk, trig64, htk.1]
    have hv : v.getD k 0 = DiskCovering.N24.Lower.NativeKernel.roundedLow hess[k].2
        (DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e hess[k].1) := by
      simp [v, DiskCovering.N24.Lower.NativeKernel.evalModeValues, Array.getD, hk]
    rw [hv64, hv]
    exact hrl
  · have hv64 : v64.getD k 0 = 0 := by
      simp [v64, hess64, DiskCovering.N24.Lower.NativeKernel.evalModeValues64, Array.getD, hk]
    have hv : v.getD k 0 = 0 := by
      simp [v, DiskCovering.N24.Lower.NativeKernel.evalModeValues, Array.getD, hk]
    rw [hv64, hv]
    exact ⟨rfl, by omega, by omega⟩

private theorem evalCell64Aux_eq (v64 : Array Int64) (v : Array Int)
    (hv : ∀ k, (v64.getD k 0).toInt = v.getD k 0 ∧
      -(2100000000000000000 : Int) ≤ v.getD k 0 ∧ v.getD k 0 ≤ 2100000000000000000)
    (cell : List (Nat × Int))
    (hcell : ∀ e ∈ cell, -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound) :
    let cell64 := (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    ∀ r (_hr : r ≤ cell.length) (hi : Int) (lo : UInt64),
      DiskCovering.N24.Lower.NativeKernel.evalCell64Aux v64 cell64 r hi lo =
        (cell.drop (cell.length - r)).foldl (fun z entry => z + v.getD entry.1 0 * entry.2)
          (DiskCovering.N24.Lower.NativeKernel.i128ToInt hi lo) := by
  intro cell64 r hr hi lo
  induction r generalizing hi lo with
  | zero =>
      simp only [DiskCovering.N24.Lower.NativeKernel.evalCell64Aux, Nat.sub_zero,
        List.drop_eq_nil_of_le (le_refl cell.length), List.foldl_nil]
  | succ r ih =>
      have hsz : cell64.size = cell.length := by simp [cell64]
      have hlt : cell.length - (r + 1) < cell.length := by omega
      have hget : cell64.getD (cell64.size - (r + 1)) (0, 0) =
          (cell[cell.length - (r + 1)].1, Int64.ofInt cell[cell.length - (r + 1)].2) := by
        rw [hsz]
        simp [cell64, Array.getD, hlt]
      have hdrop : cell.drop (cell.length - (r + 1)) =
          cell[cell.length - (r + 1)] :: cell.drop (cell.length - r) := by
        rw [List.drop_eq_getElem_cons hlt]
        congr 1; congr 1; omega
      have hmem : cell[cell.length - (r + 1)] ∈ cell := List.getElem_mem hlt
      have hcb := hcell _ hmem
      have hcb4 : DiskCovering.N24.Lower.NativeKernel.coeffBound = 4 := rfl
      rw [hcb4] at hcb
      have hv1 := hv cell[cell.length - (r + 1)].1
      have hc64 : (Int64.ofInt cell[cell.length - (r + 1)].2).toInt = cell[cell.length - (r + 1)].2 :=
        int64_toInt_ofInt_eq (by omega) (by omega)
      have hpb := mul_abs_bound ⟨hv1.2.1, hv1.2.2⟩ hcb
      have hprod : (v64.getD cell[cell.length - (r + 1)].1 0 *
          Int64.ofInt cell[cell.length - (r + 1)].2).toInt =
          v.getD cell[cell.length - (r + 1)].1 0 * cell[cell.length - (r + 1)].2 := by
        rw [int64_mul_toInt (by rw [hv1.1, hc64]; omega) (by rw [hv1.1, hc64]; omega), hv1.1, hc64]
      rw [DiskCovering.N24.Lower.NativeKernel.evalCell64Aux, hget, hdrop, List.foldl_cons]
      dsimp only
      rw [ih (by omega), addI64ToI128_eq, hprod]

private theorem evalCell64_eq (v64 : Array Int64) (v : Array Int)
    (hv : ∀ k, (v64.getD k 0).toInt = v.getD k 0 ∧
      -(2100000000000000000 : Int) ≤ v.getD k 0 ∧ v.getD k 0 ≤ 2100000000000000000)
    (cell : List (Nat × Int))
    (hcell : ∀ e ∈ cell, -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound) :
    DiskCovering.N24.Lower.NativeKernel.evalCell64 v64 (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray =
      DiskCovering.N24.Lower.NativeKernel.evalCell v cell := by
  unfold DiskCovering.N24.Lower.NativeKernel.evalCell64 DiskCovering.N24.Lower.NativeKernel.evalCell
  have hsz : ((cell.map fun e => (e.1, Int64.ofInt e.2)).toArray).size = cell.length := by simp
  rw [hsz, evalCell64Aux_eq v64 v hv cell hcell cell.length (le_refl _) 0 0]
  simp [DiskCovering.N24.Lower.NativeKernel.i128ToInt]

private theorem getD_set_eq {α : Type} (a : Array α) (i j : Nat) (x d : α) (hi : i < a.size) :
    (a.set! i x).getD j d = if j = i then x else a.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [Array.set!, Array.setIfInBounds, Array.getD, hi]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < a.size
    · simp [Array.set!, Array.setIfInBounds, Array.getD, hi, hj, Array.getElem_set_ne _ _ (Ne.symm hji)]
    · simp [Array.set!, Array.setIfInBounds, Array.getD, hi, hj]

private theorem fillSymMatRow_spec (v64 : Array Int64) (v : Array Int)
    (hv : ∀ k, (v64.getD k 0).toInt = v.getD k 0 ∧
      -(2100000000000000000 : Int) ≤ v.getD k 0 ∧ v.getD k 0 ≤ 2100000000000000000)
    (rowCells : Array (List (Nat × Int))) (hrowSz : rowCells.size = 14)
    (hrowBnd : ∀ j (hj : j < rowCells.size), ∀ e ∈ rowCells[j],
      -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound)
    (margin : Int) (i : Nat) (hi : i < 14) :
    let rowCells64 := rowCells.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    ∀ r (_hr : r ≤ 14) (M : Array Int) (_hMsz : M.size = 196),
      let M' := DiskCovering.N24.Lower.NativeKernel.fillSymMatRow v64 rowCells64 margin i r M
      M'.size = 196 ∧
      ∀ a b, a < 14 → b < 14 →
        M'.getD (a * 14 + b) 0 =
          if (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a) then
            let j := if a = i then b else a
            let raw := DiskCovering.N24.Lower.NativeKernel.evalCell v (rowCells.getD j [])
            if i = j then raw - margin else raw
          else M.getD (a * 14 + b) 0 := by
  intro rowCells64 r hr M hMsz
  induction r generalizing M with
  | zero =>
      refine ⟨hMsz, fun a b ha hb => ?_⟩
      simp only [DiskCovering.N24.Lower.NativeKernel.fillSymMatRow, Nat.sub_zero]
      have h1 : ¬((a = i ∧ i ≤ b ∧ 14 ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 ≤ a)) := by omega
      simp [h1]
  | succ r ih =>
      unfold DiskCovering.N24.Lower.NativeKernel.fillSymMatRow
      dsimp only
      let j0 := 14 - (r + 1)
      have hj0 : j0 < 14 := by omega
      by_cases hlt : 14 - (r + 1) < i
      · simp only [hlt, ↓reduceIte]
        have ⟨hsz', hget'⟩ := ih (by omega) M hMsz
        refine ⟨hsz', fun a b ha hb => ?_⟩
        rw [hget' a b ha hb]
        have heqv : ((a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)) ↔
            ((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
        by_cases hc : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
        · simp only [hc, heqv.mp hc, ↓reduceIte]
        · simp only [hc, mt heqv.mpr hc, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hj0sz : j0 < rowCells.size := by omega
        have hrc : rowCells64.getD j0 #[] = ((rowCells.getD j0 []).map fun e => (e.1, Int64.ofInt e.2)).toArray := by
          simp [rowCells64, Array.getD, hj0sz]
        have hraw : DiskCovering.N24.Lower.NativeKernel.evalCell64 v64 (rowCells64.getD j0 #[]) =
            DiskCovering.N24.Lower.NativeKernel.evalCell v (rowCells.getD j0 []) := by
          rw [hrc]
          exact evalCell64_eq v64 v hv (rowCells.getD j0 []) (by
            simp only [Array.getD, hj0sz, ↓reduceDIte]; exact hrowBnd j0 hj0sz)
        let val := if i == j0 then DiskCovering.N24.Lower.NativeKernel.evalCell64 v64 (rowCells64.getD j0 #[]) - margin
          else DiskCovering.N24.Lower.NativeKernel.evalCell64 v64 (rowCells64.getD j0 #[])
        let M1 := M.set! (i * 14 + j0) val
        let M2 := if i == j0 then M1 else M1.set! (j0 * 14 + i) val
        have hM1sz : M1.size = 196 := by simp [M1, hMsz]
        have hM2sz : M2.size = 196 := by
          by_cases heq : i = j0
          · simp [M2, heq, hM1sz]
          · have hne : (i == j0) = false := beq_false_of_ne heq
            simp [M2, hne, hM1sz]
        have ⟨hsz', hget'⟩ := ih (by omega) M2 hM2sz
        refine ⟨hsz', fun a b ha hb => ?_⟩
        rw [hget' a b ha hb]
        by_cases hlat : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
        · have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
          simp only [hlat, hcur, ↓reduceIte]
        · simp only [hlat, ↓reduceIte]
          have hvalEq : val = if i = j0 then DiskCovering.N24.Lower.NativeKernel.evalCell v (rowCells.getD j0 []) - margin
              else DiskCovering.N24.Lower.NativeKernel.evalCell v (rowCells.getD j0 []) := by
            dsimp only [val]; rw [hraw]; by_cases heq : i = j0 <;> simp [heq]
          by_cases hhit : (a = i ∧ b = j0) ∨ (b = i ∧ a = j0)
          · have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
            simp only [hcur, ↓reduceIte]
            have hjEq : (if a = i then b else a) = j0 := by split_ifs <;> omega
            rw [hjEq]
            rcases hhit with ⟨haEq, hbEq⟩ | ⟨hbEq, haEq⟩
            · rw [haEq, hbEq]
              by_cases heq : i = j0
              · simp only [M2, M1]
                rw [heq]
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [getD_set_eq M (j0 * 14 + j0) (j0 * 14 + j0) val 0 (by omega)]
                simp only [↓reduceIte, hvalEq, heq]
              · have hne : (i == j0) = false := beq_false_of_ne heq
                simp only [M2, hne, Bool.false_eq_true, ↓reduceIte]
                rw [getD_set_eq M1 (j0 * 14 + i) (i * 14 + j0) val 0 (by omega)]
                have hidxNe : i * 14 + j0 ≠ j0 * 14 + i := by omega
                simp only [hidxNe, ↓reduceIte, M1]
                rw [getD_set_eq M (i * 14 + j0) (i * 14 + j0) val 0 (by omega)]
                simp only [↓reduceIte, hvalEq, heq]
            · rw [haEq, hbEq]
              by_cases heq : i = j0
              · simp only [M2, M1]
                rw [heq]
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [getD_set_eq M (j0 * 14 + j0) (j0 * 14 + j0) val 0 (by omega)]
                simp only [↓reduceIte, hvalEq, heq]
              · have hne : (i == j0) = false := beq_false_of_ne heq
                simp only [M2, hne, Bool.false_eq_true, ↓reduceIte]
                rw [getD_set_eq M1 (j0 * 14 + i) (j0 * 14 + i) val 0 (by omega)]
                simp only [↓reduceIte, hvalEq, heq]
          · have hncur : ¬((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
            simp only [hncur, ↓reduceIte]
            have hne1 : a * 14 + b ≠ i * 14 + j0 := by omega
            have hne2 : a * 14 + b ≠ j0 * 14 + i := by omega
            by_cases heq : i = j0
            · simp only [M2, heq, beq_self_eq_true, ↓reduceIte, M1]
              rw [getD_set_eq M (j0 * 14 + j0) (a * 14 + b) val 0 (by omega)]
              have : a * 14 + b ≠ j0 * 14 + j0 := by omega
              simp [this]
            · have hne : (i == j0) = false := beq_false_of_ne heq
              simp only [M2, hne, Bool.false_eq_true, ↓reduceIte]
              rw [getD_set_eq M1 (j0 * 14 + i) (a * 14 + b) val 0 (by omega)]
              simp only [hne2, ↓reduceIte, M1]
              rw [getD_set_eq M (i * 14 + j0) (a * 14 + b) val 0 (by omega)]
              simp [hne1]

private theorem buildSymMat14Aux_spec (v64 : Array Int64) (v : Array Int)
    (hv : ∀ k, (v64.getD k 0).toInt = v.getD k 0 ∧
      -(2100000000000000000 : Int) ≤ v.getD k 0 ∧ v.getD k 0 ≤ 2100000000000000000)
    (cells : Array (Array (List (Nat × Int))))
    (hsz : cells.size = 14)
    (hrowSz : ∀ i (hi : i < cells.size), cells[i].size = 14)
    (hbnd : ∀ i (hi : i < cells.size), ∀ j (hj : j < cells[i].size),
      ∀ e ∈ cells[i][j], -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound)
    (hsym : ∀ i j, i < 14 → j < 14 → (cells.getD i #[]).getD j [] = (cells.getD j #[]).getD i [])
    (margin : Int) :
    let cells64 := cells.map fun row => row.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    ∀ r (_hr : r ≤ 14) (M : Array Int) (_hMsz : M.size = 196),
      let M' := DiskCovering.N24.Lower.NativeKernel.buildSymMat14Aux v64 cells64 margin r M
      M'.size = 196 ∧
      ∀ a b, a < 14 → b < 14 →
        M'.getD (a * 14 + b) 0 =
          if 14 - r ≤ min a b then
            let raw := DiskCovering.N24.Lower.NativeKernel.evalCell v ((cells.getD a #[]).getD b [])
            if a = b then raw - margin else raw
          else M.getD (a * 14 + b) 0 := by
  intro cells64 r hr M hMsz
  induction r generalizing M with
  | zero =>
      refine ⟨hMsz, fun a b ha hb => ?_⟩
      simp only [DiskCovering.N24.Lower.NativeKernel.buildSymMat14Aux, Nat.sub_zero]
      have : ¬(14 ≤ min a b) := by omega
      simp [this]
  | succ r ih =>
      unfold DiskCovering.N24.Lower.NativeKernel.buildSymMat14Aux
      dsimp only
      let i0 := 14 - (r + 1)
      have hi0 : i0 < 14 := by omega
      have hi0sz : i0 < cells.size := by omega
      have hrc : cells64.getD i0 #[] =
          (cells[i0].map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray) := by
        simp [cells64, Array.getD, hi0sz]
      rw [hrc]
      have hfill := fillSymMatRow_spec v64 v hv cells[i0] (hrowSz i0 hi0sz) (hbnd i0 hi0sz)
        margin i0 hi0 14 (le_refl 14) M hMsz
      have hrec := ih (by omega) _ hfill.1
      refine ⟨hrec.1, fun a b ha hb => ?_⟩
      rw [hrec.2 a b ha hb]
      by_cases hgt : 14 - r ≤ min a b
      · have hge : 14 - (r + 1) ≤ min a b := by omega
        simp only [hgt, hge, ↓reduceIte]
      · simp only [hgt, ↓reduceIte]
        rw [hfill.2 a b ha hb]
        simp only [Nat.sub_self, Nat.zero_le, and_true]
        by_cases hmin : 14 - (r + 1) ≤ min a b
        · have hdisj : (a = i0 ∧ i0 ≤ b) ∨ (b = i0 ∧ i0 ≤ a) := by omega
          have hcellsGet : cells.getD i0 #[] = cells[i0] := by simp [Array.getD, hi0sz]
          simp only [hmin, hdisj, ↓reduceIte]
          by_cases hae : a = i0
          · subst hae
            simp only [↓reduceIte, hcellsGet]
          · have hbe : b = i0 := by omega
            subst hbe
            have hne : a ≠ i0 := hae
            have hne' : i0 ≠ a := Ne.symm hae
            simp only [hne, hne', ↓reduceIte]
            have hsymab := hsym a i0 ha hi0
            rw [hsymab, hcellsGet]
        · have hndisj : ¬((a = i0 ∧ i0 ≤ b) ∨ (b = i0 ∧ i0 ≤ a)) := by omega
          simp only [hmin, hndisj, ↓reduceIte]

private def SymMatEq (k : Nat) (M : Array Int) (A B : Array (Array Int)) : Prop :=
  M.size = 196 ∧
  (∀ i j, k ≤ i → i < 14 → k ≤ j → j < 14 → M.getD (i * 14 + j) 0 = DiskCovering.N24.Lower.NativeKernel.hView A i j) ∧
  (∀ i j, k ≤ i → i < 14 → k ≤ j → j < 14 → DiskCovering.N24.Lower.NativeKernel.hView A i j = DiskCovering.N24.Lower.NativeKernel.hView A j i) ∧
  (∀ i j, k ≤ i → i < 14 → k ≤ j → j < 14 → DiskCovering.N24.Lower.NativeKernel.hView B i j = 0)

private theorem schurSymZeroRowAux_eq (k : Nat) (hk : k < 14) (M : Array Int) (A B : Array (Array Int))
    (hinv : SymMatEq k M A B) :
    ∀ r (_hr : r ≤ 14),
      DiskCovering.N24.Lower.NativeKernel.schurSymZeroRowAux M k r = DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux 14 A B k r
  | 0, _ => rfl
  | r + 1, hr => by
      rw [DiskCovering.N24.Lower.NativeKernel.schurSymZeroRowAux, DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux,
        schurSymZeroRowAux_eq k hk M A B hinv r (by omega)]
      by_cases hlt : k < 14 - (r + 1)
      · have h1 := hinv.2.1 k (14 - (r + 1)) (le_refl k) hk (by omega) (by omega)
        have h2 := hinv.2.2.2 k (14 - (r + 1)) (le_refl k) hk (by omega) (by omega)
        simp only [hlt, ↓reduceIte, h1, h2, beq_self_eq_true, Bool.and_true]
      · simp only [hlt, ↓reduceIte]

private theorem schurSymCountAux_eq (k : Nat) (hk : k < 14) (M : Array Int) (A B : Array (Array Int))
    (hinv : SymMatEq k M A B) :
    ∀ r (_hr : r ≤ 14) (acc : Nat),
      DiskCovering.N24.Lower.NativeKernel.schurSymCountAux M k r acc = DiskCovering.N24.Lower.NativeKernel.hActiveCountAux 14 A B k r acc
  | 0, _, _ => rfl
  | r + 1, hr, acc => by
      rw [DiskCovering.N24.Lower.NativeKernel.schurSymCountAux, DiskCovering.N24.Lower.NativeKernel.hActiveCountAux]
      have hcond : (decide (k < 14 - (r + 1)) && (M.getD (k * 14 + (14 - (r + 1))) 0 != 0)) =
          DiskCovering.N24.Lower.NativeKernel.hActive A B k (14 - (r + 1)) := by
        unfold DiskCovering.N24.Lower.NativeKernel.hActive
        by_cases hlt : k < 14 - (r + 1)
        · have h1 := hinv.2.1 k (14 - (r + 1)) (le_refl k) hk (by omega) (by omega)
          have h2 := hinv.2.2.2 k (14 - (r + 1)) (le_refl k) hk (by omega) (by omega)
          simp only [hlt, decide_true, Bool.true_and, h1, h2, bne_self_eq_false, Bool.or_false]
        · simp only [hlt, decide_false, Bool.false_and]
      rw [hcond]
      exact schurSymCountAux_eq k hk M A B hinv r (by omega) _

private theorem schurSymUpdateRow_spec (rowK : Array Int) (A B : Array (Array Int))
    (k : Nat) (hk : k < 14) (p : Int) (cnt i : Nat) (hi : k < i) (hi14 : i < 14)
    (hrowK : ∀ j, k ≤ j → j < 14 → rowK.getD j 0 = DiskCovering.N24.Lower.NativeKernel.hView A k j)
    (hB : ∀ a b, k ≤ a → a < 14 → k ≤ b → b < 14 → DiskCovering.N24.Lower.NativeKernel.hView B a b = 0)
    (_hAsym : ∀ a b, k ≤ a → a < 14 → k ≤ b → b < 14 → DiskCovering.N24.Lower.NativeKernel.hView A a b = DiskCovering.N24.Lower.NativeKernel.hView A b a)
    (haki : rowK.getD i 0 ≠ 0) :
    ∀ r (_hr : r ≤ 14) (M : Array Int) (_hMsz : M.size = 196)
      (_hMi : ∀ j, i ≤ j → 14 - r ≤ j → j < 14 →
        M.getD (i * 14 + j) 0 = DiskCovering.N24.Lower.NativeKernel.hView A i j ∧
        M.getD (j * 14 + i) 0 = DiskCovering.N24.Lower.NativeKernel.hView A j i),
      let M' := DiskCovering.N24.Lower.NativeKernel.schurSymUpdateRow rowK p cnt i (rowK.getD i 0) r M
      M'.size = 196 ∧
      ∀ a b, a < 14 → b < 14 →
        M'.getD (a * 14 + b) 0 =
          if (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a) then
            DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt a b
          else M.getD (a * 14 + b) 0 := by
  intro r hr M hMsz hMi
  induction r generalizing M with
  | zero =>
      refine ⟨hMsz, fun a b ha hb => ?_⟩
      simp only [DiskCovering.N24.Lower.NativeKernel.schurSymUpdateRow, Nat.sub_zero]
      have : ¬((a = i ∧ i ≤ b ∧ 14 ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 ≤ a)) := by omega
      simp [this]
  | succ r ih =>
      unfold DiskCovering.N24.Lower.NativeKernel.schurSymUpdateRow
      dsimp only
      let j0 := 14 - (r + 1)
      have hj0 : j0 < 14 := by omega
      have hakiEq : rowK.getD i 0 = DiskCovering.N24.Lower.NativeKernel.hView A k i := hrowK i (by omega) hi14
      have hactI : DiskCovering.N24.Lower.NativeKernel.hActive A B k i = true := by
        unfold DiskCovering.N24.Lower.NativeKernel.hActive
        rw [← hakiEq, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨decide_eq_true hi, Or.inl (bne_iff_ne.mpr haki)⟩
      by_cases hlt : 14 - (r + 1) < i
      · simp only [hlt, ↓reduceIte]
        have ⟨hsz', hget'⟩ := ih (by omega) M hMsz (fun j h1 h2 h3 => hMi j h1 (by omega) h3)
        refine ⟨hsz', fun a b ha hb => ?_⟩
        rw [hget' a b ha hb]
        have heqv : ((a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)) ↔
            ((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
        by_cases hc : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
        · simp only [hc, heqv.mp hc, ↓reduceIte]
        · simp only [hc, mt heqv.mpr hc, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = 14 - (r + 1)
        · have hbeq : (i == 14 - (r + 1)) = true := beq_iff_eq.mpr heq
          simp only [hbeq, ↓reduceIte]
          let val := M.getD (i * 14 + i) 0 - Int.ediv (rowK.getD i 0 * rowK.getD i 0 + p - 1) p -
            2 * Int.ofNat (cnt - 1)
          let M1 := M.set! (i * 14 + i) val
          have hM1sz : M1.size = 196 := by simp [M1, hMsz]
          have hM1i : ∀ j, i ≤ j → 14 - r ≤ j → j < 14 →
              M1.getD (i * 14 + j) 0 = DiskCovering.N24.Lower.NativeKernel.hView A i j ∧
              M1.getD (j * 14 + i) 0 = DiskCovering.N24.Lower.NativeKernel.hView A j i := by
            intro j hj1 hj2 hj3
            have hne1 : i * 14 + j ≠ i * 14 + i := by omega
            have hne2 : j * 14 + i ≠ i * 14 + i := by omega
            have := hMi j hj1 (by omega) hj3
            constructor
            · rw [getD_set_eq M (i * 14 + i) (i * 14 + j) val 0 (by omega)]; simp only [hne1, ↓reduceIte, this.1]
            · rw [getD_set_eq M (i * 14 + i) (j * 14 + i) val 0 (by omega)]; simp only [hne2, ↓reduceIte, this.2]
          have hvalEq : val = DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt i i := by
            have hMii := (hMi i (le_refl i) (by omega) hi14).1
            have hBki := hB k i (le_refl k) hk (by omega) hi14
            unfold DiskCovering.N24.Lower.NativeKernel.elimA
            have hnle : ¬(i ≤ k) := by omega
            simp only [hnle, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              beq_self_eq_true, hactI, hBki, mul_zero, add_zero]
            dsimp only [val]
            rw [hMii, hakiEq]
          have ⟨hsz', hget'⟩ := ih (by omega) M1 hM1sz hM1i
          refine ⟨hsz', fun a b ha hb => ?_⟩
          rw [hget' a b ha hb]
          by_cases hlat : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
          · have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
            simp only [hlat, hcur, ↓reduceIte]
          · simp only [hlat, ↓reduceIte]
            by_cases hhit : a = i ∧ b = i
            · rcases hhit with ⟨haEq, hbEq⟩
              have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
              simp only [hcur, ↓reduceIte, M1]
              rw [haEq, hbEq, getD_set_eq M (i * 14 + i) (i * 14 + i) val 0 (by omega)]
              simp only [↓reduceIte, hvalEq]
            · have hncur : ¬((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
              simp only [hncur, ↓reduceIte, M1]
              have hidxNe : a * 14 + b ≠ i * 14 + i := by omega
              rw [getD_set_eq M (i * 14 + i) (a * 14 + b) val 0 (by omega)]
              simp only [hidxNe, ↓reduceIte]
        · have hne : (i == 14 - (r + 1)) = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hij0 : i < j0 := by omega
          have hakjEq : rowK.getD j0 0 = DiskCovering.N24.Lower.NativeKernel.hView A k j0 := hrowK j0 (by omega) hj0
          by_cases hakj : rowK.getD (14 - (r + 1)) 0 = 0
          · have hbeq0 : (rowK.getD (14 - (r + 1)) 0 == 0) = true := beq_iff_eq.mpr hakj
            simp only [hbeq0, ↓reduceIte]
            have hactJ : DiskCovering.N24.Lower.NativeKernel.hActive A B k j0 = false := by
              have hBkj := hB k j0 (le_refl k) hk (by omega) hj0
              unfold DiskCovering.N24.Lower.NativeKernel.hActive
              rw [← hakjEq, hBkj]
              simp only [j0, hakj, bne_self_eq_false, Bool.or_self, Bool.and_false]
            have helim1 : DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt i j0 = DiskCovering.N24.Lower.NativeKernel.hView A i j0 := by
              unfold DiskCovering.N24.Lower.NativeKernel.elimA
              have h1 : ¬(i ≤ k) := by omega
              have h2 : ¬(j0 ≤ k) := by omega
              have hne' : (i == j0) = false := hne
              simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hne', hactI, hactJ, Bool.and_false]
            have helim2 : DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt j0 i = DiskCovering.N24.Lower.NativeKernel.hView A j0 i := by
              unfold DiskCovering.N24.Lower.NativeKernel.elimA
              have h1 : ¬(j0 ≤ k) := by omega
              have h2 : ¬(i ≤ k) := by omega
              have hne' : (j0 == i) = false := beq_false_of_ne (Ne.symm heq)
              simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hne', hactI, hactJ, Bool.false_and]
            have ⟨hsz', hget'⟩ := ih (by omega) M hMsz (fun j h1 h2 h3 => hMi j h1 (by omega) h3)
            refine ⟨hsz', fun a b ha hb => ?_⟩
            rw [hget' a b ha hb]
            by_cases hlat : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
            · have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
              simp only [hlat, hcur, ↓reduceIte]
            · simp only [hlat, ↓reduceIte]
              by_cases hhit1 : a = i ∧ b = j0
              · rcases hhit1 with ⟨haEq, hbEq⟩
                have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
                simp only [hcur, ↓reduceIte]
                rw [haEq, hbEq, helim1]
                exact (hMi j0 (by omega) (by omega) hj0).1
              · by_cases hhit2 : a = j0 ∧ b = i
                · rcases hhit2 with ⟨haEq, hbEq⟩
                  have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
                  simp only [hcur, ↓reduceIte]
                  rw [haEq, hbEq, helim2]
                  exact (hMi j0 (by omega) (by omega) hj0).2
                · have hncur : ¬((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
                  simp only [hncur, ↓reduceIte]
          · have hbeq0 : (rowK.getD (14 - (r + 1)) 0 == 0) = false := beq_false_of_ne hakj
            simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
            have hactJ : DiskCovering.N24.Lower.NativeKernel.hActive A B k j0 = true := by
              unfold DiskCovering.N24.Lower.NativeKernel.hActive
              rw [← hakjEq, Bool.and_eq_true, Bool.or_eq_true]
              exact ⟨decide_eq_true (by omega), Or.inl (bne_iff_ne.mpr hakj)⟩
            let val := M.getD (i * 14 + j0) 0 - Int.ediv (rowK.getD i 0 * rowK.getD j0 0) p
            let M1 := M.set! (i * 14 + j0) val
            let M2 := M1.set! (j0 * 14 + i) val
            have hM1sz : M1.size = 196 := by simp [M1, hMsz]
            have hM2sz : M2.size = 196 := by simp [M2, hM1sz]
            have hM2i : ∀ j, i ≤ j → 14 - r ≤ j → j < 14 →
                M2.getD (i * 14 + j) 0 = DiskCovering.N24.Lower.NativeKernel.hView A i j ∧
                M2.getD (j * 14 + i) 0 = DiskCovering.N24.Lower.NativeKernel.hView A j i := by
              intro j hj1 hj2 hj3
              have := hMi j hj1 (by omega) hj3
              constructor
              · rw [getD_set_eq M1 (j0 * 14 + i) (i * 14 + j) val 0 (by omega)]
                have hne1 : i * 14 + j ≠ j0 * 14 + i := by omega
                have hne2 : i * 14 + j ≠ i * 14 + j0 := by omega
                simp only [hne1, ↓reduceIte, M1]
                rw [getD_set_eq M (i * 14 + j0) (i * 14 + j) val 0 (by omega)]
                simp only [hne2, ↓reduceIte, this.1]
              · rw [getD_set_eq M1 (j0 * 14 + i) (j * 14 + i) val 0 (by omega)]
                have hne1 : j * 14 + i ≠ j0 * 14 + i := by omega
                have hne2 : j * 14 + i ≠ i * 14 + j0 := by omega
                simp only [hne1, ↓reduceIte, M1]
                rw [getD_set_eq M (i * 14 + j0) (j * 14 + i) val 0 (by omega)]
                simp only [hne2, ↓reduceIte, this.2]
            have hBki := hB k i (le_refl k) hk (by omega) hi14
            have hBkj := hB k j0 (le_refl k) hk (by omega) hj0
            have hval1 : val = DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt i j0 := by
              unfold DiskCovering.N24.Lower.NativeKernel.elimA
              have h1 : ¬(i ≤ k) := by omega
              have h2 : ¬(j0 ≤ k) := by omega
              have hne' : (i == j0) = false := hne
              simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hne', hactI, hactJ, Bool.and_self, hij0, hBki, hBkj, mul_zero, add_zero]
              dsimp only [val]
              rw [(hMi j0 (by omega) (by omega) hj0).1, hakiEq, hakjEq]
            have hval2 : val = DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt j0 i := by
              unfold DiskCovering.N24.Lower.NativeKernel.elimA
              have h1 : ¬(j0 ≤ k) := by omega
              have h2 : ¬(i ≤ k) := by omega
              have hne' : (j0 == i) = false := beq_false_of_ne (Ne.symm heq)
              have hnlt : ¬(j0 < i) := by omega
              simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hne', hactI, hactJ, Bool.and_self, hnlt, hBki, hBkj, mul_zero, add_zero]
              dsimp only [val]
              rw [(hMi j0 (by omega) (by omega) hj0).1, hakiEq, hakjEq]
            have ⟨hsz', hget'⟩ := ih (by omega) M2 hM2sz hM2i
            refine ⟨hsz', fun a b ha hb => ?_⟩
            rw [hget' a b ha hb]
            by_cases hlat : (a = i ∧ i ≤ b ∧ 14 - r ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - r ≤ a)
            · have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
              simp only [hlat, hcur, ↓reduceIte]
            · simp only [hlat, ↓reduceIte]
              by_cases hhit1 : a = i ∧ b = j0
              · rcases hhit1 with ⟨haEq, hbEq⟩
                have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
                simp only [hcur, ↓reduceIte, M2]
                rw [haEq, hbEq, getD_set_eq M1 (j0 * 14 + i) (i * 14 + j0) val 0 (by omega)]
                have hidxNe : i * 14 + j0 ≠ j0 * 14 + i := by omega
                simp only [hidxNe, ↓reduceIte, M1]
                rw [getD_set_eq M (i * 14 + j0) (i * 14 + j0) val 0 (by omega)]
                simp only [↓reduceIte, hval1]
              · by_cases hhit2 : a = j0 ∧ b = i
                · rcases hhit2 with ⟨haEq, hbEq⟩
                  have hcur : (a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a) := by omega
                  simp only [hcur, ↓reduceIte, M2]
                  rw [haEq, hbEq, getD_set_eq M1 (j0 * 14 + i) (j0 * 14 + i) val 0 (by omega)]
                  simp only [↓reduceIte, hval2]
                · have hncur : ¬((a = i ∧ i ≤ b ∧ 14 - (r + 1) ≤ b) ∨ (b = i ∧ i ≤ a ∧ 14 - (r + 1) ≤ a)) := by omega
                  simp only [hncur, ↓reduceIte, M2]
                  have hne1 : a * 14 + b ≠ j0 * 14 + i := by omega
                  have hne2 : a * 14 + b ≠ i * 14 + j0 := by omega
                  rw [getD_set_eq M1 (j0 * 14 + i) (a * 14 + b) val 0 (by omega)]
                  simp only [hne1, ↓reduceIte, M1]
                  rw [getD_set_eq M (i * 14 + j0) (a * 14 + b) val 0 (by omega)]
                  simp only [hne2, ↓reduceIte]

private theorem schurSymUpdateMat_spec (rowK : Array Int) (A B : Array (Array Int))
    (k : Nat) (hk : k < 14) (p : Int) (cnt : Nat)
    (hrowK : ∀ j, k ≤ j → j < 14 → rowK.getD j 0 = DiskCovering.N24.Lower.NativeKernel.hView A k j)
    (hB : ∀ a b, k ≤ a → a < 14 → k ≤ b → b < 14 → DiskCovering.N24.Lower.NativeKernel.hView B a b = 0)
    (hAsym : ∀ a b, k ≤ a → a < 14 → k ≤ b → b < 14 → DiskCovering.N24.Lower.NativeKernel.hView A a b = DiskCovering.N24.Lower.NativeKernel.hView A b a) :
    ∀ r (_hr : r ≤ 14) (M : Array Int) (_hMsz : M.size = 196)
      (_hM : ∀ a b, k < a → a < 14 → k < b → b < 14 → 14 - r ≤ min a b →
        M.getD (a * 14 + b) 0 = DiskCovering.N24.Lower.NativeKernel.hView A a b),
      let M' := DiskCovering.N24.Lower.NativeKernel.schurSymUpdateMat rowK k p cnt r M
      M'.size = 196 ∧
      ∀ a b, k < a → a < 14 → k < b → b < 14 →
        M'.getD (a * 14 + b) 0 =
          if 14 - r ≤ min a b then DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt a b
          else M.getD (a * 14 + b) 0 := by
  intro r hr M hMsz hM
  induction r generalizing M with
  | zero =>
      refine ⟨hMsz, fun a b _ ha _ hb => ?_⟩
      simp only [DiskCovering.N24.Lower.NativeKernel.schurSymUpdateMat, Nat.sub_zero]
      have : ¬(14 ≤ min a b) := by omega
      simp [this]
  | succ r ih =>
      unfold DiskCovering.N24.Lower.NativeKernel.schurSymUpdateMat
      dsimp only
      let i0 := 14 - (r + 1)
      have hi0 : i0 < 14 := by omega
      by_cases hle : 14 - (r + 1) ≤ k
      · simp only [hle, ↓reduceIte]
        have ⟨hsz', hget'⟩ := ih (by omega) M hMsz (fun a b ha1 ha2 hb1 hb2 hmin =>
          hM a b ha1 ha2 hb1 hb2 (by omega))
        refine ⟨hsz', fun a b ha1 ha2 hb1 hb2 => ?_⟩
        rw [hget' a b ha1 ha2 hb1 hb2]
        have heqv : (14 - r ≤ min a b) ↔ (14 - (r + 1) ≤ min a b) := by omega
        by_cases hc : 14 - r ≤ min a b
        · simp only [hc, heqv.mp hc, ↓reduceIte]
        · simp only [hc, mt heqv.mpr hc, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
        have hi0gt : k < i0 := by omega
        have hakiEq : rowK.getD i0 0 = DiskCovering.N24.Lower.NativeKernel.hView A k i0 := hrowK i0 (by omega) hi0
        by_cases haki : rowK.getD (14 - (r + 1)) 0 = 0
        · have hbeq0 : (rowK.getD (14 - (r + 1)) 0 == 0) = true := beq_iff_eq.mpr haki
          simp only [hbeq0, ↓reduceIte]
          have hactI : DiskCovering.N24.Lower.NativeKernel.hActive A B k i0 = false := by
            have hBki := hB k i0 (le_refl k) hk (by omega) hi0
            unfold DiskCovering.N24.Lower.NativeKernel.hActive
            rw [← hakiEq, hBki]
            simp only [i0, haki, bne_self_eq_false, Bool.or_self, Bool.and_false]
          have ⟨hsz', hget'⟩ := ih (by omega) M hMsz (fun a b ha1 ha2 hb1 hb2 hmin =>
            hM a b ha1 ha2 hb1 hb2 (by omega))
          refine ⟨hsz', fun a b ha1 ha2 hb1 hb2 => ?_⟩
          rw [hget' a b ha1 ha2 hb1 hb2]
          by_cases hgt : 14 - r ≤ min a b
          · have hge : 14 - (r + 1) ≤ min a b := by omega
            simp only [hgt, hge, ↓reduceIte]
          · simp only [hgt, ↓reduceIte]
            by_cases hcur : 14 - (r + 1) ≤ min a b
            · simp only [hcur, ↓reduceIte]
              have hMab := hM a b ha1 ha2 hb1 hb2 hcur
              rw [hMab]
              unfold DiskCovering.N24.Lower.NativeKernel.elimA
              have h1 : ¬(a ≤ k) := by omega
              have h2 : ¬(b ≤ k) := by omega
              have hab : a = i0 ∨ b = i0 := by omega
              rcases hab with rfl | rfl
              · by_cases heq : i0 = b
                · subst heq; simp [h1, hactI]
                · have hne : (i0 == b) = false := beq_false_of_ne heq
                  simp [h1, h2, hne, hactI]
              · by_cases heq : a = i0
                · subst heq; simp [h1, hactI]
                · have hne : (a == i0) = false := beq_false_of_ne heq
                  simp [h1, h2, hne, hactI]
            · simp only [hcur, ↓reduceIte]
        · have hbeq0 : (rowK.getD (14 - (r + 1)) 0 == 0) = false := beq_false_of_ne haki
          simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
          have hrow := schurSymUpdateRow_spec rowK A B k hk p cnt i0 hi0gt hi0 hrowK hB hAsym haki
            14 (le_refl 14) M hMsz (fun j hj1 _ hj3 =>
              ⟨hM i0 j hi0gt hi0 (by omega) hj3 (by omega),
               hM j i0 (by omega) hj3 hi0gt hi0 (by omega)⟩)
          have hM' : ∀ a b, k < a → a < 14 → k < b → b < 14 → 14 - r ≤ min a b →
              (DiskCovering.N24.Lower.NativeKernel.schurSymUpdateRow rowK p cnt i0 (rowK.getD i0 0) 14 M).getD (a * 14 + b) 0 =
                DiskCovering.N24.Lower.NativeKernel.hView A a b := by
            intro a b ha1 ha2 hb1 hb2 hmin
            rw [hrow.2 a b ha2 hb2]
            have hnc : ¬((a = i0 ∧ i0 ≤ b ∧ 14 - 14 ≤ b) ∨ (b = i0 ∧ i0 ≤ a ∧ 14 - 14 ≤ a)) := by omega
            simp only [hnc, ↓reduceIte]
            exact hM a b ha1 ha2 hb1 hb2 (by omega)
          have hrec := ih (by omega) _ hrow.1 hM'
          refine ⟨hrec.1, fun a b ha1 ha2 hb1 hb2 => ?_⟩
          rw [hrec.2 a b ha1 ha2 hb1 hb2]
          by_cases hgt : 14 - r ≤ min a b
          · have hge : 14 - (r + 1) ≤ min a b := by omega
            simp only [hgt, hge, ↓reduceIte]
          · simp only [hgt, ↓reduceIte]
            rw [hrow.2 a b ha2 hb2]
            simp only [Nat.sub_self, Nat.zero_le, and_true]
            by_cases hcur : 14 - (r + 1) ≤ min a b
            · have hdisj : (a = i0 ∧ i0 ≤ b) ∨ (b = i0 ∧ i0 ≤ a) := by omega
              simp only [hcur, hdisj, ↓reduceIte]
            · have hndisj : ¬((a = i0 ∧ i0 ≤ b) ∨ (b = i0 ∧ i0 ≤ a)) := by omega
              simp only [hcur, hndisj, ↓reduceIte]

private theorem hView_ofFn2 {n : Nat} (f : Fin n → Fin n → Int) (i j : Nat) (hi : i < n) (hj : j < n) :
    DiskCovering.N24.Lower.NativeKernel.hView (Array.ofFn fun a : Fin n => Array.ofFn fun b : Fin n => f a b) i j =
      f ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold DiskCovering.N24.Lower.NativeKernel.hView
  rw [getD_ofFn _ ⟨i, hi⟩ #[], getD_ofFn _ ⟨j, hj⟩ 0]

private theorem runSchurSym14_eq (k : Nat) (M : Array Int) (A B : Array (Array Int))
    (hinv : SymMatEq k M A B) :
    DiskCovering.N24.Lower.NativeKernel.runSchurSym14 k M = DiskCovering.N24.Lower.NativeKernel.runSchur 14 k (A, B) := by
  unfold DiskCovering.N24.Lower.NativeKernel.runSchurSym14 DiskCovering.N24.Lower.NativeKernel.runSchur
  by_cases hk : k < 14
  · simp only [hk, ↓reduceIte]
    have hpEq : M.getD (k * 14 + k) 0 = DiskCovering.N24.Lower.NativeKernel.hView A k k :=
      hinv.2.1 k k (le_refl k) hk (le_refl k) hk
    rw [hpEq]
    cases hp0 : (DiskCovering.N24.Lower.NativeKernel.hView A k k == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < DiskCovering.N24.Lower.NativeKernel.hView A k k
      · simp only [hpos, ↓reduceIte]
        have hcnt : DiskCovering.N24.Lower.NativeKernel.schurSymCountAux M k 14 0 = DiskCovering.N24.Lower.NativeKernel.hActiveCount 14 A B k :=
          schurSymCountAux_eq k hk M A B hinv 14 (le_refl 14) 0
        rw [hcnt]
        let p := DiskCovering.N24.Lower.NativeKernel.hView A k k
        let cnt := DiskCovering.N24.Lower.NativeKernel.hActiveCount 14 A B k
        let rowK := Array.ofFn (n := 14) fun j => M.getD (k * 14 + j.val) 0
        have hrowK : ∀ j, k ≤ j → j < 14 → rowK.getD j 0 = DiskCovering.N24.Lower.NativeKernel.hView A k j := by
          intro j hj1 hj2
          have := getD_ofFn (fun j : Fin 14 => M.getD (k * 14 + j.val) 0) ⟨j, hj2⟩ 0
          dsimp only at this
          rw [this]
          exact hinv.2.1 k j (le_refl k) hk hj1 hj2
        have hupd := schurSymUpdateMat_spec rowK A B k hk p cnt hrowK hinv.2.2.2 hinv.2.2.1
          14 (le_refl 14) M hinv.1 (fun a b ha1 ha2 hb1 hb2 _ =>
            hinv.2.1 a b (by omega) ha2 (by omega) hb2)
        let A' := Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
          DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt i.val j.val
        let B' := Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
          DiskCovering.N24.Lower.NativeKernel.elimB A B k p i.val j.val
        have hinv' : SymMatEq (k + 1) (DiskCovering.N24.Lower.NativeKernel.schurSymUpdateMat rowK k p cnt 14 M) A' B' := by
          refine ⟨hupd.1, ?_, ?_, ?_⟩
          · intro i j hi1 hi2 hj1 hj2
            rw [hupd.2 i j (by omega) hi2 (by omega) hj2]
            simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte]
            exact (hView_ofFn2 (fun a b : Fin 14 => DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt a.val b.val) i j hi2 hj2).symm
          · intro i j hi1 hi2 hj1 hj2
            rw [hView_ofFn2 (fun a b : Fin 14 => DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt a.val b.val) i j hi2 hj2,
                hView_ofFn2 (fun a b : Fin 14 => DiskCovering.N24.Lower.NativeKernel.elimA A B k p cnt a.val b.val) j i hj2 hi2]
            unfold DiskCovering.N24.Lower.NativeKernel.elimA
            have h1 : ¬(i ≤ k) := by omega
            have h2 : ¬(j ≤ k) := by omega
            simp only [h1, h2, Bool.false_or, decide_false]
            by_cases hij : i = j
            · subst hij; rfl
            · have hne1 : (i == j) = false := beq_false_of_ne hij
              have hne2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
              simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
              by_cases hact : (DiskCovering.N24.Lower.NativeKernel.hActive A B k i && DiskCovering.N24.Lower.NativeKernel.hActive A B k j) = true
              · have hact' : (DiskCovering.N24.Lower.NativeKernel.hActive A B k j && DiskCovering.N24.Lower.NativeKernel.hActive A B k i) = true := by
                  rw [Bool.and_comm]; exact hact
                simp only [hact, hact', ↓reduceIte]
                by_cases hlt : i < j
                · have hnlt : ¬(j < i) := by omega
                  simp [hlt, hnlt]
                · have hgt : j < i := by omega
                  simp [hlt, hgt]
              · have hactF : (DiskCovering.N24.Lower.NativeKernel.hActive A B k i && DiskCovering.N24.Lower.NativeKernel.hActive A B k j) = false :=
                  Bool.eq_false_iff.mpr hact
                have hactF' : (DiskCovering.N24.Lower.NativeKernel.hActive A B k j && DiskCovering.N24.Lower.NativeKernel.hActive A B k i) = false := by
                  rw [Bool.and_comm]; exact hactF
                simp only [hactF, hactF', Bool.false_eq_true, ↓reduceIte]
                exact hinv.2.2.1 i j (by omega) hi2 (by omega) hj2
          · intro i j hi1 hi2 hj1 hj2
            rw [hView_ofFn2 (fun a b : Fin 14 => DiskCovering.N24.Lower.NativeKernel.elimB A B k p a.val b.val) i j hi2 hj2]
            unfold DiskCovering.N24.Lower.NativeKernel.elimB
            have h1 : ¬(i ≤ k) := by omega
            have h2 : ¬(j ≤ k) := by omega
            have hBki := hinv.2.2.2 k i (le_refl k) hk (by omega) hi2
            have hBkj := hinv.2.2.2 k j (le_refl k) hk (by omega) hj2
            have hBij := hinv.2.2.2 i j (by omega) hi2 (by omega) hj2
            have hBji := hinv.2.2.2 j i (by omega) hj2 (by omega) hi2
            have hzdiv : Int.ediv 0 p = 0 := Int.zero_ediv p
            simp only [h1, h2, Bool.false_or, decide_false]
            split_ifs <;> simp [hBki, hBkj, hBij, hBji, hzdiv]
        exact runSchurSym14_eq (k + 1) _ A' B' hinv'
      · simp only [hpos, ↓reduceIte]
    · simp only [↓reduceIte]
      have hzr := schurSymZeroRowAux_eq k hk M A B hinv 14 (le_refl 14)
      change (if DiskCovering.N24.Lower.NativeKernel.schurSymZeroRowAux M k 14 = true then DiskCovering.N24.Lower.NativeKernel.runSchurSym14 (k + 1) M else false) =
        (if DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux 14 A B k 14 = true then DiskCovering.N24.Lower.NativeKernel.runSchur 14 (k + 1) (A, B) else false)
      rw [hzr]
      cases DiskCovering.N24.Lower.NativeKernel.checkZeroRowAux 14 A B k 14
      · rfl
      · simp only [↓reduceIte]
        have hinv' : SymMatEq (k + 1) M A B :=
          ⟨hinv.1,
           fun i j hi1 hi2 hj1 hj2 => hinv.2.1 i j (by omega) hi2 (by omega) hj2,
           fun i j hi1 hi2 hj1 hj2 => hinv.2.2.1 i j (by omega) hi2 (by omega) hj2,
           fun i j hi1 hi2 hj1 hj2 => hinv.2.2.2 i j (by omega) hi2 (by omega) hj2⟩
        exact runSchurSym14_eq (k + 1) M A B hinv'
  · simp only [hk, ↓reduceIte]
termination_by 14 - k

private theorem sumRodTerms64Aux_eq (trig : Array (Int × Int))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (htrig : ∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (hscal : ∀ i (hi : i < scal.size), ∀ j (hj : j < scal[i].2.size),
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].1 ∧ scal[i].2[j].1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.1 ∧ scal[i].2[j].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.2 ∧ scal[i].2[j].2.2 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (a b c d e rod : Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let scal64 := scal.map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let eval64 := scal64.map fun m => (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5_64 trig64 a b c d e m.1)
    let eval := scal.map fun m => (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e m.1)
    ∀ r (_hr : r ≤ scal.size) (hi : Int) (lo : UInt64),
      DiskCovering.N24.Lower.NativeKernel.sumRodTerms64Aux eval64 rod r hi lo =
        DiskCovering.N24.Lower.NativeKernel.sumRodTerms eval rod r (DiskCovering.N24.Lower.NativeKernel.i128ToInt hi lo) := by
  intro trig64 scal64 eval64 eval r hr hi lo
  induction r generalizing hi lo with
  | zero => rfl
  | succ r ih =>
      unfold DiskCovering.N24.Lower.NativeKernel.sumRodTerms64Aux DiskCovering.N24.Lower.NativeKernel.sumRodTerms
      dsimp only
      have hsz64 : eval64.size = scal.size := by simp [eval64, scal64]
      have hsz : eval.size = scal.size := by simp [eval]
      have hlt : scal.size - (r + 1) < scal.size := by omega
      let idx := scal.size - (r + 1)
      have hitem64 : eval64.getD (eval64.size - (r + 1)) (#[], (0, 0)) =
          (scal[idx].2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2),
           DiskCovering.N24.Lower.NativeKernel.trigAt5_64 trig64 a b c d e scal[idx].1) := by
        rw [hsz64]; simp [eval64, scal64, idx, Array.getD, hlt]
      have hitem : eval.getD (eval.size - (r + 1)) (#[], (0, 0)) =
          (scal[idx].2, DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e scal[idx].1) := by
        rw [hsz]; simp [eval, idx, Array.getD, hlt]
      rw [hitem64, hitem]
      dsimp only
      have htk := trigAt5_64_eq trig htrig a b c d e scal[idx].1
      let v := scal[idx].2.getD rod (0, 0, 0)
      have hv64 : (scal[idx].2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2)).getD rod (0, 0, 0) =
          (Int64.ofInt v.1, Int64.ofInt v.2.1, Int64.ofInt v.2.2) := by
        by_cases hrod : rod < scal[idx].2.size
        · simp [v, Array.getD, hrod]
        · simp [v, Array.getD, hrod]
      have hvbnd : -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ v.1 ∧ v.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
          -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ v.2.1 ∧ v.2.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
          -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ v.2.2 ∧ v.2.2 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound := by
        by_cases hrod : rod < scal[idx].2.size
        · simp only [v, Array.getD, hrod, ↓reduceDIte]; exact hscal idx hlt rod hrod
        · simp only [v, Array.getD, hrod, ↓reduceDIte]; unfold DiskCovering.N24.Lower.NativeKernel.scalBound; omega
      rw [hv64, htk.1]
      have hrh := roundedHigh64_eq ⟨hvbnd.1, hvbnd.2.1⟩ ⟨hvbnd.2.2.1, hvbnd.2.2.2.1⟩
        ⟨hvbnd.2.2.2.2.1, hvbnd.2.2.2.2.2⟩ ⟨htk.2.1, htk.2.2.1⟩ ⟨htk.2.2.2.1, htk.2.2.2.2⟩
      by_cases hz : (Int64.ofInt v.1 == 0 && Int64.ofInt v.2.1 == 0 && Int64.ofInt v.2.2 == 0) = true
      · simp only [hz, ↓reduceIte]
        have hbSc : DiskCovering.N24.Lower.NativeKernel.scalBound = 10000000000 := rfl
        rw [hbSc] at hvbnd
        have h1 : Int64.ofInt v.1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1
        have h2 : Int64.ofInt v.2.1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).2
        have h3 : Int64.ofInt v.2.2 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hz).2
        have hv1 : v.1 = 0 := by
          have := congrArg Int64.toInt h1; rw [int64_toInt_ofInt_eq (by omega) (by omega)] at this; exact this
        have hv2 : v.2.1 = 0 := by
          have := congrArg Int64.toInt h2; rw [int64_toInt_ofInt_eq (by omega) (by omega)] at this; exact this
        have hv3 : v.2.2 = 0 := by
          have := congrArg Int64.toInt h3; rw [int64_toInt_ofInt_eq (by omega) (by omega)] at this; exact this
        have hterm0 : DiskCovering.N24.Lower.NativeKernel.roundedHigh v (DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e scal[idx].1) = 0 := by
          simp [DiskCovering.N24.Lower.NativeKernel.roundedHigh, hv1, hv2, hv3]
        rw [hterm0, add_zero]
        exact ih (by omega) hi lo
      · have hzF : (Int64.ofInt v.1 == 0 && Int64.ofInt v.2.1 == 0 && Int64.ofInt v.2.2 == 0) = false :=
          Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega), addI64ToI128_eq, hrh]

private theorem checkRods64Aux_eq (trig : Array (Int × Int))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (htrig : ∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (hscal : ∀ i (hi : i < scal.size), ∀ j (hj : j < scal[i].2.size),
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].1 ∧ scal[i].2[j].1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.1 ∧ scal[i].2[j].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.2 ∧ scal[i].2[j].2.2 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (a b c d e : Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let scal64 := scal.map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let eval64 := scal64.map fun m => (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5_64 trig64 a b c d e m.1)
    let eval := scal.map fun m => (m.2, DiskCovering.N24.Lower.NativeKernel.trigAt5 trig a b c d e m.1)
    ∀ r, DiskCovering.N24.Lower.NativeKernel.checkRods64Aux eval64 r = DiskCovering.N24.Lower.NativeKernel.checkRodsAux eval r := by
  intro trig64 scal64 eval64 eval r
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [DiskCovering.N24.Lower.NativeKernel.checkRods64Aux, DiskCovering.N24.Lower.NativeKernel.checkRodsAux, ih]
      have hsz64 : eval64.size = scal.size := by simp [eval64, scal64]
      have hsz : eval.size = scal.size := by simp [eval]
      have hsum := sumRodTerms64Aux_eq trig scal htrig hscal a b c d e (90 - (r + 1)) scal.size (le_refl _) 0 0
      have h0 : DiskCovering.N24.Lower.NativeKernel.i128ToInt 0 0 = 0 := rfl
      rw [h0] at hsum
      rw [hsz64, hsz, hsum]

private theorem checkSymmetricAux_of_symm {n : Nat} (M2D : Array (Array Int))
    (hsym : ∀ i j, i < n → j < n → DiskCovering.N24.Lower.NativeKernel.hView M2D i j = DiskCovering.N24.Lower.NativeKernel.hView M2D j i) :
    ∀ r (_hr : r ≤ n), DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux n M2D r = true := by
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux, ih (by omega), Bool.and_true]
      have hgoJ : ∀ s (_hs : s ≤ n),
          DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux.goJ n M2D (n - (r + 1)) s = true := by
        intro s hs
        induction s with
        | zero => rfl
        | succ s ihs =>
            rw [DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux.goJ, ihs (by omega), Bool.and_true]
            exact beq_iff_eq.mpr (hsym (n - (r + 1)) (n - (s + 1)) (by omega) (by omega))
      exact hgoJ n (le_refl n)

private theorem checkPositive14_eq_runSchurSym14 (M : Array Int) (A : Array (Array Int)) (margin : Int)
    (hposM : 0 < margin) (hMsz : M.size = 196)
    (hMeq : ∀ i j, i < 14 → j < 14 →
      M.getD (i * 14 + j) 0 = if i = j then DiskCovering.N24.Lower.NativeKernel.hView A i j - margin else DiskCovering.N24.Lower.NativeKernel.hView A i j)
    (hAsym : ∀ i j, i < 14 → j < 14 → DiskCovering.N24.Lower.NativeKernel.hView A i j = DiskCovering.N24.Lower.NativeKernel.hView A j i) :
    DiskCovering.N24.Lower.NativeKernel.runSchurSym14 0 M = DiskCovering.N24.Lower.NativeKernel.checkPositive14 A margin := by
  let M2D := Array.ofFn (n := 14) fun i => Array.ofFn (n := 14) fun j =>
    if i.val == j.val then DiskCovering.N24.Lower.NativeKernel.hView A i.val j.val - margin
    else DiskCovering.N24.Lower.NativeKernel.hView A i.val j.val
  have hM2Dview : ∀ i j, i < 14 → j < 14 →
      DiskCovering.N24.Lower.NativeKernel.hView M2D i j =
        if i = j then DiskCovering.N24.Lower.NativeKernel.hView A i j - margin else DiskCovering.N24.Lower.NativeKernel.hView A i j := by
    intro i j hi hj
    have hv2 := hView_ofFn2 (fun a b : Fin 14 =>
      if a.val == b.val then DiskCovering.N24.Lower.NativeKernel.hView A a.val b.val - margin
      else DiskCovering.N24.Lower.NativeKernel.hView A a.val b.val) i j hi hj
    rw [hv2]
    by_cases hij : i = j <;> simp [hij]
  have hM2Dsym : ∀ i j, i < 14 → j < 14 → DiskCovering.N24.Lower.NativeKernel.hView M2D i j = DiskCovering.N24.Lower.NativeKernel.hView M2D j i := by
    intro i j hi hj
    rw [hM2Dview i j hi hj, hM2Dview j i hj hi, hAsym i j hi hj]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hZeroView : ∀ i j, i < 14 → j < 14 → DiskCovering.N24.Lower.NativeKernel.hView (DiskCovering.N24.Lower.NativeKernel.zeroMat 14) i j = 0 := by
    intro i j hi hj
    simp [DiskCovering.N24.Lower.NativeKernel.hView, DiskCovering.N24.Lower.NativeKernel.zeroMat, Array.getD, hi, hj]
  have hinv0 : SymMatEq 0 M M2D (DiskCovering.N24.Lower.NativeKernel.zeroMat 14) := by
    refine ⟨hMsz, ?_, ?_, ?_⟩
    · intro i j _ hi _ hj; rw [hMeq i j hi hj, hM2Dview i j hi hj]
    · intro i j _ hi _ hj; exact hM2Dsym i j hi hj
    · intro i j _ hi _ hj; exact hZeroView i j hi hj
  have hsymCheck : DiskCovering.N24.Lower.NativeKernel.checkSymmetricAux 14 M2D 14 = true :=
    checkSymmetricAux_of_symm M2D hM2Dsym 14 (le_refl 14)
  have hrun := runSchurSym14_eq 0 M M2D (DiskCovering.N24.Lower.NativeKernel.zeroMat 14) hinv0
  unfold DiskCovering.N24.Lower.NativeKernel.checkPositive14
  simp only [hposM, ↓reduceIte]
  rw [hrun]
  exact (Bool.true_and _).symm.trans (congrArg (fun b => b && _) hsymCheck.symm)

private theorem checkTuple5Fast_eq (trig : Array (Int × Int))
    (hess : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (htrig : ∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound)
    (hhess : ∀ i (hi : i < hess.size),
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.1 ∧ hess[i].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.1 ∧ hess[i].2.2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.2 ∧ hess[i].2.2.2 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound)
    (hscal : ∀ i (hi : i < scal.size), ∀ j (hj : j < scal[i].2.size),
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].1 ∧ scal[i].2[j].1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.1 ∧ scal[i].2[j].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.2 ∧ scal[i].2[j].2.2 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound)
    (hsz : cells.size = 14)
    (hrowSz : ∀ i (hi : i < cells.size), cells[i].size = 14)
    (hbnd : ∀ i (hi : i < cells.size), ∀ j (hj : j < cells[i].size),
      ∀ e ∈ cells[i][j], -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound)
    (hsym : ∀ i j, i < 14 → j < 14 → (cells.getD i #[]).getD j [] = (cells.getD j #[]).getD i [])
    (a b c d e : Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let hess64 := hess.map fun m => (m.1, (Int64.ofInt m.2.1, Int64.ofInt m.2.2.1, Int64.ofInt m.2.2.2))
    let scal64 := scal.map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let cells64 := cells.map fun row => row.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    DiskCovering.N24.Lower.NativeKernel.checkTuple5Fast trig64 hess64 scal64 cells64 a b c d e =
      DiskCovering.N24.Lower.NativeKernel.checkTuple5 trig hess scal cells a b c d e := by
  intro trig64 hess64 scal64 cells64
  unfold DiskCovering.N24.Lower.NativeKernel.checkTuple5Fast DiskCovering.N24.Lower.NativeKernel.checkTuple5
  dsimp only
  have hv := evalModeValues64_eq trig hess htrig hhess a b c d e
  let v64 := DiskCovering.N24.Lower.NativeKernel.evalModeValues64 trig64 hess64 a b c d e
  let v := DiskCovering.N24.Lower.NativeKernel.evalModeValues trig hess a b c d e
  let A := DiskCovering.N24.Lower.NativeKernel.evalMatrixTable cells v
  let M := DiskCovering.N24.Lower.NativeKernel.buildSymMat14 v64 cells64 DiskCovering.N24.Lower.NativeKernel.safety
  have hbuild := buildSymMat14Aux_spec v64 v hv.2 cells hsz hrowSz hbnd hsym DiskCovering.N24.Lower.NativeKernel.safety
    14 (le_refl 14) (Array.replicate 196 0) (by simp)
  have hAview : ∀ i j, i < 14 → j < 14 →
      DiskCovering.N24.Lower.NativeKernel.hView A i j = DiskCovering.N24.Lower.NativeKernel.evalCell v ((cells.getD i #[]).getD j []) := by
    intro i j hi hj
    have hisz : i < cells.size := by omega
    have hjsz : j < cells[i].size := by rw [hrowSz i hisz]; exact hj
    simp [A, DiskCovering.N24.Lower.NativeKernel.evalMatrixTable, DiskCovering.N24.Lower.NativeKernel.hView, Array.getD, hisz, hjsz]
  have hpos := checkPositive14_eq_runSchurSym14 M A DiskCovering.N24.Lower.NativeKernel.safety
    (by unfold DiskCovering.N24.Lower.NativeKernel.safety; omega) hbuild.1
    (fun i j hi hj => by
      have h1 := hbuild.2 i j hi hj
      simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at h1
      dsimp only [M, DiskCovering.N24.Lower.NativeKernel.buildSymMat14]
      rw [h1, hAview i j hi hj])
    (fun i j hi hj => by rw [hAview i j hi hj, hAview j i hj hi, hsym i j hi hj])
  rw [hpos, checkRods64Aux_eq trig scal htrig hscal a b c d e 90]

private theorem all_ofFn_eq_true {α : Type} {n : Nat} {f : Fin n → α} {p : α → Bool}
    (h : (Array.ofFn f).all p = true) (i : Fin n) : p (f i) = true := by
  have h1 := Array.all_eq_true.mp h i.val (by simp [i.isLt])
  simpa using h1

private theorem checkInputsBounded_spec {trig : Array (Int × Int)}
    {hess : Array ((Nat × Nat × Nat) × (Int × Int × Int))}
    {scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int))}
    {cells : Array (Array (List (Nat × Int)))}
    (h : DiskCovering.N24.Lower.NativeKernel.checkInputsBounded trig hess scal cells = true) :
    (∀ i (hi : i < trig.size),
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].1 ∧ trig[i].1 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound ∧
      -DiskCovering.N24.Lower.NativeKernel.trigBound ≤ trig[i].2 ∧ trig[i].2 ≤ DiskCovering.N24.Lower.NativeKernel.trigBound) ∧
    (∀ i (hi : i < hess.size),
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.1 ∧ hess[i].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.1 ∧ hess[i].2.2.1 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound ∧
      -DiskCovering.N24.Lower.NativeKernel.hessBound ≤ hess[i].2.2.2 ∧ hess[i].2.2.2 ≤ DiskCovering.N24.Lower.NativeKernel.hessBound) ∧
    (∀ i (hi : i < scal.size), ∀ j (hj : j < scal[i].2.size),
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].1 ∧ scal[i].2[j].1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.1 ∧ scal[i].2[j].2.1 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound ∧
      -DiskCovering.N24.Lower.NativeKernel.scalBound ≤ scal[i].2[j].2.2 ∧ scal[i].2[j].2.2 ≤ DiskCovering.N24.Lower.NativeKernel.scalBound) ∧
    cells.size = 14 ∧
    (∀ i (hi : i < cells.size), cells[i].size = 14) ∧
    (∀ i (hi : i < cells.size), ∀ j (hj : j < cells[i].size),
      ∀ e ∈ cells[i][j], -DiskCovering.N24.Lower.NativeKernel.coeffBound ≤ e.2 ∧ e.2 ≤ DiskCovering.N24.Lower.NativeKernel.coeffBound) ∧
    (∀ i j, i < 14 → j < 14 → (cells.getD i #[]).getD j [] = (cells.getD j #[]).getD i []) := by
  unfold DiskCovering.N24.Lower.NativeKernel.checkInputsBounded at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ht, hh⟩, hs⟩, hcsz⟩, hcr⟩, hcsym⟩ := h
  refine ⟨?_, ?_, ?_, hcsz, ?_, ?_, ?_⟩
  · intro i hi
    have := Array.all_eq_true.mp ht i hi
    simp only [Bool.and_eq_true] at this
    exact ⟨(inAbsBound_spec this.1).1, (inAbsBound_spec this.1).2,
           (inAbsBound_spec this.2).1, (inAbsBound_spec this.2).2⟩
  · intro i hi
    have := Array.all_eq_true.mp hh i hi
    simp only [Bool.and_eq_true] at this
    exact ⟨(inAbsBound_spec this.1.1).1, (inAbsBound_spec this.1.1).2,
           (inAbsBound_spec this.1.2).1, (inAbsBound_spec this.1.2).2,
           (inAbsBound_spec this.2).1, (inAbsBound_spec this.2).2⟩
  · intro i hi j hj
    have h1 := Array.all_eq_true.mp hs i hi
    have h2 := Array.all_eq_true.mp h1 j hj
    simp only [Bool.and_eq_true] at h2
    exact ⟨(inAbsBound_spec h2.1.1).1, (inAbsBound_spec h2.1.1).2,
           (inAbsBound_spec h2.1.2).1, (inAbsBound_spec h2.1.2).2,
           (inAbsBound_spec h2.2).1, (inAbsBound_spec h2.2).2⟩
  · intro i hi
    have h1 := Array.all_eq_true.mp hcr i hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  · intro i hi j hj e he
    have h1 := Array.all_eq_true.mp hcr i hi
    simp only [Bool.and_eq_true] at h1
    have h2 := Array.all_eq_true.mp h1.2 j hj
    exact inAbsBound_spec (List.all_eq_true.mp h2 e he)
  · intro i j hi hj
    have h1 := all_ofFn_eq_true hcsym ⟨i, hi⟩
    have h2 := all_ofFn_eq_true h1 ⟨j, hj⟩
    simpa [id, beq_iff_eq] using h2

private theorem checkRowFastJ_eq (trig : Array (Int × Int))
    (hess : Array ((Nat × Nat × Nat) × (Int × Int × Int)))
    (scal : Array ((Nat × Nat × Nat) × Array (Int × Int × Int)))
    (cells : Array (Array (List (Nat × Int))))
    (hb : DiskCovering.N24.Lower.NativeKernel.checkInputsBounded trig hess scal cells = true) (a : Nat) :
    let trig64 := trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let hess64 := hess.map fun m => (m.1, (Int64.ofInt m.2.1, Int64.ofInt m.2.2.1, Int64.ofInt m.2.2.2))
    let scal64 := scal.map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let cells64 := cells.map fun row => row.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    DiskCovering.N24.Lower.NativeKernel.checkRowFastJ trig64 hess64 scal64 cells64 a 15 =
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ trig hess scal cells a 15 := by
  obtain ⟨ht, hh, hs, hsz, hrowSz, hcb, hsym⟩ := checkInputsBounded_spec hb
  intro trig64 hess64 scal64 cells64
  have hM : ∀ b c d r, DiskCovering.N24.Lower.NativeKernel.checkRowFastM trig64 hess64 scal64 cells64 a b c d r =
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopM trig hess scal cells a b c d r := by
    intro b c d r; induction r with
    | zero => rfl
    | succ r ih =>
        rw [DiskCovering.N24.Lower.NativeKernel.checkRowFastM, DiskCovering.N24.Lower.NativeKernel.checkRowLoopM, ih,
          checkTuple5Fast_eq trig hess scal cells ht hh hs hsz hrowSz hcb hsym]
  have hL : ∀ b c r, DiskCovering.N24.Lower.NativeKernel.checkRowFastL trig64 hess64 scal64 cells64 a b c r =
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopL trig hess scal cells a b c r := by
    intro b c r; induction r with
    | zero => rfl
    | succ r ih => rw [DiskCovering.N24.Lower.NativeKernel.checkRowFastL, DiskCovering.N24.Lower.NativeKernel.checkRowLoopL, ih, hM]
  have hK : ∀ b r, DiskCovering.N24.Lower.NativeKernel.checkRowFastK trig64 hess64 scal64 cells64 a b r =
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopK trig hess scal cells a b r := by
    intro b r; induction r with
    | zero => rfl
    | succ r ih => rw [DiskCovering.N24.Lower.NativeKernel.checkRowFastK, DiskCovering.N24.Lower.NativeKernel.checkRowLoopK, ih, hL]
  have hJ : ∀ r, DiskCovering.N24.Lower.NativeKernel.checkRowFastJ trig64 hess64 scal64 cells64 a r =
      DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ trig hess scal cells a r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => rw [DiskCovering.N24.Lower.NativeKernel.checkRowFastJ, DiskCovering.N24.Lower.NativeKernel.checkRowLoopJ, ih, hK]
  exact hJ 15

theorem bernsteinAllFast_sound (s : Source)
    (h : DiskCovering.N24.Lower.NativeKernel.bernsteinAllFast s.trig (packHessian s) (packScalar s) (prepareCells s) = true) :
    ∀ i : Anchor, row s i = true := by
  unfold DiskCovering.N24.Lower.NativeKernel.bernsteinAllFast at h
  cases hb : DiskCovering.N24.Lower.NativeKernel.checkInputsBounded s.trig (packHessian s) (packScalar s) (prepareCells s)
  · simp [hb] at h
  · simp only [hb, ↓reduceIte] at h
    let trig64 := s.trig.map fun p => (Int64.ofInt p.1, Int64.ofInt p.2)
    let hess64 := (packHessian s).map fun m => (m.1, (Int64.ofInt m.2.1, Int64.ofInt m.2.2.1, Int64.ofInt m.2.2.2))
    let scal64 := (packScalar s).map fun m => (m.1, m.2.map fun r => (Int64.ofInt r.1, Int64.ofInt r.2.1, Int64.ofInt r.2.2))
    let cells64 := (prepareCells s).map fun row => row.map fun cell => (cell.map fun e => (e.1, Int64.ofInt e.2)).toArray
    have hgo : ∀ r (_hr : r ≤ 15),
        DiskCovering.N24.Lower.NativeKernel.bernsteinAllFast.goA trig64 hess64 scal64 cells64 r = true →
        ∀ a, 15 - r ≤ a → a < 15 → DiskCovering.N24.Lower.NativeKernel.checkRowFastJ trig64 hess64 scal64 cells64 a 15 = true := by
      intro r hr hok
      induction r with
      | zero => intro a h1 h2; omega
      | succ r ih =>
          rw [DiskCovering.N24.Lower.NativeKernel.bernsteinAllFast.goA, Bool.and_eq_true] at hok
          intro a h1 h2
          by_cases heq : a = 15 - (r + 1)
          · subst heq; exact hok.1
          · exact ih (by omega) hok.2 a (by omega) h2
    intro i
    rw [← bernsteinRowNative_eq_row]
    unfold DiskCovering.N24.Lower.NativeKernel.bernsteinRowNative
    rw [← checkRowFastJ_eq s.trig (packHessian s) (packScalar s) (prepareCells s) hb i.val]
    exact hgo 15 (le_refl 15) h i.val (by omega) i.isLt

end DiskCovering.N24.Lower.Candidate.Bernstein
