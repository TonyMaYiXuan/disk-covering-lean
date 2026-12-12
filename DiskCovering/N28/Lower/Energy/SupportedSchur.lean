module

public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.N28.Lower.NativeKernel

@[expose] public section

/-! Check the form on its used sites in their original order. The recovery
check binds the compressed terms to the original labeled form. -/

namespace DiskCovering.N28.Lower.Energy.Area.SupportedSchur
open Geometry.Basic (cross length)
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N28.Lower

def sites {n : Nat} : Atom n → List (Fin n)
  | .norm i => [i]
  | .rod i j | .cross i j => [i, j]

def index {n : Nat} (support : List (Fin n)) (i : Fin n) :
    Option (Fin support.length) :=
  let k := support.idxOf i
  if h : k < support.length then some ⟨k, h⟩ else none

def restrict {n : Nat} (support : List (Fin n)) :
    Atom n → Option (Atom support.length)
  | .norm i => do return .norm (← index support i)
  | .rod i j => do return .rod (← index support i) (← index support j)
  | .cross i j => do return .cross (← index support i) (← index support j)

def restrictTerms {n : Nat} (support : List (Fin n)) (terms : Terms n) :
    Option (Terms support.length) :=
  terms.mapM fun (weight, atom) => do return (weight, ← restrict support atom)

def usedSites {n : Nat} (terms : Terms n) : List (Fin n) :=
  let used := terms.flatMap fun (_, atom) => sites atom
  (List.finRange n).filter (used.contains ·)

def encodeTerm {n : Nat} (item : ℚ × Atom n) : UInt8 × Nat × Nat × Int × Nat :=
  match item.2 with
  | .norm a => (0, a.val, 0, item.1.num, item.1.den)
  | .rod a b => (1, a.val, b.val, item.1.num, item.1.den)
  | .cross a b => (2, a.val, b.val, item.1.num, item.1.den)

private theorem getD_ofFn {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem getD_replicate {n : Nat} {α : Type} (v d : α) (i : Fin n) :
    (Array.replicate n v).getD i.val d = v := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private theorem hView_hOfMatrix_eq {n : Nat} (M : HMat n) (i j : Fin n) :
    hView (hOfMatrix M) i j = M i j := by
  simp only [hView, hOfMatrix, getD_ofFn]

private theorem buildSchurTables_fold {n : Nat} (M : Nat) (ts : Terms n)
    (st : HTable × HTable) :
    (ts.map encodeTerm).foldl (fun st item =>
      let (tag, a, b, num, den) := item
      let h : Int := num * Int.ofNat (M / den)
      if tag == 0 then
        (NativeKernel.hAdd st.1 a a (2 * h), st.2)
      else if tag == 1 then
        let A1 := NativeKernel.hAdd st.1 a a (2 * h)
        let A2 := NativeKernel.hAdd A1 b b (2 * h)
        let A3 := NativeKernel.hAdd A2 a b (-(2 * h))
        let A4 := NativeKernel.hAdd A3 b a (-(2 * h))
        (A4, st.2)
      else
        let B1 := NativeKernel.hAdd st.2 a b h
        let B2 := NativeKernel.hAdd B1 b a (-h)
        (st.1, B2)) st =
      buildTablesAux M ts st := by
  induction ts generalizing st with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨q, a⟩
    cases a with
    | norm i =>
      change (rest.map encodeTerm).foldl _ _ = buildTablesAux M rest (addAtom M st (q, .norm i))
      exact ih _
    | rod i j =>
      change (rest.map encodeTerm).foldl _ _ = buildTablesAux M rest (addAtom M st (q, .rod i j))
      exact ih _
    | cross i j =>
      change (rest.map encodeTerm).foldl _ _ = buildTablesAux M rest (addAtom M st (q, .cross i j))
      exact ih _

private theorem buildSchurTables_eq {n : Nat} (M : Nat) (ts : Terms n) :
    NativeKernel.buildSchurTables n M (ts.map encodeTerm) =
      buildTablesAux M ts (hZero n, hZero n) :=
  buildSchurTables_fold M ts (hZero n, hZero n)

private theorem allZeroTail_iff (ak bk : Array Int) (j n : Nat) :
    NativeKernel.allZeroTail ak bk j n = true ↔
      ∀ m, j ≤ m → m < n → ak.getD m 0 = 0 ∧ bk.getD m 0 = 0 := by
  unfold NativeKernel.allZeroTail
  split
  · rename_i hjn
    split
    · rename_i hzero
      rw [allZeroTail_iff ak bk (j + 1) n]
      simp only [Bool.and_eq_true, beq_iff_eq] at hzero
      constructor
      · intro hrest m hjm hmn
        rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
        · exact hzero
        · exact hrest m hlt hmn
      · intro hall m hjm hmn
        exact hall m (Nat.le_of_lt hjm) hmn
    · rename_i hnz
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨j, Nat.le_refl _, hjn, fun h => hnz ?_⟩
      simp [h]
  · rename_i hge
    simp only [true_iff]
    intro m hjm hmn
    omega
termination_by n - j

private theorem countActiveTail_eq (ak bk : Array Int) (j n acc : Nat) :
    NativeKernel.countActiveTail ak bk j n acc =
      acc + ((List.finRange n).filter (fun m : Fin n =>
        decide (j ≤ m.val) && (ak.getD m.val 0 != 0 || bk.getD m.val 0 != 0))).length := by
  unfold NativeKernel.countActiveTail
  split
  · rename_i hjn
    rw [countActiveTail_eq ak bk (j + 1) n]
    let p : Fin n → Bool := fun m =>
      decide (j ≤ m.val) && (ak.getD m.val 0 != 0 || bk.getD m.val 0 != 0)
    let q : Fin n → Bool := fun m =>
      decide (j + 1 ≤ m.val) && (ak.getD m.val 0 != 0 || bk.getD m.val 0 != 0)
    have hsplit : ((List.finRange n).filter p).length =
        (if ak.getD j 0 != 0 || bk.getD j 0 != 0 then 1 else 0) +
        ((List.finRange n).filter q).length := by
      have hlen : ∀ (l : List (Fin n)), l.Nodup → (⟨j, hjn⟩ : Fin n) ∈ l →
          (l.filter p).length =
            (if ak.getD j 0 != 0 || bk.getD j 0 != 0 then 1 else 0) + (l.filter q).length := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons a as ih =>
          have hnd' := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hp : p ⟨j, hjn⟩ = (ak.getD j 0 != 0 || bk.getD j 0 != 0) := by
              simp [p]
            have hq : q ⟨j, hjn⟩ = false := by
              simp [q]
            have heq : as.filter p = as.filter q := by
              apply List.filter_congr
              intro b hb
              have hne : b.val ≠ j := fun h =>
                hnd'.1 (by rwa [show (⟨j, hjn⟩ : Fin n) = b from Fin.ext h.symm])
              simp only [p, q]
              congr 1
              exact decide_eq_decide.mpr (by omega)
            simp only [List.filter_cons, hp, hq, heq]
            cases ak.getD j 0 != 0 || bk.getD j 0 != 0 with
            | false => simp
            | true => simp; omega
          · have hne : a.val ≠ j := fun h =>
              hnd'.1 (by rwa [show a = ⟨j, hjn⟩ from Fin.ext h])
            have hpa : p a = q a := by
              simp only [p, q]
              congr 1
              exact decide_eq_decide.mpr (by omega)
            simp only [List.filter_cons, hpa]
            cases q a with
            | false => simp [ih hnd'.2 hmem']
            | true => simp [ih hnd'.2 hmem']; omega
      exact hlen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange ⟨j, hjn⟩)
    change (if ak.getD j 0 != 0 || bk.getD j 0 != 0 then acc + 1 else acc) +
        ((List.finRange n).filter q).length = acc + ((List.finRange n).filter p).length
    rw [hsplit]
    cases ak.getD j 0 != 0 || bk.getD j 0 != 0 with
    | false => simp
    | true => simp; omega
  · rename_i hge
    have hempty : (List.finRange n).filter (fun m : Fin n =>
        decide (j ≤ m.val) && (ak.getD m.val 0 != 0 || bk.getD m.val 0 != 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m _
      have : ¬(j ≤ m.val) := by omega
      simp [this]
    rw [hempty]
    simp
termination_by n - j

private theorem elimRowA_get {n : Nat} (A B : HTable) (k : Fin n) (p : Int) (cnt : Nat)
    (i j : Fin n) :
    hView (Array.ofFn (n := n) fun r =>
      NativeKernel.elimRowA n A (A.getD k.val #[]) (B.getD k.val #[]) k.val p cnt r.val) i j =
      elimA (hView A) (hView B) k p cnt i j := by
  have hget : hView (Array.ofFn (n := n) fun r =>
      NativeKernel.elimRowA n A (A.getD k.val #[]) (B.getD k.val #[]) k.val p cnt r.val) i j =
      (NativeKernel.elimRowA n A (A.getD k.val #[]) (B.getD k.val #[]) k.val p cnt i.val).getD j.val 0 := by
    simp only [hView, getD_ofFn]
  rw [hget]
  unfold NativeKernel.elimRowA elimA hActive hView
  dsimp only
  by_cases hik : i.val ≤ k.val
  · rw [ite_eq_left hik, getD_replicate, ite_eq_left (Or.inl hik)]
  · have hki : k.val < i.val := by omega
    rw [ite_eq_right hik]
    cases hzeroI : ((A.getD k.val #[]).getD i.val 0 == 0 && (B.getD k.val #[]).getD i.val 0 == 0)
    · rw [ite_eq_right Bool.false_ne_true, getD_ofFn]
      have hactI : ((A.getD k.val #[]).getD i.val 0 != 0 || (B.getD k.val #[]).getD i.val 0 != 0) = true := by
        cases h1 : (A.getD k.val #[]).getD i.val 0 == 0 <;>
          cases h2 : (B.getD k.val #[]).getD i.val 0 == 0 <;>
          simp_all [bne]
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, ite_true, or_true]
      · have hkj : k.val < j.val := by omega
        by_cases hij : i = j
        · subst hij
          simp only [hjk, or_self, ite_false, beq_self_eq_true, ite_true, hki, decide_true,
            Bool.true_and, hactI]
        · have hji : (j.val == i.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
          simp only [hjk, hik, or_self, ite_false, hji, Bool.false_eq_true, hij, hki, hkj,
            decide_true, Bool.true_and, hactI]
    · rw [ite_eq_left rfl, getD_ofFn]
      have hzero : (A.getD k.val #[]).getD i.val 0 = 0 ∧ (B.getD k.val #[]).getD i.val 0 = 0 := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hzeroI
      have hnoActI : ((A.getD k.val #[]).getD i.val 0 != 0 || (B.getD k.val #[]).getD i.val 0 != 0) = false := by
        simp only [hzero.1, hzero.2, bne_self_eq_false, Bool.or_self]
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, ite_true, or_true]
      · by_cases hij : i = j
        · subst hij
          simp only [hjk, or_self, ite_false, ite_true, hnoActI, Bool.and_false,
            Bool.false_eq_true]
        · simp only [hjk, hik, or_self, ite_false, hij, hnoActI, Bool.and_false, Bool.false_and,
            Bool.false_eq_true]

private theorem elimRowB_get {n : Nat} (A B : HTable) (k : Fin n) (p : Int) (i j : Fin n) :
    hView (Array.ofFn (n := n) fun r =>
      NativeKernel.elimRowB n B (A.getD k.val #[]) (B.getD k.val #[]) k.val p r.val) i j =
      elimB (hView A) (hView B) k p i j := by
  have hget : hView (Array.ofFn (n := n) fun r =>
      NativeKernel.elimRowB n B (A.getD k.val #[]) (B.getD k.val #[]) k.val p r.val) i j =
      (NativeKernel.elimRowB n B (A.getD k.val #[]) (B.getD k.val #[]) k.val p i.val).getD j.val 0 := by
    simp only [hView, getD_ofFn]
  rw [hget]
  unfold NativeKernel.elimRowB elimB hActive hView
  dsimp only
  by_cases hik : i.val ≤ k.val
  · rw [ite_eq_left hik, getD_replicate, ite_eq_left (Or.inl hik)]
  · have hki : k.val < i.val := by omega
    rw [ite_eq_right hik]
    cases hzeroI : ((A.getD k.val #[]).getD i.val 0 == 0 && (B.getD k.val #[]).getD i.val 0 == 0)
    · rw [ite_eq_right Bool.false_ne_true, getD_ofFn]
      have hactI : ((A.getD k.val #[]).getD i.val 0 != 0 || (B.getD k.val #[]).getD i.val 0 != 0) = true := by
        cases h1 : (A.getD k.val #[]).getD i.val 0 == 0 <;>
          cases h2 : (B.getD k.val #[]).getD i.val 0 == 0 <;>
          simp_all [bne]
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, decide_true, Bool.true_or, ite_true, or_true]
      · have hkj : k.val < j.val := by omega
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, Bool.or_true, ite_true, hik, or_self, ite_false]
        · have hji : (j.val == i.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
          simp only [hjk, decide_false, hji, Bool.or_self, Bool.false_eq_true, ite_false, hik,
            or_self, hij, hki, hkj, decide_true, Bool.true_and, hactI]
    · rw [ite_eq_left rfl, getD_ofFn]
      have hzero : (A.getD k.val #[]).getD i.val 0 = 0 ∧ (B.getD k.val #[]).getD i.val 0 = 0 := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hzeroI
      have hnoActI : ((A.getD k.val #[]).getD i.val 0 != 0 || (B.getD k.val #[]).getD i.val 0 != 0) = false := by
        simp only [hzero.1, hzero.2, bne_self_eq_false, Bool.or_self]
      by_cases hjk : j.val ≤ k.val
      · simp only [hjk, decide_true, Bool.true_or, ite_true, or_true]
      · by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, Bool.or_true, ite_true, hik, or_self, ite_false]
        · have hji : (j.val == i.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
          simp only [hjk, decide_false, hji, Bool.or_self, Bool.false_eq_true, ite_false, hik,
            or_self, hij, hnoActI, Bool.and_false, Bool.false_and]

private theorem runSchur_eq {n : Nat} (k : Nat) (st st' : HTable × HTable)
    (hA : ∀ i j : Fin n, hView st.1 i j = hView st'.1 i j)
    (hB : ∀ i j : Fin n, hView st.2 i j = hView st'.2 i j) :
    NativeKernel.runSchur n k st = DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur (n := n) k st' := by
  unfold NativeKernel.runSchur DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    have hp : (st.1.getD k #[]).getD k 0 = hView st'.1 ⟨k, hk⟩ ⟨k, hk⟩ := hA ⟨k, hk⟩ ⟨k, hk⟩
    rw [hp]
    by_cases hp0 : hView st'.1 ⟨k, hk⟩ ⟨k, hk⟩ == 0
    · simp only [hp0, ↓reduceIte]
      have hall : NativeKernel.allZeroTail (st.1.getD k #[]) (st.2.getD k #[]) (k + 1) n =
          (List.finRange n).all (fun j =>
            if k < j.val then hView st'.1 ⟨k, hk⟩ j == 0 && hView st'.2 ⟨k, hk⟩ j == 0 else true) := by
        rw [Bool.eq_iff_iff, allZeroTail_iff, List.all_eq_true]
        constructor
        · intro h j _
          by_cases hkj : k < j.val
          · have h0 := h j.val hkj j.isLt
            have hAj : hView st'.1 ⟨k, hk⟩ j = 0 := (hA ⟨k, hk⟩ j).symm.trans h0.1
            have hBj : hView st'.2 ⟨k, hk⟩ j = 0 := (hB ⟨k, hk⟩ j).symm.trans h0.2
            simp [hkj, hAj, hBj]
          · simp [hkj]
        · intro h m hkm hmn
          have hkm' : k < m := by omega
          have hj := h ⟨m, hmn⟩ (List.mem_finRange _)
          simp only [hkm', ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hj
          have hAj : (st.1.getD k #[]).getD m 0 = hView st'.1 ⟨k, hk⟩ ⟨m, hmn⟩ := hA ⟨k, hk⟩ ⟨m, hmn⟩
          have hBj : (st.2.getD k #[]).getD m 0 = hView st'.2 ⟨k, hk⟩ ⟨m, hmn⟩ := hB ⟨k, hk⟩ ⟨m, hmn⟩
          exact ⟨hAj.trans hj.1, hBj.trans hj.2⟩
      rw [hall]
      split
      · exact runSchur_eq (k + 1) st st' hA hB
      · rfl
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < hView st'.1 ⟨k, hk⟩ ⟨k, hk⟩
      · simp only [hpos, ↓reduceIte]
        have hcnt : NativeKernel.countActiveTail (st.1.getD k #[]) (st.2.getD k #[]) (k + 1) n 0 =
            hActiveCount (hView st'.1) (hView st'.2) ⟨k, hk⟩ := by
          rw [countActiveTail_eq, Nat.zero_add]
          unfold hActiveCount hActive
          congr 1
          apply List.filter_congr
          intro j _
          have hAj : (st.1.getD k #[]).getD j.val 0 = hView st'.1 ⟨k, hk⟩ j := hA ⟨k, hk⟩ j
          have hBj : (st.2.getD k #[]).getD j.val 0 = hView st'.2 ⟨k, hk⟩ j := hB ⟨k, hk⟩ j
          rw [hAj, hBj]
          rfl
        rw [hcnt]
        apply runSchur_eq (k + 1)
        · intro i j
          rw [elimRowA_get st.1 st.2 ⟨k, hk⟩, hView_hOfMatrix_eq]
          have hAfun : hView (n := n) st.1 = hView (n := n) st'.1 := funext fun r => funext (hA r)
          have hBfun : hView (n := n) st.2 = hView (n := n) st'.2 := funext fun r => funext (hB r)
          rw [hAfun, hBfun]
        · intro i j
          rw [elimRowB_get st.1 st.2 ⟨k, hk⟩, hView_hOfMatrix_eq]
          have hAfun : hView (n := n) st.1 = hView (n := n) st'.1 := funext fun r => funext (hA r)
          have hBfun : hView (n := n) st.2 = hView (n := n) st'.2 := funext fun r => funext (hB r)
          rw [hAfun, hBfun]
      · simp [hpos]
  · simp [hk]
termination_by n - k

private theorem nativeCheck_eq {n : Nat} (ts : Terms n) :
    NativeKernel.runSchur n 0
      (NativeKernel.buildSchurTables n (commonDen ts * (2 ^ 32)) (ts.map encodeTerm)) =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check ts := by
  unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.check
  rw [buildSchurTables_eq]
  exact runSchur_eq 0 _ _ (fun _ _ => rfl) (fun _ _ => rfl)

private def UpperEq (n k : Nat) (A B A' B' : HTable) : Prop :=
  A.size = n ∧ B.size = n ∧
  (∀ i < n, (A.getD i #[]).size = n ∧ (B.getD i #[]).size = n) ∧
  (∀ i j, k ≤ i → i ≤ j → j < n → (A.getD i #[]).getD j 0 = (A'.getD i #[]).getD j 0) ∧
  (∀ i j, k ≤ i → i < j → j < n → (B.getD i #[]).getD j 0 = (B'.getD i #[]).getD j 0)

private theorem array_getD_set {α : Type} (arr : Array α) (idx i : Nat) (v d : α)
    (hidx : idx < arr.size) :
    (arr.set idx v).getD i d = if i = idx then v else arr.getD i d := by
  by_cases hi : i = idx
  · subst hi
    simp [Array.getD_eq_getD_getElem?, hidx]
  · simp [Array.getD_eq_getD_getElem?, hi, Array.getElem?_set_ne hidx (Ne.symm hi)]

private theorem hAdd_sizes (n : Nat) (t : HTable) (a b : Nat) (v : Int)
    (ht : t.size = n) (hrows : ∀ i < n, (t.getD i #[]).size = n) :
    (NativeKernel.hAdd t a b v).size = n ∧
      ∀ i < n, ((NativeKernel.hAdd t a b v).getD i #[]).size = n := by
  unfold NativeKernel.hAdd
  split
  · rename_i ha
    dsimp only
    split
    · rename_i hb
      refine ⟨by simpa using ht, ?_⟩
      intro i hi
      rw [array_getD_set t a i _ #[] ha]
      split
      · rename_i hia
        subst hia
        have hrow := hrows i hi
        simpa [Array.getD_eq_getD_getElem?, ha] using hrow
      · exact hrows i hi
    · exact ⟨ht, hrows⟩
  · exact ⟨ht, hrows⟩

private theorem buildSchurTables_sizes (n M : Nat)
    (items : List (UInt8 × Nat × Nat × Int × Nat)) :
    let st := NativeKernel.buildSchurTables n M items
    st.1.size = n ∧ st.2.size = n ∧
      ∀ i < n, (st.1.getD i #[]).size = n ∧ (st.2.getD i #[]).size = n := by
  have hfold : ∀ (l : List (UInt8 × Nat × Nat × Int × Nat)) (st : HTable × HTable),
      st.1.size = n → st.2.size = n →
      (∀ i < n, (st.1.getD i #[]).size = n ∧ (st.2.getD i #[]).size = n) →
      let res := l.foldl (fun st item =>
        let (tag, a, b, num, den) := item
        let h : Int := num * Int.ofNat (M / den)
        if tag == 0 then
          (NativeKernel.hAdd st.1 a a (2 * h), st.2)
        else if tag == 1 then
          let A1 := NativeKernel.hAdd st.1 a a (2 * h)
          let A2 := NativeKernel.hAdd A1 b b (2 * h)
          let A3 := NativeKernel.hAdd A2 a b (-(2 * h))
          let A4 := NativeKernel.hAdd A3 b a (-(2 * h))
          (A4, st.2)
        else
          let B1 := NativeKernel.hAdd st.2 a b h
          let B2 := NativeKernel.hAdd B1 b a (-h)
          (st.1, B2)) st
      res.1.size = n ∧ res.2.size = n ∧
        ∀ i < n, (res.1.getD i #[]).size = n ∧ (res.2.getD i #[]).size = n := by
    intro l
    induction l with
    | nil => intro st h1 h2 hr; exact ⟨h1, h2, hr⟩
    | cons item rest ih =>
      intro st h1 h2 hr
      rcases item with ⟨tag, a, b, num, den⟩
      dsimp only [List.foldl_cons]
      let h : Int := num * Int.ofNat (M / den)
      have hr1 : ∀ i < n, (st.1.getD i #[]).size = n := fun i hi => (hr i hi).1
      have hr2 : ∀ i < n, (st.2.getD i #[]).size = n := fun i hi => (hr i hi).2
      split
      · have hA := hAdd_sizes n st.1 a a (2 * h) h1 hr1
        exact ih _ hA.1 h2 (fun i hi => ⟨hA.2 i hi, hr2 i hi⟩)
      · split
        · have hA1 := hAdd_sizes n st.1 a a (2 * h) h1 hr1
          have hA2 := hAdd_sizes n _ b b (2 * h) hA1.1 hA1.2
          have hA3 := hAdd_sizes n _ a b (-(2 * h)) hA2.1 hA2.2
          have hA4 := hAdd_sizes n _ b a (-(2 * h)) hA3.1 hA3.2
          exact ih _ hA4.1 h2 (fun i hi => ⟨hA4.2 i hi, hr2 i hi⟩)
        · have hB1 := hAdd_sizes n st.2 a b h h2 hr2
          have hB2 := hAdd_sizes n _ b a (-h) hB1.1 hB1.2
          exact ih _ h1 hB2.1 (fun i hi => ⟨hr1 i hi, hB2.2 i hi⟩)
  unfold NativeKernel.buildSchurTables
  apply hfold items (NativeKernel.hZero n, NativeKernel.hZero n)
  · simp [NativeKernel.hZero]
  · simp [NativeKernel.hZero]
  · intro i hi
    simp [NativeKernel.hZero, Array.getD_eq_getD_getElem?, hi]

private theorem collectActive_spec (ak bk : Array Int) (j n : Nat) (acc : Array Nat)
    (hacc_lt : ∀ p < acc.size, acc[p]! < j)
    (hacc_inc : ∀ p q (hpq : p < q) (hq : q < acc.size), acc[p]'(Nat.lt_trans hpq hq) < acc[q]) :
    (NativeKernel.collectActive ak bk j n acc).size = NativeKernel.countActiveTail ak bk j n acc.size ∧
    (∀ p q (hpq : p < q) (hq : q < (NativeKernel.collectActive ak bk j n acc).size),
      (NativeKernel.collectActive ak bk j n acc)[p]'(Nat.lt_trans hpq hq) <
        (NativeKernel.collectActive ak bk j n acc)[q]) ∧
    (∀ x, (∃ p : Fin (NativeKernel.collectActive ak bk j n acc).size,
        (NativeKernel.collectActive ak bk j n acc)[p.val] = x) ↔
      (∃ p : Fin acc.size, acc[p.val] = x) ∨
        (j ≤ x ∧ x < n ∧ (ak.getD x 0 != 0 || bk.getD x 0 != 0) = true)) := by
  by_cases hjn : j < n
  · set cond := (ak.getD j 0 != 0 || bk.getD j 0 != 0)
    have hstep : NativeKernel.collectActive ak bk j n acc =
        NativeKernel.collectActive ak bk (j + 1) n (if cond = true then acc.push j else acc) := by
      rw [NativeKernel.collectActive]; simp [hjn, cond]
    have hcnt : NativeKernel.countActiveTail ak bk j n acc.size =
        NativeKernel.countActiveTail ak bk (j + 1) n (if cond = true then acc.size + 1 else acc.size) := by
      rw [NativeKernel.countActiveTail]; simp [hjn, cond]
    have hnext_lt : ∀ p < (if cond = true then acc.push j else acc).size,
        (if cond = true then acc.push j else acc)[p]! < j + 1 := by
      intro p hp
      cases hc : cond
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact Nat.lt_trans (hacc_lt p hp) (Nat.lt_succ_self j)
      · simp only [hc, ↓reduceIte, Array.size_push] at hp ⊢
        by_cases hpa : p < acc.size
        · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hpa]
          have h1 := hacc_lt p hpa
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpa] at h1
          simpa using Nat.lt_trans h1 (Nat.lt_succ_self j)
        · have hpeq : p = acc.size := by omega
          subst hpeq
          simp
    have hnext_inc : ∀ p q (hpq : p < q) (hq : q < (if cond = true then acc.push j else acc).size),
        (if cond = true then acc.push j else acc)[p]'(Nat.lt_trans hpq hq) <
          (if cond = true then acc.push j else acc)[q] := by
      intro p q hpq
      cases hc : cond
      · intro hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
        exact hacc_inc p q hpq hq
      · intro hq
        simp only [↓reduceIte] at hq ⊢
        by_cases hqa : q < acc.size
        · have hpa : p < acc.size := Nat.lt_trans hpq hqa
          simp only [Array.getElem_push_lt hpa, Array.getElem_push_lt hqa]
          exact hacc_inc p q hpq hqa
        · have hqeq : q = acc.size := by simp only [Array.size_push] at hq; omega
          have hpa : p < acc.size := by omega
          simp only [Array.getElem_push_lt hpa]
          have h1 := hacc_lt p hpa
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpa] at h1
          simpa [hqeq] using h1
    have ih := collectActive_spec ak bk (j + 1) n (if cond = true then acc.push j else acc) hnext_lt hnext_inc
    have hsz : (if cond = true then acc.push j else acc).size =
        if cond = true then acc.size + 1 else acc.size := by
      cases cond <;> simp
    have hgoal : ∀ (r : Array Nat), r = NativeKernel.collectActive ak bk (j + 1) n (if cond = true then acc.push j else acc) →
        r.size = NativeKernel.countActiveTail ak bk j n acc.size ∧
        (∀ p q (hpq : p < q) (hq : q < r.size), r[p]'(Nat.lt_trans hpq hq) < r[q]) ∧
        (∀ x, (∃ p : Fin r.size, r[p.val] = x) ↔
          (∃ p : Fin acc.size, acc[p.val] = x) ∨
            (j ≤ x ∧ x < n ∧ (ak.getD x 0 != 0 || bk.getD x 0 != 0) = true)) := by
      rintro _ rfl
      rw [hcnt]
      refine ⟨?_, ih.2.1, ?_⟩
      · rw [ih.1, hsz]
      · intro x
        rw [ih.2.2 x]
        cases hc : cond
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (h | ⟨hjx, hxn, hact⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Nat.le_of_lt hjx, hxn, hact⟩
          · rintro (h | ⟨hjx, hxn, hact⟩)
            · exact Or.inl h
            · rcases Nat.eq_or_lt_of_le hjx with rfl | hlt
              · exact absurd (hc.symm.trans hact) Bool.false_ne_true
              · exact Or.inr ⟨hlt, hxn, hact⟩
        · simp only [↓reduceIte]
          constructor
          · rintro (⟨⟨p, hp⟩, hpx⟩ | ⟨hjx, hxn, hact⟩)
            · simp only [↓reduceIte, Array.size_push] at hp
              by_cases hpa : p < acc.size
              · left; exact ⟨⟨p, hpa⟩, by simpa [Array.getElem_push_lt hpa] using hpx⟩
              · have hpeq : p = acc.size := by omega
                have hxj : x = j := by simpa [hpeq] using hpx.symm
                subst hxj
                exact Or.inr ⟨Nat.le_refl _, hjn, hc⟩
            · exact Or.inr ⟨Nat.le_of_lt hjx, hxn, hact⟩
          · rintro (⟨⟨p, hp⟩, hpx⟩ | ⟨hjx, hxn, hact⟩)
            · left
              refine ⟨⟨p, by simp only [↓reduceIte, Array.size_push]; omega⟩, ?_⟩
              simpa [Array.getElem_push_lt hp] using hpx
            · rcases Nat.eq_or_lt_of_le hjx with rfl | hlt
              · left
                exact ⟨⟨acc.size, by simp⟩, by simp⟩
              · exact Or.inr ⟨hlt, hxn, hact⟩
    exact hgoal _ hstep
  · have hbase : NativeKernel.collectActive ak bk j n acc = acc := by
      rw [NativeKernel.collectActive]; simp [hjn]
    have hcnt : NativeKernel.countActiveTail ak bk j n acc.size = acc.size := by
      rw [NativeKernel.countActiveTail]; simp [hjn]
    have hgoal : ∀ (r : Array Nat), r = acc →
        r.size = NativeKernel.countActiveTail ak bk j n acc.size ∧
        (∀ p q (hpq : p < q) (hq : q < r.size), r[p]'(Nat.lt_trans hpq hq) < r[q]) ∧
        (∀ x, (∃ p : Fin r.size, r[p.val] = x) ↔
          (∃ p : Fin acc.size, acc[p.val] = x) ∨
            (j ≤ x ∧ x < n ∧ (ak.getD x 0 != 0 || bk.getD x 0 != 0) = true)) := by
      rintro _ rfl
      rw [hcnt]
      refine ⟨rfl, hacc_inc, ?_⟩
      intro x
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨hjx, hxn, _⟩)
        · exact h
        · omega
    exact hgoal _ hbase
termination_by n - j

private theorem updateRowA_spec (n : Nat) (rowA ak bk : Array Int) (aki bki p : Int)
    (active : Array Nat) (idx : Nat)
    (hsz : rowA.size = n)
    (hlt : ∀ m < active.size, active[m]! < n)
    (hinc : ∀ a b (hab : a < b) (hb : b < active.size), active[a]'(Nat.lt_trans hab hb) < active[b]) :
    let res := NativeKernel.updateRowA rowA ak bk aki bki p active idx
    res.size = n ∧
    ∀ c < n, res.getD c 0 =
      if ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c then
        rowA.getD c 0 - (aki * ak.getD c 0 + bki * bk.getD c 0) / p
      else rowA.getD c 0 := by
  unfold NativeKernel.updateRowA
  by_cases hidx : idx < active.size
  · simp only [hidx, ↓reduceDIte]
    set j := active[idx]
    have hjn : j < n := by
      have h1 := hlt idx hidx
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx] at h1
      simpa [j] using h1
    have hjrow : j < rowA.size := by rw [hsz]; exact hjn
    set akj := ak.getD j 0
    set bkj := bk.getD j 0
    set t1 := if aki == 0 || akj == 0 then 0 else aki * akj
    set t2 := if bki == 0 || bkj == 0 then 0 else bki * bkj
    set num := if t1 == 0 then t2 else if t2 == 0 then t1 else t1 + t2
    have hnum : num = aki * akj + bki * bkj := by
      have ht1 : t1 = aki * akj := by
        dsimp only [t1]
        by_cases h : (aki == 0 || akj == 0) = true
        · rcases Bool.or_eq_true_iff.mp h with h1 | h2
          · simp [beq_iff_eq.mp h1]
          · simp [beq_iff_eq.mp h2]
        · simp [h]
      have ht2 : t2 = bki * bkj := by
        dsimp only [t2]
        by_cases h : (bki == 0 || bkj == 0) = true
        · rcases Bool.or_eq_true_iff.mp h with h1 | h2
          · simp [beq_iff_eq.mp h1]
          · simp [beq_iff_eq.mp h2]
        · simp [h]
      dsimp only [num]
      rw [ht1, ht2]
      by_cases h1 : (aki * akj == 0) = true
      · simp [beq_iff_eq.mp h1]
      · by_cases h2 : (bki * bkj == 0) = true
        · simp [h1, beq_iff_eq.mp h2]
        · simp [h1, h2]
    set rowA' := if num == 0 then rowA else rowA.set j (rowA[j] - num / p)
    have hsz' : rowA'.size = n := by
      dsimp only [rowA']
      split <;> simp [hsz]
    have hget' : ∀ c < n, rowA'.getD c 0 =
        if c = j then rowA.getD c 0 - (aki * akj + bki * bkj) / p else rowA.getD c 0 := by
      intro c _
      dsimp only [rowA']
      by_cases h0 : (num == 0) = true
      · have h0' : aki * akj + bki * bkj = 0 := hnum ▸ beq_iff_eq.mp h0
        simp [h0, h0']
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        rw [array_getD_set rowA j c _ 0 hjrow, hnum]
        by_cases hcj : c = j
        · subst hcj
          simp [Array.getD_eq_getD_getElem?, hjrow]
        · simp [hcj]
    have ih := updateRowA_spec n rowA' ak bk aki bki p active (idx + 1) hsz' hlt hinc
    simp only [hjrow, ↓reduceDIte]
    refine ⟨ih.1, ?_⟩
    intro c hc
    rw [ih.2 c hc, hget' c hc]
    by_cases hcj : c = j
    · subst hcj
      have hnot : ¬ ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = j := by
        rintro ⟨⟨m, hm2⟩, hm1, heq⟩
        dsimp only at hm1 heq
        have hltm := hinc idx m (by omega) hm2
        omega
      have hex : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = j := ⟨⟨idx, hidx⟩, Nat.le_refl _, rfl⟩
      simp only [hnot, ↓reduceIte, hex, akj, bkj]
    · have hiff : (∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = c) ↔
          (∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c) := by
        constructor
        · rintro ⟨m, hm1, heq⟩; exact ⟨m, by omega, heq⟩
        · rintro ⟨⟨m, hm2⟩, hm1, heq⟩
          dsimp only at hm1 heq
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
          · exact absurd heq.symm hcj
          · exact ⟨⟨m, hm2⟩, hltm, heq⟩
      simp only [hcj, ↓reduceIte, hiff]
  · simp only [hidx, ↓reduceDIte]
    refine ⟨hsz, ?_⟩
    intro c _
    have hnot : ¬ ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c := by
      rintro ⟨⟨m, hm2⟩, hm1, _⟩; dsimp only at hm1; omega
    simp [hnot]
termination_by active.size - idx

private theorem updateRowB_spec (n : Nat) (rowB ak bk : Array Int) (aki bki p : Int)
    (active : Array Nat) (idx : Nat)
    (hsz : rowB.size = n)
    (hlt : ∀ m < active.size, active[m]! < n)
    (hinc : ∀ a b (hab : a < b) (hb : b < active.size), active[a]'(Nat.lt_trans hab hb) < active[b]) :
    let res := NativeKernel.updateRowB rowB ak bk aki bki p active idx
    res.size = n ∧
    ∀ c < n, res.getD c 0 =
      if ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c then
        rowB.getD c 0 - (aki * bk.getD c 0 - bki * ak.getD c 0) / p
      else rowB.getD c 0 := by
  unfold NativeKernel.updateRowB
  by_cases hidx : idx < active.size
  · simp only [hidx, ↓reduceDIte]
    set j := active[idx]
    have hjn : j < n := by
      have h1 := hlt idx hidx
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx] at h1
      simpa [j] using h1
    have hjrow : j < rowB.size := by rw [hsz]; exact hjn
    set akj := ak.getD j 0
    set bkj := bk.getD j 0
    set t1 := if aki == 0 || bkj == 0 then 0 else aki * bkj
    set t2 := if bki == 0 || akj == 0 then 0 else bki * akj
    set num := if t2 == 0 then t1 else if t1 == 0 then -t2 else t1 - t2
    have hnum : num = aki * bkj - bki * akj := by
      have ht1 : t1 = aki * bkj := by
        dsimp only [t1]
        by_cases h : (aki == 0 || bkj == 0) = true
        · rcases Bool.or_eq_true_iff.mp h with h1 | h2
          · simp [beq_iff_eq.mp h1]
          · simp [beq_iff_eq.mp h2]
        · simp [h]
      have ht2 : t2 = bki * akj := by
        dsimp only [t2]
        by_cases h : (bki == 0 || akj == 0) = true
        · rcases Bool.or_eq_true_iff.mp h with h1 | h2
          · simp [beq_iff_eq.mp h1]
          · simp [beq_iff_eq.mp h2]
        · simp [h]
      dsimp only [num]
      rw [ht1, ht2]
      by_cases h2 : (bki * akj == 0) = true
      · simp [beq_iff_eq.mp h2]
      · by_cases h1 : (aki * bkj == 0) = true
        · simp [h2, beq_iff_eq.mp h1]
        · simp [h1, h2]
    set rowB' := if num == 0 then rowB else rowB.set j (rowB[j] - num / p)
    have hsz' : rowB'.size = n := by
      dsimp only [rowB']
      split <;> simp [hsz]
    have hget' : ∀ c < n, rowB'.getD c 0 =
        if c = j then rowB.getD c 0 - (aki * bkj - bki * akj) / p else rowB.getD c 0 := by
      intro c _
      dsimp only [rowB']
      by_cases h0 : (num == 0) = true
      · have h0' : aki * bkj - bki * akj = 0 := hnum ▸ beq_iff_eq.mp h0
        simp [h0, h0']
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        rw [array_getD_set rowB j c _ 0 hjrow, hnum]
        by_cases hcj : c = j
        · subst hcj
          simp [Array.getD_eq_getD_getElem?, hjrow]
        · simp [hcj]
    have ih := updateRowB_spec n rowB' ak bk aki bki p active (idx + 1) hsz' hlt hinc
    simp only [hjrow, ↓reduceDIte]
    refine ⟨ih.1, ?_⟩
    intro c hc
    rw [ih.2 c hc, hget' c hc]
    by_cases hcj : c = j
    · subst hcj
      have hnot : ¬ ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = j := by
        rintro ⟨⟨m, hm2⟩, hm1, heq⟩
        dsimp only at hm1 heq
        have hltm := hinc idx m (by omega) hm2
        omega
      have hex : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = j := ⟨⟨idx, hidx⟩, Nat.le_refl _, rfl⟩
      simp only [hnot, ↓reduceIte, hex, akj, bkj]
    · have hiff : (∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = c) ↔
          (∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c) := by
        constructor
        · rintro ⟨m, hm1, heq⟩; exact ⟨m, by omega, heq⟩
        · rintro ⟨⟨m, hm2⟩, hm1, heq⟩
          dsimp only at hm1 heq
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
          · exact absurd heq.symm hcj
          · exact ⟨⟨m, hm2⟩, hltm, heq⟩
      simp only [hcj, ↓reduceIte, hiff]
  · simp only [hidx, ↓reduceDIte]
    refine ⟨hsz, ?_⟩
    intro c _
    have hnot : ¬ ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = c := by
      rintro ⟨⟨m, hm2⟩, hm1, _⟩; dsimp only at hm1; omega
    simp [hnot]
termination_by active.size - idx

private theorem updateActiveRows_spec (n : Nat) (A B : HTable) (ak bk : Array Int) (p : Int)
    (active : Array Nat) (idx : Nat)
    (hA : A.size = n) (hB : B.size = n)
    (hrows : ∀ i < n, (A.getD i #[]).size = n ∧ (B.getD i #[]).size = n)
    (hlt : ∀ m < active.size, active[m]! < n)
    (hinc : ∀ a b (hab : a < b) (hb : b < active.size), active[a]'(Nat.lt_trans hab hb) < active[b]) :
    let res := NativeKernel.updateActiveRows A B ak bk p active idx
    res.1.size = n ∧ res.2.size = n ∧
    (∀ i < n, (res.1.getD i #[]).size = n ∧ (res.2.getD i #[]).size = n) ∧
    (∀ r c, r ≤ c → c < n →
      (res.1.getD r #[]).getD c 0 =
        if ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r then
          if c = r then
            (A.getD r #[]).getD r 0 -
              ((ak.getD r 0 * ak.getD r 0 + bk.getD r 0 * bk.getD r 0 + p - 1) / p +
                2 * Int.ofNat (active.size - 1))
          else if ∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c then
            (A.getD r #[]).getD c 0 - (ak.getD r 0 * ak.getD c 0 + bk.getD r 0 * bk.getD c 0) / p
          else (A.getD r #[]).getD c 0
        else (A.getD r #[]).getD c 0) ∧
    (∀ r c, r < c → c < n →
      (res.2.getD r #[]).getD c 0 =
        if ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r then
          if ∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c then
            (B.getD r #[]).getD c 0 - (ak.getD r 0 * bk.getD c 0 - bk.getD r 0 * ak.getD c 0) / p
          else (B.getD r #[]).getD c 0
        else (B.getD r #[]).getD c 0) := by
  dsimp only
  by_cases hidx : idx < active.size
  · set i := active[idx]
    have hin : i < n := by
      have h1 := hlt idx hidx
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx] at h1
      simpa [i] using h1
    have hiA : i < A.size := hA ▸ hin
    have hiB : i < B.size := hB ▸ hin
    have hrowAi : A[i].size = n := by
      have h1 := (hrows i hin).1
      simpa [Array.getD_eq_getD_getElem?, hiA] using h1
    have hrowBi : B[i].size = n := by
      have h1 := (hrows i hin).2
      simpa [Array.getD_eq_getD_getElem?, hiB] using h1
    have hiA2 : i < A[i].size := hrowAi ▸ hin
    set aki := ak.getD i 0
    set bki := bk.getD i 0
    set diagSub := (aki * aki + bki * bki + p - 1) / p + 2 * Int.ofNat (active.size - 1)
    set rowA1 := A[i].set i (A[i][i] - diagSub)
    have hrowA1_sz : rowA1.size = n := by simp [rowA1, hrowAi]
    have hA2 := updateRowA_spec n rowA1 ak bk aki bki p active (idx + 1) hrowA1_sz hlt hinc
    have hB1 := updateRowB_spec n B[i] ak bk aki bki p active (idx + 1) hrowBi hlt hinc
    set A' := (A.set i #[]).set i (NativeKernel.updateRowA rowA1 ak bk aki bki p active (idx + 1)) (by simp [hiA])
    set B' := (B.set i #[]).set i (NativeKernel.updateRowB B[i] ak bk aki bki p active (idx + 1)) (by simp [hiB])
    have hstep : NativeKernel.updateActiveRows A B ak bk p active idx =
        NativeKernel.updateActiveRows A' B' ak bk p active (idx + 1) := by
      rw [NativeKernel.updateActiveRows]
      simp only [hidx, ↓reduceDIte, show active[idx] = i from rfl, hiA, hiB, hiA2,
        aki, bki, diagSub, rowA1, A', B']
    have hA'_sz : A'.size = n := by simp [A', hA]
    have hB'_sz : B'.size = n := by simp [B', hB]
    have hA'_getD : ∀ r, A'.getD r #[] =
        if r = i then NativeKernel.updateRowA rowA1 ak bk aki bki p active (idx + 1) else A.getD r #[] := by
      intro r
      dsimp only [A']
      rw [array_getD_set (A.set i #[]) i r _ #[] (by simp [hiA])]
      by_cases hri : r = i
      · simp [hri]
      · simp [hri, array_getD_set A i r #[] #[] hiA]
    have hB'_getD : ∀ r, B'.getD r #[] =
        if r = i then NativeKernel.updateRowB B[i] ak bk aki bki p active (idx + 1) else B.getD r #[] := by
      intro r
      dsimp only [B']
      rw [array_getD_set (B.set i #[]) i r _ #[] (by simp [hiB])]
      by_cases hri : r = i
      · simp [hri]
      · simp [hri, array_getD_set B i r #[] #[] hiB]
    have hrows' : ∀ r < n, (A'.getD r #[]).size = n ∧ (B'.getD r #[]).size = n := by
      intro r hr
      rw [hA'_getD r, hB'_getD r]
      by_cases hri : r = i
      · simp [hri, hA2.1, hB1.1]
      · simp only [hri, ↓reduceIte]; exact hrows r hr
    have ih := updateActiveRows_spec n A' B' ak bk p active (idx + 1) hA'_sz hB'_sz hrows' hlt hinc
    rw [hstep]
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_, ?_⟩
    · intro r c hrc hcn
      rw [ih.2.2.2.1 r c hrc hcn]
      by_cases hri : r = i
      · subst hri
        have hnot : ¬ ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = i := by
          rintro ⟨⟨m, hm2⟩, hm1, heq⟩
          dsimp only at hm1 heq
          have hltm := hinc idx m (by omega) hm2
          omega
        have hex : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = i := ⟨⟨idx, hidx⟩, Nat.le_refl _, rfl⟩
        simp only [hnot, ↓reduceIte, hex]
        rw [hA'_getD i, ite_eq_left rfl, hA2.2 c hcn]
        by_cases hci : c = i
        · subst hci
          simp only [hnot, ↓reduceIte]
          rw [array_getD_set A[i] i i _ 0 hiA2, ite_eq_left rfl]
          simp [Array.getD_eq_getD_getElem?, hiA, hiA2, diagSub, aki, bki]
        · have hiff : (∃ m' : Fin active.size, idx + 1 ≤ m'.val ∧ active[m'.val] = c) ↔
              (∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c) := by
            constructor
            · rintro ⟨m', hm1, heq⟩; exact ⟨m', by omega, heq⟩
            · rintro ⟨⟨m', hm2⟩, hm1, heq⟩
              dsimp only at hm1 heq
              rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
              · exact absurd heq.symm hci
              · exact ⟨⟨m', hm2⟩, hltm, heq⟩
          rw [array_getD_set A[i] i c _ 0 hiA2, ite_eq_right hci]
          have hAi : A.getD i #[] = A[i] := by simp [Array.getD_eq_getD_getElem?, hiA]
          simp only [hci, ↓reduceIte, hiff, hAi, aki, bki]
      · have hiff_r : (∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = r) ↔
            (∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r) := by
          constructor
          · rintro ⟨m, hm1, heq⟩; exact ⟨m, by omega, heq⟩
          · rintro ⟨⟨m, hm2⟩, hm1, heq⟩
            dsimp only at hm1 heq
            rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
            · exact absurd heq.symm hri
            · exact ⟨⟨m, hm2⟩, hltm, heq⟩
        rw [hA'_getD r, ite_eq_right hri]
        by_cases hrm : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r
        · have hrm' : ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = r := hiff_r.mpr hrm
          obtain ⟨⟨m0, hm0_2⟩, hm0_1, hm0_eq⟩ := hrm'
          dsimp only at hm0_1 hm0_eq
          have hir : i < r := by rw [← hm0_eq]; exact hinc idx m0 (by omega) hm0_2
          have hci : c ≠ i := by omega
          have hiff_c : (∃ m' : Fin active.size, idx + 1 ≤ m'.val ∧ active[m'.val] = c) ↔
              (∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c) := by
            constructor
            · rintro ⟨m', hm1, heq⟩; exact ⟨m', by omega, heq⟩
            · rintro ⟨⟨m', hm2⟩, hm1, heq⟩
              dsimp only at hm1 heq
              rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
              · exact absurd heq.symm hci
              · exact ⟨⟨m', hm2⟩, hltm, heq⟩
          simp only [hrm, hiff_r.mpr hrm, hiff_c, ↓reduceIte]
        · simp only [hrm, mt hiff_r.mp hrm, ↓reduceIte]
    · intro r c hrc hcn
      rw [ih.2.2.2.2 r c hrc hcn]
      by_cases hri : r = i
      · subst hri
        have hnot : ¬ ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = i := by
          rintro ⟨⟨m, hm2⟩, hm1, heq⟩
          dsimp only at hm1 heq
          have hltm := hinc idx m (by omega) hm2
          omega
        have hex : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = i := ⟨⟨idx, hidx⟩, Nat.le_refl _, rfl⟩
        have hci : c ≠ i := by omega
        have hiff : (∃ m' : Fin active.size, idx + 1 ≤ m'.val ∧ active[m'.val] = c) ↔
            (∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c) := by
          constructor
          · rintro ⟨m', hm1, heq⟩; exact ⟨m', by omega, heq⟩
          · rintro ⟨⟨m', hm2⟩, hm1, heq⟩
            dsimp only at hm1 heq
            rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
            · exact absurd heq.symm hci
            · exact ⟨⟨m', hm2⟩, hltm, heq⟩
        simp only [hnot, ↓reduceIte, hex]
        rw [hB'_getD i, ite_eq_left rfl, hB1.2 c hcn]
        have hBi : B.getD i #[] = B[i] := by simp [Array.getD_eq_getD_getElem?, hiB]
        simp only [hiff, hBi, aki, bki]
      · have hiff_r : (∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = r) ↔
            (∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r) := by
          constructor
          · rintro ⟨m, hm1, heq⟩; exact ⟨m, by omega, heq⟩
          · rintro ⟨⟨m, hm2⟩, hm1, heq⟩
            dsimp only at hm1 heq
            rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
            · exact absurd heq.symm hri
            · exact ⟨⟨m, hm2⟩, hltm, heq⟩
        rw [hB'_getD r, ite_eq_right hri]
        by_cases hrm : ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r
        · have hrm' : ∃ m : Fin active.size, idx + 1 ≤ m.val ∧ active[m.val] = r := hiff_r.mpr hrm
          obtain ⟨⟨m0, hm0_2⟩, hm0_1, hm0_eq⟩ := hrm'
          dsimp only at hm0_1 hm0_eq
          have hir : i < r := by rw [← hm0_eq]; exact hinc idx m0 (by omega) hm0_2
          have hci : c ≠ i := by omega
          have hiff_c : (∃ m' : Fin active.size, idx + 1 ≤ m'.val ∧ active[m'.val] = c) ↔
              (∃ m' : Fin active.size, idx ≤ m'.val ∧ active[m'.val] = c) := by
            constructor
            · rintro ⟨m', hm1, heq⟩; exact ⟨m', by omega, heq⟩
            · rintro ⟨⟨m', hm2⟩, hm1, heq⟩
              dsimp only at hm1 heq
              rcases Nat.eq_or_lt_of_le hm1 with rfl | hltm
              · exact absurd heq.symm hci
              · exact ⟨⟨m', hm2⟩, hltm, heq⟩
          simp only [hrm, hiff_r.mpr hrm, hiff_c, ↓reduceIte]
        · simp only [hrm, mt hiff_r.mp hrm, ↓reduceIte]
  · have hbase : NativeKernel.updateActiveRows A B ak bk p active idx = (A, B) := by
      rw [NativeKernel.updateActiveRows]; simp [hidx]
    rw [hbase]
    refine ⟨hA, hB, hrows, ?_, ?_⟩
    · intro r c _ _
      have hnot : ¬ ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r := by
        rintro ⟨⟨m, hm2⟩, hm1, _⟩; dsimp only at hm1; omega
      simp [hnot]
    · intro r c _ _
      have hnot : ¬ ∃ m : Fin active.size, idx ≤ m.val ∧ active[m.val] = r := by
        rintro ⟨⟨m, hm2⟩, hm1, _⟩; dsimp only at hm1; omega
      simp [hnot]
termination_by active.size - idx

private theorem countActiveTail_congr (ak bk ak' bk' : Array Int) (j n acc : Nat)
    (ht : ∀ m, j ≤ m → m < n → ak.getD m 0 = ak'.getD m 0 ∧ bk.getD m 0 = bk'.getD m 0) :
    NativeKernel.countActiveTail ak bk j n acc = NativeKernel.countActiveTail ak' bk' j n acc := by
  unfold NativeKernel.countActiveTail
  by_cases hjn : j < n
  · simp only [hjn, ↓reduceIte]
    have h0 := ht j (Nat.le_refl _) hjn
    rw [h0.1, h0.2]
    exact countActiveTail_congr ak bk ak' bk' (j + 1) n _ (fun m hm => ht m (by omega))
  · simp only [hjn, ↓reduceIte]
termination_by n - j

private theorem not_zero_iff_active (a b : Int) (h : (a == 0 && b == 0) = false) :
    (a != 0 || b != 0) = true := by
  cases h1 : (a == 0) <;> cases h2 : (b == 0) <;> simp [bne, h1, h2] at h ⊢

private theorem runSchurFast_eq_aux (n k : Nat) (st st' : HTable × HTable)
    (heq : UpperEq n k st.1 st.2 st'.1 st'.2) :
    NativeKernel.runSchurFast n k st = NativeKernel.runSchur n k st' := by
  unfold NativeKernel.runSchurFast NativeKernel.runSchur
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte]
    rcases heq with ⟨hA, hB, hrows, hU_A, hU_B⟩
    have hp : (st.1.getD k #[]).getD k 0 = (st'.1.getD k #[]).getD k 0 :=
      hU_A k k (Nat.le_refl _) (Nat.le_refl _) hkn
    have htail : ∀ j, k + 1 ≤ j → j < n →
        (st.1.getD k #[]).getD j 0 = (st'.1.getD k #[]).getD j 0 ∧
        (st.2.getD k #[]).getD j 0 = (st'.2.getD k #[]).getD j 0 := by
      intro j hkj hjn
      exact ⟨hU_A k j (Nat.le_refl _) (by omega) hjn, hU_B k j (Nat.le_refl _) (by omega) hjn⟩
    rw [hp]
    by_cases hp0 : ((st'.1.getD k #[]).getD k 0 == 0) = true
    · simp only [hp0, ↓reduceIte]
      have hall : NativeKernel.allZeroTail (st.1.getD k #[]) (st.2.getD k #[]) (k + 1) n =
          NativeKernel.allZeroTail (st'.1.getD k #[]) (st'.2.getD k #[]) (k + 1) n := by
        rw [Bool.eq_iff_iff, allZeroTail_iff, allZeroTail_iff]
        constructor
        · intro h m hkm hmn
          have ht := htail m hkm hmn
          have hm := h m hkm hmn
          exact ⟨ht.1.symm.trans hm.1, ht.2.symm.trans hm.2⟩
        · intro h m hkm hmn
          have ht := htail m hkm hmn
          have hm := h m hkm hmn
          exact ⟨ht.1.trans hm.1, ht.2.trans hm.2⟩
      rw [hall]
      split
      · exact runSchurFast_eq_aux n (k + 1) st st'
          ⟨hA, hB, hrows,
           fun i j hi hij hjn => hU_A i j (by omega) hij hjn,
           fun i j hi hij hjn => hU_B i j (by omega) hij hjn⟩
      · rfl
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < (st'.1.getD k #[]).getD k 0
      · simp only [hpos, ↓reduceIte]
        set ak := st.1.getD k #[]
        set bk := st.2.getD k #[]
        set ak' := st'.1.getD k #[]
        set bk' := st'.2.getD k #[]
        set p := ak'.getD k 0
        have hcol := collectActive_spec ak bk (k + 1) n #[] (by intro p hp; simp at hp) (by intro p q _ hq; simp at hq)
        set active := NativeKernel.collectActive ak bk (k + 1) n #[]
        have hcnt_eq : active.size = NativeKernel.countActiveTail ak' bk' (k + 1) n 0 := by
          rw [hcol.1]
          exact countActiveTail_congr ak bk ak' bk' (k + 1) n 0 htail
        have hact_mem : ∀ x, (∃ m : Fin active.size, active[m.val] = x) ↔
            k + 1 ≤ x ∧ x < n ∧ (ak'.getD x 0 != 0 || bk'.getD x 0 != 0) = true := by
          intro x
          rw [hcol.2.2 x]
          constructor
          · rintro (⟨⟨m, hm⟩, _⟩ | ⟨hkx, hxn, hact⟩)
            · simp at hm
            · have ht := htail x hkx hxn
              exact ⟨hkx, hxn, by rwa [← ht.1, ← ht.2]⟩
          · rintro ⟨hkx, hxn, hact⟩
            right
            have ht := htail x hkx hxn
            exact ⟨hkx, hxn, by rwa [ht.1, ht.2]⟩
        have hact_lt : ∀ m < active.size, active[m]! < n := by
          intro m hm
          have hmem := (hact_mem active[m]).mp ⟨⟨m, hm⟩, rfl⟩
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm]
          exact hmem.2.1
        set nextA := Array.ofFn (n := n) fun i => NativeKernel.elimRowA n st'.1 ak' bk' k p (NativeKernel.countActiveTail ak' bk' (k + 1) n 0) i.val
        set nextB := Array.ofFn (n := n) fun i => NativeKernel.elimRowB n st'.2 ak' bk' k p i.val
        have hnextA_get : ∀ i j, k + 1 ≤ i → i ≤ j → j < n →
            (nextA.getD i #[]).getD j 0 =
              if (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true then
                if j = i then
                  (st'.1.getD i #[]).getD i 0 -
                    (ak'.getD i 0 * ak'.getD i 0 + bk'.getD i 0 * bk'.getD i 0 + p - 1) / p -
                    2 * Int.ofNat (active.size - 1)
                else if (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true then
                  (st'.1.getD i #[]).getD j 0 -
                    (ak'.getD i 0 * ak'.getD j 0 + bk'.getD i 0 * bk'.getD j 0) / p
                else (st'.1.getD i #[]).getD j 0
              else (st'.1.getD i #[]).getD j 0 := by
          intro i j hki hij hjn
          have hin : i < n := by omega
          have h1 : (nextA.getD i #[]).getD j 0 =
              (NativeKernel.elimRowA n st'.1 ak' bk' k p active.size i).getD j 0 := by
            simp only [nextA, getD_ofFn (i := ⟨i, hin⟩), ← hcnt_eq]
          rw [h1]
          unfold NativeKernel.elimRowA
          have hnotle : ¬ (i ≤ k) := by omega
          have hnotlej : ¬ (j ≤ k) := by omega
          simp only [hnotle, ↓reduceIte]
          cases hzi : (ak'.getD i 0 == 0 && bk'.getD i 0 == 0)
          · have hact : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true := not_zero_iff_active _ _ hzi
            simp only [Bool.false_eq_true, ↓reduceIte, hact, getD_ofFn (i := ⟨j, hjn⟩), hnotlej]
            by_cases hji : j = i
            · subst hji; simp
            · have hltij : i < j := by omega
              simp [hji, hltij]
          · have hnoact : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = false := by
              rcases Bool.and_eq_true_iff.mp hzi with ⟨h1, h2⟩
              simp [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
            simp only [↓reduceIte, hnoact, Bool.false_eq_true, getD_ofFn (i := ⟨j, hjn⟩), hnotlej]
        have hnextB_get : ∀ i j, k + 1 ≤ i → i < j → j < n →
            (nextB.getD i #[]).getD j 0 =
              if (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true then
                if (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true then
                  (st'.2.getD i #[]).getD j 0 -
                    (ak'.getD i 0 * bk'.getD j 0 - bk'.getD i 0 * ak'.getD j 0) / p
                else (st'.2.getD i #[]).getD j 0
              else (st'.2.getD i #[]).getD j 0 := by
          intro i j hki hij hjn
          have hin : i < n := by omega
          have h1 : (nextB.getD i #[]).getD j 0 =
              (NativeKernel.elimRowB n st'.2 ak' bk' k p i).getD j 0 := by
            simp only [nextB, getD_ofFn (i := ⟨i, hin⟩)]
          rw [h1]
          unfold NativeKernel.elimRowB
          have hnotle : ¬ (i ≤ k) := by omega
          have hnotlej : ¬ (j ≤ k) := by omega
          have hji : (j == i) = false := beq_false_of_ne (by omega)
          simp only [hnotle, ↓reduceIte]
          cases hzi : (ak'.getD i 0 == 0 && bk'.getD i 0 == 0)
          · have hact : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true := not_zero_iff_active _ _ hzi
            simp only [Bool.false_eq_true, ↓reduceIte, hact, getD_ofFn (i := ⟨j, hjn⟩),
              hnotlej, decide_false, hji, Bool.or_self, hij]
          · have hnoact : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = false := by
              rcases Bool.and_eq_true_iff.mp hzi with ⟨h1, h2⟩
              simp [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
            simp only [↓reduceIte, hnoact, Bool.false_eq_true, getD_ofFn (i := ⟨j, hjn⟩),
              hnotlej, decide_false, hji, Bool.or_self]
        by_cases hemp : active.isEmpty = true
        · simp only [hemp, ↓reduceIte]
          have hsz0 : active.size = 0 := by simpa [Array.isEmpty] using hemp
          have hno : ∀ x, k + 1 ≤ x → x < n → (ak'.getD x 0 != 0 || bk'.getD x 0 != 0) = false := by
            intro x hkx hxn
            cases hact : (ak'.getD x 0 != 0 || bk'.getD x 0 != 0)
            · rfl
            · obtain ⟨⟨m, hm⟩, _⟩ := (hact_mem x).mpr ⟨hkx, hxn, hact⟩
              omega
          apply runSchurFast_eq_aux n (k + 1) st (nextA, nextB)
          refine ⟨hA, hB, hrows, ?_, ?_⟩
          · intro i j hki hij hjn
            rw [hnextA_get i j hki hij hjn, hno i hki (by omega)]
            simpa using hU_A i j (by omega) hij hjn
          · intro i j hki hij hjn
            rw [hnextB_get i j hki hij hjn, hno i hki (by omega)]
            simpa using hU_B i j (by omega) hij hjn
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          have hupd := updateActiveRows_spec n st.1 st.2 ak bk p active 0 hA hB hrows hact_lt hcol.2.1
          apply runSchurFast_eq_aux n (k + 1)
            (NativeKernel.updateActiveRows st.1 st.2 ak bk p active 0) (nextA, nextB)
          refine ⟨hupd.1, hupd.2.1, hupd.2.2.1, ?_, ?_⟩
          · intro i j hki hij hjn
            rw [hupd.2.2.2.1 i j hij hjn, hnextA_get i j hki hij hjn]
            have hex_i : (∃ m : Fin active.size, 0 ≤ m.val ∧ active[m.val] = i) ↔
                (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true := by
              have hm := hact_mem i
              constructor
              · rintro ⟨m, _, heq⟩; exact (hm.mp ⟨m, heq⟩).2.2
              · intro h; obtain ⟨m, heq⟩ := hm.mpr ⟨hki, by omega, h⟩; exact ⟨m, Nat.zero_le _, heq⟩
            have hex_j : (∃ m : Fin active.size, 0 ≤ m.val ∧ active[m.val] = j) ↔
                (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true := by
              have hm := hact_mem j
              constructor
              · rintro ⟨m, _, heq⟩; exact (hm.mp ⟨m, heq⟩).2.2
              · intro h; obtain ⟨m, heq⟩ := hm.mpr ⟨by omega, hjn, h⟩; exact ⟨m, Nat.zero_le _, heq⟩
            have hti := htail i hki (by omega)
            have htj := htail j (by omega) hjn
            have hAij := hU_A i j (by omega) hij hjn
            have hAii := hU_A i i (by omega) (Nat.le_refl _) (by omega)
            by_cases hi_act : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true
            · simp only [hex_i.mpr hi_act, hi_act, ↓reduceIte]
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, hti.1, hti.2, hAii]
                omega
              · simp only [hji, ↓reduceIte]
                by_cases hj_act : (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true
                · simp only [hex_j.mpr hj_act, hj_act, ↓reduceIte, hti.1, hti.2, htj.1, htj.2, hAij]
                · simp only [mt hex_j.mp hj_act, hj_act, Bool.false_eq_true, ↓reduceIte, hAij]
            · simp only [mt hex_i.mp hi_act, hi_act, Bool.false_eq_true, ↓reduceIte, hAij]
          · intro i j hki hij hjn
            rw [hupd.2.2.2.2 i j hij hjn, hnextB_get i j hki hij hjn]
            have hex_i : (∃ m : Fin active.size, 0 ≤ m.val ∧ active[m.val] = i) ↔
                (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true := by
              have hm := hact_mem i
              constructor
              · rintro ⟨m, _, heq⟩; exact (hm.mp ⟨m, heq⟩).2.2
              · intro h; obtain ⟨m, heq⟩ := hm.mpr ⟨hki, by omega, h⟩; exact ⟨m, Nat.zero_le _, heq⟩
            have hex_j : (∃ m : Fin active.size, 0 ≤ m.val ∧ active[m.val] = j) ↔
                (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true := by
              have hm := hact_mem j
              constructor
              · rintro ⟨m, _, heq⟩; exact (hm.mp ⟨m, heq⟩).2.2
              · intro h; obtain ⟨m, heq⟩ := hm.mpr ⟨by omega, hjn, h⟩; exact ⟨m, Nat.zero_le _, heq⟩
            have hti := htail i hki (by omega)
            have htj := htail j (by omega) hjn
            have hBij := hU_B i j (by omega) hij hjn
            by_cases hi_act : (ak'.getD i 0 != 0 || bk'.getD i 0 != 0) = true
            · simp only [hex_i.mpr hi_act, hi_act, ↓reduceIte]
              by_cases hj_act : (ak'.getD j 0 != 0 || bk'.getD j 0 != 0) = true
              · simp only [hex_j.mpr hj_act, hj_act, ↓reduceIte, hti.1, hti.2, htj.1, htj.2, hBij]
              · simp only [mt hex_j.mp hj_act, hj_act, Bool.false_eq_true, ↓reduceIte, hBij]
            · simp only [mt hex_i.mp hi_act, hi_act, Bool.false_eq_true, ↓reduceIte, hBij]
      · rw [ite_eq_right hpos, ite_eq_right hpos]
  · simp [hkn]
termination_by n - k

theorem runSchurFast_build_eq (n M : Nat) (items : List (UInt8 × Nat × Nat × Int × Nat)) :
    NativeKernel.runSchurFast n 0 (NativeKernel.buildSchurTables n M items) =
      NativeKernel.runSchur n 0 (NativeKernel.buildSchurTables n M items) := by
  have hsz := buildSchurTables_sizes n M items
  exact runSchurFast_eq_aux n 0 _ _ ⟨hsz.1, hsz.2.1, hsz.2.2, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

def orderedSites {n : Nat} (terms : Terms n) : List (Fin n) :=
  (NativeKernel.minDegOrder n (terms.map encodeTerm)).filterMap fun i =>
    if h : i < n then some ⟨i, h⟩ else none

def checkWithOrder {n : Nat} (support : List (Fin n)) (terms : Terms n) : Bool :=
  match restrictTerms support terms with
  | none => false
  | some compressed =>
    decide (DiskCovering.Energy.Schur.SharedSchurKernel.relabel support.get compressed = terms) &&
      NativeKernel.runSchurFast support.length 0
        (NativeKernel.buildSchurTables support.length (commonDen compressed * (2 ^ 32))
          (compressed.map encodeTerm))

private theorem checkWithOrder_sound {n : Nat} (support : List (Fin n)) (terms : Terms n)
    (ok : checkWithOrder support terms = true) (z : Fin n → Point) :
    0 ≤ eval z terms := by
  dsimp only [checkWithOrder] at ok
  split at ok
  · contradiction
  · rename_i compressed _
    obtain ⟨recovered, accepted⟩ := Bool.and_eq_true_iff.mp ok
    have same : DiskCovering.Energy.Schur.SharedSchurKernel.relabel support.get compressed = terms :=
      of_decide_eq_true recovered
    rw [runSchurFast_build_eq, nativeCheck_eq] at accepted
    rw [← same, DiskCovering.Energy.Schur.SharedSchurKernel.eval_relabel]
    exact DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound compressed accepted (z ∘ support.get)

def check {n : Nat} (terms : Terms n) : Bool :=
  checkWithOrder (orderedSites terms) terms || checkWithOrder (usedSites terms) terms

theorem sound {n : Nat} (terms : Terms n) (ok : check terms = true) (z : Fin n → Point) :
    0 ≤ eval z terms := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact checkWithOrder_sound _ _ h z
  · exact checkWithOrder_sound _ _ h z

end DiskCovering.N28.Lower.Energy.Area.SupportedSchur
