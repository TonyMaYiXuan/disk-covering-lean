module

public import DiskCovering.Energy.Graph.PhysicalGramSound
public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.N30.Lower.NativeKernel
meta import DiskCovering.N30.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Terminal.Sparse
open Geometry.Basic (cross length sqNorm)

open Energy.Schur.Exact.HermitianSchur
open Energy.Schur.SharedSchurKernel

variable {n : Nat}

def rods (rs : List (Energy.Graph.Physical.Rod n)) : Terms n :=
  rs.map fun r => (4 * (r.2 : ℚ), .rod r.1.1 r.1.2)

def prices (ps : List (Energy.Graph.Physical.Price n)) : Terms n :=
  ps.map fun p => (4 * (p.2 : ℚ), .norm p.1)

def turns (es : List (Energy.Graph.Physical.Edge n)) : Terms n :=
  es.map fun e => (1, .cross e.1 e.2)

def terms (s : Energy.Graph.Physical.System n) : Terms n :=
  rods s.rods ++ prices s.prices ++
    scale (-2 * (s.anchorPrice : ℚ)) (turns s.anchors) ++
    scale (2 * (s.shellPrice : ℚ)) (turns s.shell)

def fastCheck (ts : Terms n) : Bool :=
  let M := commonDen ts * (2 ^ 32)
  let st := buildTablesAux M ts (hZero n, hZero n)
  DiskCovering.N30.Lower.NativeKernel.NativeSchur.runSchur n 0 st

def valid (s : Energy.Graph.Physical.System n) := fastCheck (relabel Fin.rev (terms s))

private def ValidShape (n : Nat) (t : HTable) : Prop :=
  t.size = n ∧ ∀ k (hk : k < t.size), t[k].size = n

private def AgreeFrom {n : Nat} (k : Nat) (st st' : HTable × HTable) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → k ≤ j.val →
    hView st.1 i j = hView st'.1 i j ∧ hView st.2 i j = hView st'.2 i j

private theorem hZero_shape (n : Nat) : ValidShape n (hZero n) := by
  refine ⟨by simp [hZero], fun k hk => ?_⟩
  simp [hZero]

private theorem hView_hZero (i j : Fin n) : hView (hZero n) i j = 0 := by
  simp [hView, hZero, Array.getD, i.isLt, j.isLt]

private theorem hView_hOfMatrix (M : HMat n) : hView (hOfMatrix M) = M := by
  funext i j
  simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]

private theorem hAdd_shape {t : HTable} (ht : ValidShape n t) (a b : Fin n) (v : Int) :
    ValidShape n (hAdd t a b v) := by
  have ha : a.val < t.size := by rw [ht.1]; exact a.isLt
  have hb : b.val < t[a.val].size := by rw [ht.2 a.val ha]; exact b.isLt
  simp only [hAdd, ha, hb, ↓reduceDIte]
  refine ⟨by simp [ht.1], fun k hk => ?_⟩
  have hk' : k < t.size := by simpa using hk
  by_cases hka : k = a.val
  · subst hka; simp [ht.2 a.val ha]
  · rw [Array.getElem_set_ne _ _ (by omega)]; exact ht.2 k hk'

private theorem hget_eq (arr : Array Int) (k : Nat) (hk : k < arr.size) : arr.getD k 0 = arr[k] := by
  simp [Array.getD, hk]

private theorem hgetRow_eq (tab : HTable) (k : Nat) (hk : k < tab.size) : tab.getD k #[] = tab[k] := by
  simp [Array.getD, hk]

private theorem hView_hAdd {t : HTable} (ht : ValidShape n t) (a b i j : Fin n) (v : Int) :
    hView (hAdd t a b v) i j = hView t i j + if i = a ∧ j = b then v else 0 := by
  have ha : a.val < t.size := by rw [ht.1]; exact a.isLt
  have hb : b.val < t[a.val].size := by rw [ht.2 a.val ha]; exact b.isLt
  have hi : i.val < t.size := by rw [ht.1]; exact i.isLt
  have hj : j.val < t[i.val].size := by rw [ht.2 i.val hi]; exact j.isLt
  have hs' := hAdd_shape ht a b v
  have hi' : i.val < (hAdd t a b v).size := by rw [hs'.1]; exact i.isLt
  have hj' : j.val < (hAdd t a b v)[i.val].size := by rw [hs'.2 i.val hi']; exact j.isLt
  unfold hView
  rw [hgetRow_eq _ i.val hi', hget_eq _ j.val hj', hgetRow_eq t i.val hi, hget_eq _ j.val hj]
  simp only [hAdd, ha, hb, ↓reduceDIte]
  by_cases hia : i = a
  · subst hia
    simp only [Array.getElem_set_self]
    by_cases hjb : j = b
    · subst hjb; simp
    · rw [Array.getElem_set_ne _ _ (fun h => hjb (Fin.ext h.symm))]
      · simp [hjb]
      · exact hj
  · have hrow : (t.set a.val (t[a.val].set b.val (t[a.val][b.val] + v)))[i.val]'(by simpa using hi) = t[i.val] :=
      Array.getElem_set_ne _ _ (fun h => hia (Fin.ext h.symm))
    simp only [hrow, hia, false_and, ↓reduceIte, add_zero]

private theorem buildTablesAux_invariants (M : Nat) (ts : Terms n) (st : HTable × HTable)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (hdiag : ∀ i : Fin n, hView st.2 i i = 0) :
    ValidShape n (buildTablesAux M ts st).1 ∧
    ValidShape n (buildTablesAux M ts st).2 ∧
    ∀ i : Fin n, hView (buildTablesAux M ts st).2 i i = 0 := by
  induction ts generalizing st with
  | nil => exact ⟨hs1, hs2, hdiag⟩
  | cons item rest ih =>
    rcases item with ⟨q, k⟩
    apply ih
    · cases k with
      | norm a => exact hAdd_shape hs1 a a _
      | rod a b => exact hAdd_shape (hAdd_shape (hAdd_shape (hAdd_shape hs1 a a _) b b _) a b _) b a _
      | cross a b => exact hs1
    · cases k with
      | norm a => exact hs2
      | rod a b => exact hs2
      | cross a b => exact hAdd_shape (hAdd_shape hs2 a b _) b a _
    · intro i
      cases k with
      | norm a => exact hdiag i
      | rod a b => exact hdiag i
      | cross a b =>
        simp only [addAtom]
        rw [hView_hAdd (hAdd_shape hs2 a b _), hView_hAdd hs2, hdiag i]
        by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib]
        all_goals split_ifs <;> omega

private theorem setAt_shape {t : HTable} (ht : ValidShape n t) (a b : Nat) (v : Int) :
    ValidShape n (DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt t a b v) := by
  by_cases ha : a < t.size
  · by_cases hb : b < t[a].size
    · simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, hb, ↓reduceDIte]
      refine ⟨by simp [ht.1], fun k hk => ?_⟩
      have hk' : k < t.size := by simpa using hk
      by_cases hka : k = a
      · subst hka; simp [ht.2 k ha]
      · have h1 : ((t.set a #[]).set a (t[a].set b v) (by simp [ha]))[k]'hk = (t.set a #[])[k]'(by simp [hk']) :=
          Array.getElem_set_ne _ _ (by omega)
        rw [h1, Array.getElem_set_ne _ _ (by omega)]
        exact ht.2 k hk'
    · simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, hb, ↓reduceDIte]; exact ht
  · simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, ↓reduceDIte]; exact ht

private theorem hView_setAt {t : HTable} (ht : ValidShape n t) (a b : Nat) (v : Int) (i j : Fin n) :
    hView (DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt t a b v) i j = if i.val = a ∧ j.val = b then v else hView t i j := by
  have hi : i.val < t.size := by rw [ht.1]; exact i.isLt
  have hj : j.val < t[i.val].size := by rw [ht.2 i.val hi]; exact j.isLt
  by_cases ha : a < t.size
  · by_cases hb : b < t[a].size
    · have hs' := setAt_shape ht a b v
      have hi' : i.val < (DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt t a b v).size := by rw [hs'.1]; exact i.isLt
      have hj' : j.val < (DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt t a b v)[i.val].size := by rw [hs'.2 i.val hi']; exact j.isLt
      unfold hView
      rw [hgetRow_eq _ i.val hi', hget_eq _ j.val hj', hgetRow_eq t i.val hi, hget_eq _ j.val hj]
      simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, hb, ↓reduceDIte]
      by_cases hia : i.val = a
      · subst hia
        simp only [Array.getElem_set_self, true_and]
        by_cases hjb : j.val = b
        · subst hjb; simp
        · rw [Array.getElem_set_ne _ _ (by omega)]
          · simp [hjb]
          · exact hj
      · have h1 : ((t.set a #[]).set a (t[a].set b v) (by simp [ha]))[i.val]'(by simpa using hi) =
            (t.set a #[])[i.val]'(by simp [hi]) :=
          Array.getElem_set_ne _ _ (by omega)
        have hrow : ((t.set a #[]).set a (t[a].set b v) (by simp [ha]))[i.val]'(by simpa using hi) = t[i.val] := by
          rw [h1, Array.getElem_set_ne _ _ (by omega)]
        simp only [hrow, hia, false_and, ↓reduceIte]
    · simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, hb, ↓reduceDIte]
      have hne : ¬(i.val = a ∧ j.val = b) := by
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hb hj
      simp [hne]
  · simp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt, ha, ↓reduceDIte]
    have hne : ¬(i.val = a ∧ j.val = b) := by
      rintro ⟨h1, _⟩; subst h1; exact ha hi
    simp [hne]

private theorem getAt_eq_hView (t : HTable) (i j : Fin n) :
    DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt t i.val j.val = hView t i j := rfl

private theorem collectActive_spec (ak bk : Array Int) (k m : Nat) (acc : List Nat)
    (hacc_lt : ∀ x ∈ acc, m ≤ x) (hacc_pw : acc.Pairwise (· < ·)) :
    (∀ x, x ∈ DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive ak bk k m acc ↔
      (x < m ∧ k < x ∧ (ak.getD x 0 ≠ 0 ∨ bk.getD x 0 ≠ 0)) ∨ x ∈ acc) ∧
    (DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive ak bk k m acc).Pairwise (· < ·) := by
  induction m generalizing acc with
  | zero =>
    simp [DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive, hacc_pw]
  | succ m ih =>
    unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive
    split_ifs with hkm hnz
    · have hnz' : ak.getD m 0 ≠ 0 ∨ bk.getD m 0 ≠ 0 := by
        simpa [bne_iff_ne] using hnz
      have hacc_lt' : ∀ x ∈ m :: acc, m ≤ x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact Nat.le_of_succ_le (hacc_lt x hx)
      have hacc_pw' : (m :: acc).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨fun x hx => hacc_lt x hx, hacc_pw⟩
      obtain ⟨hmem, hpw⟩ := ih (m :: acc) hacc_lt' hacc_pw'
      refine ⟨fun x => ?_, hpw⟩
      rw [hmem]
      constructor
      · rintro (⟨h1, h2, h3⟩ | hx)
        · exact Or.inl ⟨by omega, h2, h3⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl ⟨by omega, hkm, hnz'⟩
          · exact Or.inr hx
      · rintro (⟨h1, h2, h3⟩ | hx)
        · by_cases hxm : x = m
          · subst hxm; exact Or.inr List.mem_cons_self
          · exact Or.inl ⟨by omega, h2, h3⟩
        · exact Or.inr (List.mem_cons_of_mem _ hx)
    · have hnz' : ¬(ak.getD m 0 ≠ 0 ∨ bk.getD m 0 ≠ 0) := by
        simpa [bne_iff_ne] using hnz
      have hacc_lt' : ∀ x ∈ acc, m ≤ x := fun x hx => Nat.le_of_succ_le (hacc_lt x hx)
      obtain ⟨hmem, hpw⟩ := ih acc hacc_lt' hacc_pw
      refine ⟨fun x => ?_, hpw⟩
      rw [hmem]
      constructor
      · rintro (⟨h1, h2, h3⟩ | hx)
        · exact Or.inl ⟨by omega, h2, h3⟩
        · exact Or.inr hx
      · rintro (⟨h1, h2, h3⟩ | hx)
        · have hxm : x ≠ m := by rintro rfl; exact hnz' h3
          exact Or.inl ⟨by omega, h2, h3⟩
        · exact Or.inr hx
    · refine ⟨fun x => ?_, hacc_pw⟩
      constructor
      · intro hx; exact Or.inr hx
      · rintro (⟨h1, h2, _⟩ | hx)
        · omega
        · exact hx

private theorem collectActive_length {n k : Nat} (hk : k < n) (st : HTable × HTable) :
    (DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive (st.1.getD k #[]) (st.2.getD k #[]) k n []).length =
      hActiveCount (hView (n := n) st.1) (hView (n := n) st.2) ⟨k, hk⟩ := by
  let ak := st.1.getD k #[]
  let bk := st.2.getD k #[]
  let act := DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive ak bk k n []
  obtain ⟨hmem, hpw⟩ := collectActive_spec ak bk k n [] (by simp) List.Pairwise.nil
  have hnodup_act : act.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  let rhs := ((List.finRange n).filter (hActive (hView st.1) (hView st.2) ⟨k, hk⟩)).map Fin.val
  have hnodup_rhs : rhs.Nodup :=
    ((List.nodup_finRange n).filter _).map Fin.val_injective
  have hperm : act.Perm rhs := by
    rw [List.perm_ext_iff_of_nodup hnodup_act hnodup_rhs]
    intro x
    rw [hmem]
    simp only [rhs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hxn, hkx, hnz⟩
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      simp only [hActive, hView, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
      exact ⟨hkx, hnz⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [hActive, hView, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hj
      exact ⟨j.isLt, hj.1, hj.2⟩
  have hlen := hperm.length_eq
  simpa only [hActiveCount, rhs, List.length_map, act, ak, bk] using hlen

private theorem updateRow_spec (ak bk : Array Int) (p : Int) (i : Nat) (aki bki : Int)
    (js : List Nat) (st : HTable × HTable)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (_hi : i < n) (hjs_lt : ∀ j ∈ js, i < j ∧ j < n) (hjs_pw : js.Pairwise (· < ·)) :
    let res := DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateRow ak bk p i aki bki js st
    ValidShape n res.1 ∧ ValidShape n res.2 ∧
    ∀ u v : Fin n,
      (u.val = i ∧ v.val ∈ js →
        hView res.1 u v = hView st.1 u v - (aki * ak.getD v.val 0 + bki * bk.getD v.val 0) / p ∧
        hView res.2 u v = hView st.2 u v - (aki * bk.getD v.val 0 - bki * ak.getD v.val 0) / p) ∧
      (v.val = i ∧ u.val ∈ js →
        hView res.1 u v = hView st.1 v u - (aki * ak.getD u.val 0 + bki * bk.getD u.val 0) / p ∧
        hView res.2 u v = -(hView st.2 v u - (aki * bk.getD u.val 0 - bki * ak.getD u.val 0) / p)) ∧
      (¬(u.val = i ∧ v.val ∈ js) → ¬(v.val = i ∧ u.val ∈ js) →
        hView res.1 u v = hView st.1 u v ∧ hView res.2 u v = hView st.2 u v) := by
  induction js generalizing st with
  | nil =>
    simp [DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateRow, hs1, hs2]
  | cons j rest ih =>
    rcases st with ⟨A, B⟩
    dsimp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateRow]
    have hj_lt : i < j ∧ j < n := hjs_lt j List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, i < x ∧ x < n := fun x hx => hjs_lt x (List.mem_cons_of_mem _ hx)
    have ⟨hj_rest, hrest_pw⟩ := List.pairwise_cons.mp hjs_pw
    set akj := ak.getD j 0
    set bkj := bk.getD j 0
    set da := (aki * akj + bki * bkj) / p
    set db := (aki * bkj - bki * akj) / p
    set aij := DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt A i j - da
    set bij := DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt B i j - db
    set A1 := DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt A i j aij
    set A2 := DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt A1 j i aij
    set B1 := DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt B i j bij
    set B2 := DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt B1 j i (-bij)
    have hA1 := setAt_shape hs1 i j aij
    have hA2 := setAt_shape hA1 j i aij
    have hB1 := setAt_shape hs2 i j bij
    have hB2 := setAt_shape hB1 j i (-bij)
    have ih' := ih (A2, B2) hA2 hB2 hrest_lt hrest_pw
    obtain ⟨hs1', hs2', hstep⟩ := ih'
    refine ⟨hs1', hs2', fun u v => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hstep u v
    have hA2v : hView A2 u v = if u.val = j ∧ v.val = i then aij else if u.val = i ∧ v.val = j then aij else hView A u v := by
      rw [hView_setAt hA1, hView_setAt hs1]
    have hB2v : hView B2 u v = if u.val = j ∧ v.val = i then -bij else if u.val = i ∧ v.val = j then bij else hView B u v := by
      rw [hView_setAt hB1, hView_setAt hs2]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, hv⟩
      rcases List.mem_cons.mp hv with hvj | hvr
      · have hnot1 : ¬(u.val = i ∧ v.val ∈ rest) := fun h => by
          have := hj_rest v.val h.2; omega
        have hnot2 : ¬(v.val = i ∧ u.val ∈ rest) := fun h => by omega
        obtain ⟨ha, hb⟩ := h3 hnot1 hnot2
        rw [ha, hb, hA2v, hB2v]
        have hji : ¬(u.val = j ∧ v.val = i) := by omega
        rw [ite_eq_right hji, ite_eq_left ⟨hu, hvj⟩, ite_eq_right hji, ite_eq_left ⟨hu, hvj⟩]
        have hgetA : DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt A i j = hView A u v := by
          unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt hView; rw [hu, hvj]
        have hgetB : DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt B i j = hView B u v := by
          unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt hView; rw [hu, hvj]
        simp [aij, bij, da, db, akj, bkj, hgetA, hgetB, hvj]
      · obtain ⟨ha, hb⟩ := h1 ⟨hu, hvr⟩
        rw [ha, hb, hA2v, hB2v]
        have hvr' := hj_rest v.val hvr
        have hji : ¬(u.val = j ∧ v.val = i) := by omega
        have hij : ¬(u.val = i ∧ v.val = j) := by omega
        simp [hji, hij]
    · rintro ⟨hv, hu⟩
      rcases List.mem_cons.mp hu with huj | hur
      · have hnot1 : ¬(u.val = i ∧ v.val ∈ rest) := fun h => by omega
        have hnot2 : ¬(v.val = i ∧ u.val ∈ rest) := fun h => by
          have := hj_rest u.val h.2; omega
        obtain ⟨ha, hb⟩ := h3 hnot1 hnot2
        rw [ha, hb, hA2v, hB2v]
        simp only [huj, hv, and_self, ↓reduceIte, aij, bij, da, db, akj, bkj]
        have hgetA : DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt A i j = hView A v u := by
          unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt hView; rw [hv, huj]
        have hgetB : DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt B i j = hView B v u := by
          unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt hView; rw [hv, huj]
        rw [hgetA, hgetB]; exact ⟨rfl, rfl⟩
      · obtain ⟨ha, hb⟩ := h2 ⟨hv, hur⟩
        have hur' := hj_rest u.val hur
        have hA2vu : hView A2 v u = hView A v u := by
          rw [hView_setAt hA1, hView_setAt hs1]
          have h1' : ¬(v.val = j ∧ u.val = i) := by omega
          have h2' : ¬(v.val = i ∧ u.val = j) := by omega
          simp [h1', h2']
        have hB2vu : hView B2 v u = hView B v u := by
          rw [hView_setAt hB1, hView_setAt hs2]
          have h1' : ¬(v.val = j ∧ u.val = i) := by omega
          have h2' : ¬(v.val = i ∧ u.val = j) := by omega
          simp [h1', h2']
        rw [ha, hb, hA2vu, hB2vu]; exact ⟨rfl, rfl⟩
    · intro hnot1 hnot2
      have hn1r : ¬(u.val = i ∧ v.val ∈ rest) := fun h => hnot1 ⟨h.1, List.mem_cons_of_mem _ h.2⟩
      have hn2r : ¬(v.val = i ∧ u.val ∈ rest) := fun h => hnot2 ⟨h.1, List.mem_cons_of_mem _ h.2⟩
      obtain ⟨ha, hb⟩ := h3 hn1r hn2r
      rw [ha, hb, hA2v, hB2v]
      have hji : ¬(u.val = j ∧ v.val = i) := fun h => hnot2 ⟨h.2, h.1 ▸ List.mem_cons_self⟩
      have hij : ¬(u.val = i ∧ v.val = j) := fun h => hnot1 ⟨h.1, h.2 ▸ List.mem_cons_self⟩
      simp [hji, hij]

private theorem updateAll_spec (ak bk : Array Int) (p diagShift : Int)
    (act : List Nat) (st : HTable × HTable)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (hact_lt : ∀ x ∈ act, x < n) (hact_pw : act.Pairwise (· < ·)) :
    let res := DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateAll ak bk p diagShift act st
    ValidShape n res.1 ∧ ValidShape n res.2 ∧
    ∀ u v : Fin n,
      (u = v ∧ u.val ∈ act →
        hView res.1 u v = hView st.1 u u -
          (ak.getD u.val 0 * ak.getD u.val 0 + bk.getD u.val 0 * bk.getD u.val 0 + p - 1) / p - diagShift ∧
        hView res.2 u v = hView st.2 u u) ∧
      (u.val < v.val ∧ u.val ∈ act ∧ v.val ∈ act →
        hView res.1 u v = hView st.1 u v - (ak.getD u.val 0 * ak.getD v.val 0 + bk.getD u.val 0 * bk.getD v.val 0) / p ∧
        hView res.2 u v = hView st.2 u v - (ak.getD u.val 0 * bk.getD v.val 0 - bk.getD u.val 0 * ak.getD v.val 0) / p) ∧
      (v.val < u.val ∧ u.val ∈ act ∧ v.val ∈ act →
        hView res.1 u v = hView st.1 v u - (ak.getD v.val 0 * ak.getD u.val 0 + bk.getD v.val 0 * bk.getD u.val 0) / p ∧
        hView res.2 u v = -(hView st.2 v u - (ak.getD v.val 0 * bk.getD u.val 0 - bk.getD v.val 0 * ak.getD u.val 0) / p)) ∧
      (¬(u.val ∈ act ∧ v.val ∈ act) →
        hView res.1 u v = hView st.1 u v ∧ hView res.2 u v = hView st.2 u v) := by
  induction act generalizing st with
  | nil =>
    simp [DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateAll, hs1, hs2]
  | cons i rest ih =>
    rcases st with ⟨A, B⟩
    dsimp only [DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateAll]
    have hi : i < n := hact_lt i List.mem_cons_self
    have ⟨hi_rest, hrest_pw⟩ := List.pairwise_cons.mp hact_pw
    have hrest_lt : ∀ x ∈ rest, x < n := fun x hx => hact_lt x (List.mem_cons_of_mem _ hx)
    have hrest_gt : ∀ x ∈ rest, i < x ∧ x < n := fun x hx => ⟨hi_rest x hx, hrest_lt x hx⟩
    set aki := ak.getD i 0
    set bki := bk.getD i 0
    set aii := DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt A i i - (aki * aki + bki * bki + p - 1) / p - diagShift
    set A1 := DiskCovering.N30.Lower.NativeKernel.NativeSchur.setAt A i i aii
    have hA1 := setAt_shape hs1 i i aii
    set mid := DiskCovering.N30.Lower.NativeKernel.NativeSchur.updateRow ak bk p i aki bki rest (A1, B)
    obtain ⟨hmid1, hmid2, hrow⟩ := updateRow_spec ak bk p i aki bki rest (A1, B) hA1 hs2 hi hrest_gt hrest_pw
    obtain ⟨hfin1, hfin2, hall⟩ := ih mid hmid1 hmid2 hrest_lt hrest_pw
    refine ⟨hfin1, hfin2, fun u v => ?_⟩
    obtain ⟨ha_eq, ha_lt, ha_gt, ha_out⟩ := hall u v
    obtain ⟨hr_ij, hr_ji, hr_out⟩ := hrow u v
    have hA1uv : ∀ x y : Fin n, hView A1 x y = if x.val = i ∧ y.val = i then aii else hView A x y :=
      fun x y => hView_setAt hs1 i i aii x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, hu⟩
      rcases List.mem_cons.mp hu with hui | hur
      · have hnotin : ¬(u.val ∈ rest ∧ u.val ∈ rest) := fun h => by have := hi_rest u.val h.1; omega
        obtain ⟨f1, f2⟩ := ha_out hnotin
        have hn1 : ¬(u.val = i ∧ u.val ∈ rest) := fun h => by have := hi_rest u.val h.2; omega
        obtain ⟨m1, m2⟩ := hr_out hn1 hn1
        rw [f1, f2, m1, m2, hA1uv]
        simp only [hui, and_self, ↓reduceIte, aii, aki, bki]
        have hgetA : DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt A i i = hView A u u := by
          unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.getAt hView; rw [hui]
        rw [hgetA]; simp
      · obtain ⟨f1, f2⟩ := ha_eq ⟨rfl, hur⟩
        have hne : u.val ≠ i := by have := hi_rest u.val hur; omega
        obtain ⟨m1, m2⟩ := hr_out (fun h => hne h.1) (fun h => hne h.1)
        rw [f1, f2, m1, m2, hA1uv]
        simp [hne]
    · rintro ⟨huv, hu, hv⟩
      rcases List.mem_cons.mp hu with hui | hur
      · have hvr : v.val ∈ rest := by
          rcases List.mem_cons.mp hv with hvi | hvr
          · omega
          · exact hvr
        have hnotin : ¬(u.val ∈ rest ∧ v.val ∈ rest) := fun h => by have := hi_rest u.val h.1; omega
        obtain ⟨f1, f2⟩ := ha_out hnotin
        obtain ⟨m1, m2⟩ := hr_ij ⟨hui, hvr⟩
        rw [f1, f2, m1, m2, hA1uv]
        have hvi : v.val ≠ i := by omega
        simp [hui, hvi, aki, bki]
      · have hvr : v.val ∈ rest := by
          rcases List.mem_cons.mp hv with hvi | hvr
          · have := hi_rest u.val hur; omega
          · exact hvr
        obtain ⟨f1, f2⟩ := ha_lt ⟨huv, hur, hvr⟩
        have hui : u.val ≠ i := by have := hi_rest u.val hur; omega
        have hvi : v.val ≠ i := by have := hi_rest v.val hvr; omega
        obtain ⟨m1, m2⟩ := hr_out (fun h => hui h.1) (fun h => hvi h.1)
        rw [f1, f2, m1, m2, hA1uv]
        simp [hui]
    · rintro ⟨hvu, hu, hv⟩
      rcases List.mem_cons.mp hv with hvi | hvr
      · have hur : u.val ∈ rest := by
          rcases List.mem_cons.mp hu with hui | hur
          · omega
          · exact hur
        have hnotin : ¬(u.val ∈ rest ∧ v.val ∈ rest) := fun h => by have := hi_rest v.val h.2; omega
        obtain ⟨f1, f2⟩ := ha_out hnotin
        obtain ⟨m1, m2⟩ := hr_ji ⟨hvi, hur⟩
        rw [f1, f2, m1, m2, hA1uv]
        have hui : u.val ≠ i := by omega
        simp [hvi, hui, aki, bki]
      · have hur : u.val ∈ rest := by
          rcases List.mem_cons.mp hu with hui | hur
          · have := hi_rest v.val hvr; omega
          · exact hur
        obtain ⟨f1, f2⟩ := ha_gt ⟨hvu, hur, hvr⟩
        have hui : u.val ≠ i := by have := hi_rest u.val hur; omega
        have hvi : v.val ≠ i := by have := hi_rest v.val hvr; omega
        obtain ⟨m1, m2⟩ := (hrow v u).2.2 (fun h => hvi h.1) (fun h => hui h.1)
        rw [f1, f2, m1, m2, hA1uv]
        simp [hvi]
    · intro hnot
      have hnotr : ¬(u.val ∈ rest ∧ v.val ∈ rest) := fun h =>
        hnot ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
      obtain ⟨f1, f2⟩ := ha_out hnotr
      have hn1 : ¬(u.val = i ∧ v.val ∈ rest) := fun h =>
        hnot ⟨h.1 ▸ List.mem_cons_self, List.mem_cons_of_mem _ h.2⟩
      have hn2 : ¬(v.val = i ∧ u.val ∈ rest) := fun h =>
        hnot ⟨List.mem_cons_of_mem _ h.2, h.1 ▸ List.mem_cons_self⟩
      obtain ⟨m1, m2⟩ := hr_out hn1 hn2
      rw [f1, f2, m1, m2, hA1uv]
      have hne : ¬(u.val = i ∧ v.val = i) := fun h =>
        hnot ⟨h.1 ▸ List.mem_cons_self, h.2 ▸ List.mem_cons_self⟩
      simp [hne]

private theorem runSchur_eq (k : Nat) (st st' : HTable × HTable)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (hdiag : ∀ i : Fin n, k ≤ i.val → hView st.2 i i = 0)
    (hag : AgreeFrom (n := n) k st st') :
    DiskCovering.N30.Lower.NativeKernel.NativeSchur.runSchur n k st = Energy.Schur.Exact.HermitianSchur.runSchur (n := n) k st' := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeSchur.runSchur Energy.Schur.Exact.HermitianSchur.runSchur
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    rcases st with ⟨A, B⟩
    let kf : Fin n := ⟨k, hk⟩
    have hp : (A.getD k #[]).getD k 0 = hView st'.1 kf kf :=
      (hag kf kf le_rfl le_rfl).1
    have hak : ∀ j : Fin n, k ≤ j.val → (A.getD k #[]).getD j.val 0 = hView st'.1 kf j :=
      fun j hj => (hag kf j le_rfl hj).1
    have hbk : ∀ j : Fin n, k ≤ j.val → (B.getD k #[]).getD j.val 0 = hView st'.2 kf j :=
      fun j hj => (hag kf j le_rfl hj).2
    rw [hp]
    by_cases hp0 : (hView st'.1 kf kf == 0) = true
    · simp only [kf] at hp0 ⊢
      simp only [hp0, ↓reduceIte]
      have hemp : (DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive (A.getD k #[]) (B.getD k #[]) k n []).isEmpty =
          (List.finRange n).all (fun j =>
            if k < j.val then hView st'.1 kf j == 0 && hView st'.2 kf j == 0 else true) := by
        obtain ⟨hmem, _⟩ := collectActive_spec (A.getD k #[]) (B.getD k #[]) k n [] (by simp) List.Pairwise.nil
        apply Bool.eq_iff_iff.mpr
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, List.all_eq_true]
        constructor
        · intro h j _
          split_ifs with hkj
          · have hnj := h j.val
            rw [hmem] at hnj
            have hzero : ¬((A.getD k #[]).getD j.val 0 ≠ 0 ∨ (B.getD k #[]).getD j.val 0 ≠ 0) :=
              fun hnz => hnj (Or.inl ⟨j.isLt, hkj, hnz⟩)
            rw [hak j (Nat.le_of_lt hkj), hbk j (Nat.le_of_lt hkj)] at hzero
            simp only [not_or, not_ne_iff] at hzero
            simp [hzero.1, hzero.2]
          · rfl
        · intro h x hx
          rw [hmem] at hx
          rcases hx with ⟨hxn, hkx, hnz⟩ | hx
          · have hj := h ⟨x, hxn⟩ (List.mem_finRange _)
            simp only [hkx, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hj
            rw [hak ⟨x, hxn⟩ (Nat.le_of_lt hkx), hbk ⟨x, hxn⟩ (Nat.le_of_lt hkx)] at hnz
            rcases hnz with h1 | h2
            · exact h1 hj.1
            · exact h2 hj.2
          · exact List.not_mem_nil hx
      rw [hemp]
      split_ifs with hall
      · exact runSchur_eq (k + 1) (A, B) st' hs1 hs2
          (fun i hi => hdiag i (by omega))
          (fun i j hi hj => hag i j (by omega) (by omega))
      · rfl
    · simp only [kf] at hp0 ⊢
      simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < hView st'.1 ⟨k, hk⟩ ⟨k, hk⟩
      · simp only [hpos, ↓reduceIte]
        let act := DiskCovering.N30.Lower.NativeKernel.NativeSchur.collectActive (A.getD k #[]) (B.getD k #[]) k n []
        obtain ⟨hmem, hpw⟩ := collectActive_spec (A.getD k #[]) (B.getD k #[]) k n [] (by simp) List.Pairwise.nil
        have hact_lt : ∀ x ∈ act, x < n := fun x hx => by
          rcases (hmem x).mp hx with ⟨hxn, _, _⟩ | hx
          · exact hxn
          · exact (List.not_mem_nil hx).elim
        have hlen : act.length = hActiveCount (hView st'.1) (hView st'.2) kf := by
          have h1 := collectActive_length hk (A, B)
          rw [h1]
          unfold hActiveCount
          congr 1
          apply List.filter_congr
          intro j _
          unfold hActive
          by_cases hkj : k < j.val
          · simp only [kf, hkj, decide_true, Bool.true_and]
            rw [← hak j (Nat.le_of_lt hkj), ← hbk j (Nat.le_of_lt hkj)]
            rfl
          · simp [kf, hkj]
        have hact_iff : ∀ u : Fin n, u.val ∈ act ↔ hActive (hView st'.1) (hView st'.2) kf u = true := by
          intro u
          rw [hmem]
          simp only [List.not_mem_nil, or_false, hActive, Bool.and_eq_true, decide_eq_true_eq,
            Bool.or_eq_true, bne_iff_ne]
          constructor
          · rintro ⟨_, hku, hnz⟩
            rw [hak u (Nat.le_of_lt hku), hbk u (Nat.le_of_lt hku)] at hnz
            exact ⟨hku, hnz⟩
          · rintro ⟨hku, hnz⟩
            refine ⟨u.isLt, hku, ?_⟩
            rw [hak u (Nat.le_of_lt hku), hbk u (Nat.le_of_lt hku)]
            exact hnz
        dsimp only [kf] at hact_iff hlen hak hbk
        obtain ⟨hs1', hs2', hupd⟩ := updateAll_spec (A.getD k #[]) (B.getD k #[])
          (hView st'.1 ⟨k, hk⟩ ⟨k, hk⟩) (2 * Int.ofNat (act.length - 1)) act (A, B) hs1 hs2 hact_lt hpw
        refine runSchur_eq (k + 1) _ _ hs1' hs2' ?_ ?_
        · intro i hi
          obtain ⟨heq, _, _, hout⟩ := hupd i i
          by_cases hia : i.val ∈ act
          · rw [(heq ⟨rfl, hia⟩).2]; exact hdiag i (by omega)
          · rw [(hout (fun h => hia h.1)).2]; exact hdiag i (by omega)
        · intro u v hu hv
          rw [hView_hOfMatrix, hView_hOfMatrix]
          have hku : ¬(u.val ≤ k ∨ v.val ≤ k) := by omega
          obtain ⟨heq, hlt, hgt, hout⟩ := hupd u v
          have haguv := hag u v (by omega) (by omega)
          have hagvu := hag v u (by omega) (by omega)
          unfold elimA elimB
          simp only [hku, ↓reduceIte]
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte]
            by_cases hua : u.val ∈ act
            · have hactu := (hact_iff u).mp hua
              simp only [hactu, ↓reduceIte]
              obtain ⟨ha, hb⟩ := heq ⟨rfl, hua⟩
              rw [ha, hb, haguv.1, hdiag u (by omega), hlen,
                hak u (by omega), hbk u (by omega)]
              exact ⟨rfl, rfl⟩
            · have hactu : hActive (hView st'.1) (hView st'.2) ⟨k, hk⟩ u = false :=
                Bool.eq_false_iff.mpr fun h => hua ((hact_iff u).mpr h)
              simp only [hactu, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨ha, hb⟩ := hout (fun h => hua h.1)
              rw [ha, hb, haguv.1, hdiag u (by omega)]
              exact ⟨rfl, rfl⟩
          · simp only [huv, ↓reduceIte]
            by_cases hboth : u.val ∈ act ∧ v.val ∈ act
            · have hactu := (hact_iff u).mp hboth.1
              have hactv := (hact_iff v).mp hboth.2
              simp only [hactu, hactv, Bool.and_self, ↓reduceIte]
              by_cases hltv : u.val < v.val
              · simp only [hltv, ↓reduceIte]
                obtain ⟨ha, hb⟩ := hlt ⟨hltv, hboth.1, hboth.2⟩
                rw [ha, hb, haguv.1, haguv.2,
                  hak u (by omega), hak v (by omega), hbk u (by omega), hbk v (by omega)]
                exact ⟨rfl, rfl⟩
              · have hgtv : v.val < u.val := by
                  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
                  omega
                simp only [hltv, ↓reduceIte]
                obtain ⟨ha, hb⟩ := hgt ⟨hgtv, hboth.1, hboth.2⟩
                rw [ha, hb, hagvu.1, hagvu.2,
                  hak u (by omega), hak v (by omega), hbk u (by omega), hbk v (by omega)]
                exact ⟨rfl, rfl⟩
            · have hbothf : (hActive (hView st'.1) (hView st'.2) ⟨k, hk⟩ u &&
                  hActive (hView st'.1) (hView st'.2) ⟨k, hk⟩ v) = false := by
                rw [Bool.and_eq_false_iff]
                by_cases hu' : u.val ∈ act
                · right; exact Bool.eq_false_iff.mpr fun h => hboth ⟨hu', (hact_iff v).mpr h⟩
                · left; exact Bool.eq_false_iff.mpr fun h => hu' ((hact_iff u).mpr h)
              simp only [hbothf, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨ha, hb⟩ := hout hboth
              rw [ha, hb, haguv.1, haguv.2]
              exact ⟨rfl, rfl⟩
      · simp only [hpos, ↓reduceIte]
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
termination_by n - k

theorem fastCheck_eq_check (ts : Terms n) : fastCheck ts = check ts := by
  unfold fastCheck check
  obtain ⟨hs1, hs2, hdiag⟩ := buildTablesAux_invariants (commonDen ts * 2 ^ 32) ts (hZero n, hZero n)
    (hZero_shape n) (hZero_shape n) (fun i => hView_hZero i i)
  exact runSchur_eq 0 _ _ hs1 hs2 (fun i _ => hdiag i) (fun _ _ _ _ => ⟨rfl, rfl⟩)

private theorem rod_le (rs : List (Energy.Graph.Physical.Rod n)) (z : Fin n → Point) (r : ℝ)
    (h : ∀ e ∈ rs, sqDist (z e.1.1) (z e.1.2) ≤ r^2) :
    eval z (rods rs) ≤ 4 * ((rs.map Prod.snd).sum : Nat) * r^2 := by
  induction rs with
  | nil => simp [rods, eval]
  | cons x xs ih =>
    have hx := mul_le_mul_of_nonneg_left (h x List.mem_cons_self)
      (show (0 : ℝ) ≤ 4 * (x.2 : ℝ) by positivity)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [rods, List.map_cons, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, List.sum_cons, Nat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at ht ⊢
    linarith only [ht, hx]

private theorem price_eq (ps : List (Energy.Graph.Physical.Price n)) (z : Fin n → Point)
    (h : ∀ t ∈ ps, sqNorm (z t.1) = 1) :
    eval z (prices ps) = 4 * ((ps.map Prod.snd).sum : Int) := by
  induction ps with
  | nil => simp [prices, eval]
  | cons t ts ih =>
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [prices, List.map_cons, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, List.sum_cons, Int.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, h t List.mem_cons_self, mul_one] at ht ⊢
    linarith only [ht]

private theorem turn_eq (es : List (Energy.Graph.Physical.Edge n)) (z : Fin n → Point) :
    eval z (turns es) = Energy.Graph.Physical.twiceArea es z := by
  induction es with
  | nil => simp [turns, Energy.Graph.Physical.twiceArea, eval]
  | cons e es ih =>
    simpa [turns, Energy.Graph.Physical.twiceArea, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval] using
      (congrArg (fun t => cross (z e.1) (z e.2) + t) ih)

theorem budget (s : Energy.Graph.Physical.System n) (h : valid s = true) (z : Fin n → Point) (r : ℝ)
    (hr : ∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ r^2)
    (hu : ∀ e ∈ s.prices, sqNorm (z e.1) = 1) :
    (s.anchorPrice : ℝ) * (Energy.Graph.Physical.twiceArea s.anchors z / 2) ≤
      ((s.rods.map Prod.snd).sum : Nat)*r^2 + ((s.prices.map Prod.snd).sum : Int) +
      (s.shellPrice : ℝ)*(Energy.Graph.Physical.twiceArea s.shell z / 2) := by
  rw [valid, fastCheck_eq_check] at h
  have hp := check_sound (relabel Fin.rev (terms s)) h (z ∘ Fin.rev)
  rw [eval_relabel] at hp
  have hz : (z ∘ Fin.rev) ∘ Fin.rev = z := by funext i; simp [Function.comp_def]
  rw [hz] at hp
  simp only [terms, eval_append, eval_scale, turn_eq, price_eq _ _ hu,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast] at hp
  linarith only [hp, rod_le s.rods z r hr]

end DiskCovering.N30.Lower.B18.Terminal.Sparse
