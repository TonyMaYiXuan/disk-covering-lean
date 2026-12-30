module

public import DiskCovering.N27.Lower.NativeKernel
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge
public import DiskCovering.N27.Lower.Residual.SeventhPhaseBatch
public import DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch
public import DiskCovering.N27.Lower.Residual.SourceChecker
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate

@[expose] public section

/-!
Kernel-proved soundness and equivalence bridges connecting the pure-`Init`
`N27Native` posterior kernels (`NativeKernel` Sections 11–14) to the exact
mathematical specifications (`RationalHarmonicCertificate`, `ElementaryPhaseBatch`,
`SeventhPhaseBatch`, `HomogeneousPhaseBatch`, and `SourceChecker`).
-/
namespace DiskCovering.N27.Lower.Residual.Posterior.NativeBridge

open scoped BigOperators
open DiskCovering.N27.Lower.NativeKernel
open DiskCovering.N27.Lower.Classification.NativeKernelBridge
open DiskCovering.Exact.Interval

/-! ## Generic `Fin` / `Array` helpers -/

private theorem array_getBang_eq {α : Type} [Inhabited α] (a : Array α) (i : Nat)
    (hi : i < a.size) : a[i]! = a[i] := by
  simp [getElem!_pos, hi]

private theorem array_size_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

private theorem array_getBang_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
  rw [array_getBang_eq (a.set i v hi) j (by simpa using hj), array_getBang_eq a j hj]
  by_cases h : i = j
  · subst h; simp
  · simp [Array.getElem_set, h]

private theorem harmonicAddCell_size (a : Array ℚ) (idx : Nat) (d : ℚ) :
    (harmonicAddCell a idx d).size = a.size :=
  array_size_set! _ _ _

private theorem harmonicAddCell_getBang (a : Array ℚ) (idx j : Nat) (d : ℚ)
    (hi : idx < a.size) (hj : j < a.size) :
    (harmonicAddCell a idx d)[j]! = a[j]! + if idx = j then d else 0 := by
  unfold harmonicAddCell
  rw [array_getBang_set! a idx j _ hi hj]
  by_cases h : idx = j
  · subst h; simp; rfl
  · simp [h]

private theorem flat_idx_lt {m n : Nat} (i : Fin m) (j : Fin n) : i.val * n + j.val < m * n := by
  have h1 : i.val + 1 ≤ m := i.isLt
  calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n h1

private theorem flat_idx_eq_iff {n : Nat} {i₁ i₂ j₁ j₂ : Nat} (hj₁ : j₁ < n) (hj₂ : j₂ < n) :
    i₁ * n + j₁ = i₂ * n + j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hn : 0 < n := by omega
    have hdiv : (j₁ + i₁ * n) / n = (j₂ + i₂ * n) / n := congrArg (· / n) (by linarith)
    have hmod : (j₁ + i₁ * n) % n = (j₂ + i₂ * n) % n := congrArg (· % n) (by linarith)
    rw [Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
    omega
  · rintro ⟨rfl, rfl⟩; rfl

private theorem array_ofFn_getBang {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hlt : i.val < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact i.isLt
  rw [array_getBang_eq (Array.ofFn f) _ hlt, Array.getElem_ofFn]

private theorem sum_range_dite {n : Nat} (f : Fin n → ℚ) :
    (∑ m ∈ Finset.range n, if hm : m < n then f ⟨m, hm⟩ else 0) = ∑ x : Fin n, f x := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => if hm : m < n then f ⟨m, hm⟩ else 0)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [x.isLt, ↓reduceDIte]

private theorem rat_add_eq (a b : ℚ) : Rat.add a b = a + b := rfl
private theorem rat_sub_eq (a b : ℚ) : Rat.sub a b = a - b := rfl
private theorem rat_mul_eq (a b : ℚ) : Rat.mul a b = a * b := rfl
private theorem rat_div_eq (a b : ℚ) : Rat.div a b = a / b := rfl
private theorem rat_neg_eq (a : ℚ) : Rat.neg a = -a := rfl

/-! ## Section A: Harmonic checker & untrusted proposal bridge -/

section Harmonic

private def edgeLapTerm {a f e : Nat} (edges : Fin e → Fin (a + f) × Fin (a + f))
    (weights : Fin e → ℚ) (k i j : Nat) : ℚ :=
  if hk : k < e then
    if hi : i < f then
      if hj : j < f then
        weights ⟨k, hk⟩ *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges ⟨k, hk⟩ (Fin.natAdd a ⟨i, hi⟩) *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges ⟨k, hk⟩ (Fin.natAdd a ⟨j, hj⟩)
      else 0
    else 0
  else 0

private def edgeBndTerm {a f e : Nat} (edges : Fin e → Fin (a + f) × Fin (a + f))
    (weights : Fin e → ℚ) (k i j : Nat) : ℚ :=
  if hk : k < e then
    if hi : i < f then
      if hj : j < a then
        weights ⟨k, hk⟩ *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges ⟨k, hk⟩ (Fin.natAdd a ⟨i, hi⟩) *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges ⟨k, hk⟩ (Fin.castAdd f ⟨j, hj⟩)
      else 0
    else 0
  else 0

private theorem incidence_nat_eq {n e : Nat} (edges : Fin e → Fin n × Fin n) (k : Fin e) (v : Fin n) :
    DiskCovering.Energy.Harmonic.DirichletResponse.incidence (R := ℚ) edges k v =
      (if (edges k).1.val = v.val then 1 else 0) - (if (edges k).2.val = v.val then 1 else 0) := by
  unfold DiskCovering.Energy.Harmonic.DirichletResponse.incidence
  simp [Fin.ext_iff]

private theorem harmonicLapBndLoop_spec {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (k : Nat) (hk : k ≤ e) (lap bnd : Array ℚ)
    (hlapS : lap.size = f * f) (hbndS : bnd.size = f * a)
    (hlap : ∀ (i j : Fin f),
      lap[i.val * f + j.val]! = ∑ m ∈ Finset.range k, edgeLapTerm edges weights m i.val j.val)
    (hbnd : ∀ (i : Fin f) (j : Fin a),
      bnd[i.val * a + j.val]! = ∑ m ∈ Finset.range k, edgeBndTerm edges weights m i.val j.val) :
    let res := harmonicLapBndLoop a f e
      (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))
      (Array.ofFn weights) k lap bnd
    res.1.size = f * f ∧ res.2.size = f * a ∧
    (∀ (i j : Fin f),
      res.1[i.val * f + j.val]! = ∑ m ∈ Finset.range e, edgeLapTerm edges weights m i.val j.val) ∧
    (∀ (i : Fin f) (j : Fin a),
      res.2[i.val * a + j.val]! = ∑ m ∈ Finset.range e, edgeBndTerm edges weights m i.val j.val) := by
  unfold harmonicLapBndLoop
  by_cases hlt : k < e
  · simp only [hlt, ↓reduceIte]
    have hed : (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))[k]! =
        ((edges ⟨k, hlt⟩).1.val, (edges ⟨k, hlt⟩).2.val) :=
      array_ofFn_getBang (fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val)) ⟨k, hlt⟩
    have hw : (Array.ofFn weights)[k]! = weights ⟨k, hlt⟩ := array_ofFn_getBang weights ⟨k, hlt⟩
    rw [hed, hw]
    dsimp only
    set s := (edges ⟨k, hlt⟩).1.val with hs_def
    set t := (edges ⟨k, hlt⟩).2.val with ht_def
    set w := weights ⟨k, hlt⟩ with hw_def
    have hs_lt : s < a + f := (edges ⟨k, hlt⟩).1.isLt
    have ht_lt : t < a + f := (edges ⟨k, hlt⟩).2.isLt
    have hstep :
        let p :=
          if (s == t || w == 0) = true then (lap, bnd)
          else if a ≤ s then
            let si := s - a
            if a ≤ t then
              let ti := t - a
              let nw := Rat.neg w
              let l1 := harmonicAddCell lap (si * f + si) w
              let l2 := harmonicAddCell l1 (ti * f + ti) w
              let l3 := harmonicAddCell l2 (si * f + ti) nw
              let l4 := harmonicAddCell l3 (ti * f + si) nw
              (l4, bnd)
            else
              let l1 := harmonicAddCell lap (si * f + si) w
              let b1 := harmonicAddCell bnd (si * a + t) (Rat.neg w)
              (l1, b1)
          else if a ≤ t then
            let ti := t - a
            let l1 := harmonicAddCell lap (ti * f + ti) w
            let b1 := harmonicAddCell bnd (ti * a + s) (Rat.neg w)
            (l1, b1)
          else (lap, bnd)
        p.1.size = f * f ∧ p.2.size = f * a ∧
        (∀ (i j : Fin f),
          p.1[i.val * f + j.val]! = ∑ m ∈ Finset.range (k + 1), edgeLapTerm edges weights m i.val j.val) ∧
        (∀ (i : Fin f) (j : Fin a),
          p.2[i.val * a + j.val]! = ∑ m ∈ Finset.range (k + 1), edgeBndTerm edges weights m i.val j.val) := by
      dsimp only
      by_cases hskip : (s == t || w == 0) = true
      · simp only [hskip, ↓reduceIte]
        have hst_or_w : s = t ∨ w = 0 := by
          simpa only [Bool.or_eq_true, beq_iff_eq] using hskip
        refine ⟨hlapS, hbndS, ?_, ?_⟩
        · intro i j
          rw [Finset.sum_range_succ, ← hlap i j]
          have hzero : edgeLapTerm edges weights k i.val j.val = 0 := by
            simp only [edgeLapTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq, ← hs_def, ← ht_def, ← hw_def]
            rcases hst_or_w with hst | hw0
            · rw [hst]; ring
            · rw [hw0]; ring
          rw [hzero, add_zero]
        · intro i j
          rw [Finset.sum_range_succ, ← hbnd i j]
          have hzero : edgeBndTerm edges weights k i.val j.val = 0 := by
            simp only [edgeBndTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq, ← hs_def, ← ht_def, ← hw_def]
            rcases hst_or_w with hst | hw0
            · rw [hst]; ring
            · rw [hw0]; ring
          rw [hzero, add_zero]
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hne : s ≠ t := by
          intro heq; apply hskip; simp [heq]
        by_cases has : a ≤ s
        · simp only [has, ↓reduceIte]
          have hsi : s - a < f := by omega
          by_cases hat : a ≤ t
          · simp only [hat, ↓reduceIte]
            have hti : t - a < f := by omega
            have hsi_ne_ti : s - a ≠ t - a := by omega
            have hs1 : (harmonicAddCell lap ((s - a) * f + (s - a)) w).size = f * f := by
              rw [harmonicAddCell_size, hlapS]
            have hs2 : (harmonicAddCell (harmonicAddCell lap ((s - a) * f + (s - a)) w) ((t - a) * f + (t - a)) w).size = f * f := by
              rw [harmonicAddCell_size, hs1]
            have hs3 : (harmonicAddCell (harmonicAddCell (harmonicAddCell lap ((s - a) * f + (s - a)) w) ((t - a) * f + (t - a)) w) ((s - a) * f + (t - a)) (Rat.neg w)).size = f * f := by
              rw [harmonicAddCell_size, hs2]
            have hs4 : (harmonicAddCell (harmonicAddCell (harmonicAddCell (harmonicAddCell lap ((s - a) * f + (s - a)) w) ((t - a) * f + (t - a)) w) ((s - a) * f + (t - a)) (Rat.neg w)) ((t - a) * f + (s - a)) (Rat.neg w)).size = f * f := by
              rw [harmonicAddCell_size, hs3]
            refine ⟨hs4, hbndS, ?_, ?_⟩
            · intro i j
              rw [Finset.sum_range_succ, ← hlap i j]
              have hlt_ss : (s - a) * f + (s - a) < f * f := flat_idx_lt ⟨s - a, hsi⟩ ⟨s - a, hsi⟩
              have hlt_tt : (t - a) * f + (t - a) < f * f := flat_idx_lt ⟨t - a, hti⟩ ⟨t - a, hti⟩
              have hlt_st : (s - a) * f + (t - a) < f * f := flat_idx_lt ⟨s - a, hsi⟩ ⟨t - a, hti⟩
              have hlt_ts : (t - a) * f + (s - a) < f * f := flat_idx_lt ⟨t - a, hti⟩ ⟨s - a, hsi⟩
              have hlt_ij : i.val * f + j.val < f * f := flat_idx_lt i j
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs3]; exact hlt_ts) (by rw [hs3]; exact hlt_ij)]
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs2]; exact hlt_st) (by rw [hs2]; exact hlt_ij)]
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs1]; exact hlt_tt) (by rw [hs1]; exact hlt_ij)]
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hlapS]; exact hlt_ss) (by rw [hlapS]; exact hlt_ij)]
              simp only [flat_idx_eq_iff hsi j.isLt, flat_idx_eq_iff hti j.isLt,
                edgeLapTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq,
                Fin.val_natAdd, ← hs_def, ← ht_def, ← hw_def, rat_neg_eq]
              have h1 : s = a + i.val ↔ s - a = i.val := by omega
              have h2 : t = a + i.val ↔ t - a = i.val := by omega
              have h3 : s = a + j.val ↔ s - a = j.val := by omega
              have h4 : t = a + j.val ↔ t - a = j.val := by omega
              simp only [h1, h2, h3, h4]
              by_cases hi1 : s - a = i.val <;> by_cases hi2 : t - a = i.val <;>
                by_cases hj1 : s - a = j.val <;> by_cases hj2 : t - a = j.val <;>
                (try omega) <;> simp [hi1, hi2, hj1, hj2] <;> split_ifs <;> (try omega) <;> ring
            · intro i j
              rw [Finset.sum_range_succ, ← hbnd i j]
              have hzero : edgeBndTerm edges weights k i.val j.val = 0 := by
                simp only [edgeBndTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq,
                  Fin.val_castAdd, ← hs_def, ← ht_def, ← hw_def]
                have h1 : s ≠ j.val := by omega
                have h2 : t ≠ j.val := by omega
                simp [h1, h2]
              rw [hzero, add_zero]
          · simp only [hat, ↓reduceIte]
            have ht_a : t < a := by omega
            have hs1 : (harmonicAddCell lap ((s - a) * f + (s - a)) w).size = f * f := by
              rw [harmonicAddCell_size, hlapS]
            have hb1 : (harmonicAddCell bnd ((s - a) * a + t) (Rat.neg w)).size = f * a := by
              rw [harmonicAddCell_size, hbndS]
            refine ⟨hs1, hb1, ?_, ?_⟩
            · intro i j
              rw [Finset.sum_range_succ, ← hlap i j]
              have hlt_ss : (s - a) * f + (s - a) < f * f := flat_idx_lt ⟨s - a, hsi⟩ ⟨s - a, hsi⟩
              have hlt_ij : i.val * f + j.val < f * f := flat_idx_lt i j
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hlapS]; exact hlt_ss) (by rw [hlapS]; exact hlt_ij)]
              simp only [flat_idx_eq_iff hsi j.isLt, edgeLapTerm, hlt, i.isLt, j.isLt, ↓reduceDIte,
                incidence_nat_eq, Fin.val_natAdd, ← hs_def, ← ht_def, ← hw_def]
              have h1 : s = a + i.val ↔ s - a = i.val := by omega
              have h2 : t ≠ a + i.val := by omega
              have h3 : s = a + j.val ↔ s - a = j.val := by omega
              have h4 : t ≠ a + j.val := by omega
              simp only [h1, h3, h2, h4, ↓reduceIte]
              by_cases hi1 : s - a = i.val <;> by_cases hj1 : s - a = j.val <;>
                simp [hi1, hj1]
            · intro i j
              rw [Finset.sum_range_succ, ← hbnd i j]
              have hlt_st : (s - a) * a + t < f * a := flat_idx_lt ⟨s - a, hsi⟩ ⟨t, ht_a⟩
              have hlt_ij : i.val * a + j.val < f * a := flat_idx_lt i j
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hbndS]; exact hlt_st) (by rw [hbndS]; exact hlt_ij)]
              simp only [flat_idx_eq_iff ht_a j.isLt, edgeBndTerm, hlt, i.isLt, j.isLt, ↓reduceDIte,
                incidence_nat_eq, Fin.val_natAdd, Fin.val_castAdd, ← hs_def, ← ht_def, ← hw_def, rat_neg_eq]
              have h1 : s = a + i.val ↔ s - a = i.val := by omega
              have h2 : t ≠ a + i.val := by omega
              have h3 : s ≠ j.val := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              by_cases hi1 : s - a = i.val <;> by_cases hj1 : t = j.val <;>
                simp [hi1, hj1]
        · simp only [has, ↓reduceIte]
          have hs_a : s < a := by omega
          by_cases hat : a ≤ t
          · simp only [hat, ↓reduceIte]
            have hti : t - a < f := by omega
            have hs1 : (harmonicAddCell lap ((t - a) * f + (t - a)) w).size = f * f := by
              rw [harmonicAddCell_size, hlapS]
            have hb1 : (harmonicAddCell bnd ((t - a) * a + s) (Rat.neg w)).size = f * a := by
              rw [harmonicAddCell_size, hbndS]
            refine ⟨hs1, hb1, ?_, ?_⟩
            · intro i j
              rw [Finset.sum_range_succ, ← hlap i j]
              have hlt_tt : (t - a) * f + (t - a) < f * f := flat_idx_lt ⟨t - a, hti⟩ ⟨t - a, hti⟩
              have hlt_ij : i.val * f + j.val < f * f := flat_idx_lt i j
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hlapS]; exact hlt_tt) (by rw [hlapS]; exact hlt_ij)]
              simp only [flat_idx_eq_iff hti j.isLt, edgeLapTerm, hlt, i.isLt, j.isLt, ↓reduceDIte,
                incidence_nat_eq, Fin.val_natAdd, ← hs_def, ← ht_def, ← hw_def]
              have h1 : s ≠ a + i.val := by omega
              have h2 : t = a + i.val ↔ t - a = i.val := by omega
              have h3 : s ≠ a + j.val := by omega
              have h4 : t = a + j.val ↔ t - a = j.val := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte]
              by_cases hi2 : t - a = i.val <;> by_cases hj2 : t - a = j.val <;>
                simp [hi2, hj2] <;> split_ifs <;> ring
            · intro i j
              rw [Finset.sum_range_succ, ← hbnd i j]
              have hlt_ts : (t - a) * a + s < f * a := flat_idx_lt ⟨t - a, hti⟩ ⟨s, hs_a⟩
              have hlt_ij : i.val * a + j.val < f * a := flat_idx_lt i j
              rw [harmonicAddCell_getBang _ _ _ _ (by rw [hbndS]; exact hlt_ts) (by rw [hbndS]; exact hlt_ij)]
              simp only [flat_idx_eq_iff hs_a j.isLt, edgeBndTerm, hlt, i.isLt, j.isLt, ↓reduceDIte,
                incidence_nat_eq, Fin.val_natAdd, Fin.val_castAdd, ← hs_def, ← ht_def, ← hw_def, rat_neg_eq]
              have h1 : s ≠ a + i.val := by omega
              have h2 : t = a + i.val ↔ t - a = i.val := by omega
              have h3 : t ≠ j.val := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              by_cases hi2 : t - a = i.val <;> by_cases hj1 : s = j.val <;>
                simp [hi2, hj1]
          · simp only [hat, ↓reduceIte]
            refine ⟨hlapS, hbndS, ?_, ?_⟩
            · intro i j
              rw [Finset.sum_range_succ, ← hlap i j]
              have hzero : edgeLapTerm edges weights k i.val j.val = 0 := by
                simp only [edgeLapTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq,
                  Fin.val_natAdd, ← hs_def, ← ht_def, ← hw_def]
                have h1 : s ≠ a + i.val := by omega
                have h2 : t ≠ a + i.val := by omega
                simp [h1, h2]
              rw [hzero, add_zero]
            · intro i j
              rw [Finset.sum_range_succ, ← hbnd i j]
              have hzero : edgeBndTerm edges weights k i.val j.val = 0 := by
                simp only [edgeBndTerm, hlt, i.isLt, j.isLt, ↓reduceDIte, incidence_nat_eq,
                  Fin.val_natAdd, ← hs_def, ← ht_def, ← hw_def]
                have h1 : s ≠ a + i.val := by omega
                have h2 : t ≠ a + i.val := by omega
                simp [h1, h2]
              rw [hzero, add_zero]
    rcases hstep with ⟨hlS', hbS', hl', hb'⟩
    exact harmonicLapBndLoop_spec edges weights (k + 1) hlt _ _ hlS' hbS' hl' hb'
  · have hke : k = e := by omega
    subst hke
    simp only [hlt, ↓reduceIte]
    exact ⟨hlapS, hbndS, hlap, hbnd⟩
termination_by e - k

private theorem harmonicLapBnd_spec {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ) :
    let res := harmonicLapBnd a f e
      (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))
      (Array.ofFn weights)
    res.1.size = f * f ∧ res.2.size = f * a ∧
    (∀ i j : Fin f, res.1[i.val * f + j.val]! =
      DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights i j) ∧
    (∀ (i : Fin f) (j : Fin a), res.2[i.val * a + j.val]! =
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights i j) := by
  unfold harmonicLapBnd
  have h := harmonicLapBndLoop_spec edges weights 0 (Nat.zero_le e)
    (Array.replicate (f * f) 0) (Array.replicate (f * a) 0)
    (Array.size_replicate ..) (Array.size_replicate ..)
    (fun i j => by
      have hlt := flat_idx_lt i j
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]
      simp)
    (fun i j => by
      have hlt := flat_idx_lt i j
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]
      simp)
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · intro i j
    rw [h3 i j]
    unfold DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian
      DiskCovering.Energy.Harmonic.DirichletResponse.laplacian
    rw [← sum_range_dite]
    apply Finset.sum_congr rfl
    intro m hm
    have hlt : m < e := Finset.mem_range.mp hm
    simp [edgeLapTerm, hlt, i.isLt, j.isLt]
  · intro i j
    rw [h4 i j]
    unfold DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock
      DiskCovering.Energy.Harmonic.DirichletResponse.laplacian
    rw [← sum_range_dite]
    apply Finset.sum_congr rfl
    intro m hm
    have hlt : m < e := Finset.mem_range.mp hm
    simp [edgeBndTerm, hlt, i.isLt, j.isLt]

private theorem harmonicFullResp_eq {a f : Nat} (resp : Matrix (Fin f) (Fin a) ℚ)
    (v : Fin (a + f)) (i : Fin a) :
    harmonicFullResp a (flatMat resp) v.val i.val =
      DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp v i := by
  unfold harmonicFullResp DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
  refine Fin.addCases ?_ ?_ v
  · intro u
    simp only [Fin.addCases_left, Fin.val_castAdd, u.isLt, ↓reduceIte, beq_iff_eq, Fin.ext_iff]
  · intro u
    have hnot : ¬ (a + u.val < a) := by omega
    simp only [Fin.addCases_right, Fin.val_natAdd, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    exact flatMat_get resp u i

private theorem harmonicBuildDiff_spec {a f : Nat} (resp : Matrix (Fin f) (Fin a) ℚ)
    (s t : Fin (a + f)) (i : Nat) (hi : i ≤ a) (acc : Array ℚ) (haccS : acc.size = i)
    (hacc : ∀ j : Nat, (hj : j < i) →
      acc[j]! = DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s ⟨j, by omega⟩ -
                DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t ⟨j, by omega⟩) :
    let d := harmonicBuildDiff a (flatMat resp) s.val t.val i acc
    d.size = a ∧ ∀ j : Fin a,
      d[j.val]! = DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s j -
                  DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t j := by
  unfold harmonicBuildDiff
  by_cases hlt : i < a
  · simp only [hlt, ↓reduceIte]
    set dval := Rat.sub (harmonicFullResp a (flatMat resp) s.val i) (harmonicFullResp a (flatMat resp) t.val i)
    apply harmonicBuildDiff_spec resp s t (i + 1) hlt (acc.push dval) (by rw [Array.size_push, haccS])
    intro j hj
    have hltP : j < (acc.push dval).size := by rw [Array.size_push, haccS]; exact hj
    rw [array_getBang_eq (acc.push dval) j hltP, Array.getElem_push]
    by_cases hji : j < i
    · simp only [haccS, hji, ↓reduceDIte]
      rw [← array_getBang_eq acc j (by omega)]
      exact hacc j hji
    · have hjeq : j = i := by omega
      subst hjeq
      simp only [haccS, lt_irrefl, ↓reduceDIte]
      dsimp only [dval]
      rw [harmonicFullResp_eq resp s ⟨j, hlt⟩, harmonicFullResp_eq resp t ⟨j, hlt⟩]
      rfl
  · have hia : i = a := by omega
    subst hia
    simp only [hlt, ↓reduceIte]
    exact ⟨haccS, fun j => hacc j.val j.isLt⟩
termination_by a - i

private theorem harmonicPhysGramRow_spec {a : Nat} (wdi : ℚ) (diff : Array ℚ) (i : Fin a)
    (j : Nat) (hj : j ≤ a) (g : Array ℚ) (hgS : g.size = a * a)
    (g0 : Array ℚ) (hg0 : ∀ (p q : Fin a),
      g[p.val * a + q.val]! = g0[p.val * a + q.val]! +
        if p = i ∧ q.val < j then wdi * diff[q.val]! else 0) :
    let res := harmonicPhysGramRow a wdi diff (i.val * a) j g
    res.size = a * a ∧ ∀ (p q : Fin a),
      res[p.val * a + q.val]! = g0[p.val * a + q.val]! +
        if p = i then wdi * diff[q.val]! else 0 := by
  unfold harmonicPhysGramRow
  by_cases hlt : j < a
  · simp only [hlt, ↓reduceIte]
    set dj := diff[j]!
    have hs' : (if (dj == 0) = true then g else harmonicAddCell g (i.val * a + j) (Rat.mul wdi dj)).size = a * a := by
      split_ifs
      · exact hgS
      · rw [harmonicAddCell_size, hgS]
    apply harmonicPhysGramRow_spec wdi diff i (j + 1) hlt _ hs' g0
    intro p q
    by_cases hdj : (dj == 0) = true
    · simp only [hdj, ↓reduceIte]
      have hdj0 : dj = 0 := beq_iff_eq.mp hdj
      rw [hg0 p q]
      by_cases hp : p = i
      · subst hp
        by_cases hqj : q.val = j
        · simp [hqj, dj, hdj0]
        · have hiff : q.val < j ↔ q.val < j + 1 := by omega
          simp [hiff]
      · simp [hp]
    · simp only [hdj, Bool.false_eq_true, ↓reduceIte]
      have hlt_ij : i.val * a + j < a * a := flat_idx_lt i ⟨j, hlt⟩
      have hlt_pq : p.val * a + q.val < a * a := flat_idx_lt p q
      rw [harmonicAddCell_getBang g _ _ _ (by rw [hgS]; exact hlt_ij) (by rw [hgS]; exact hlt_pq)]
      rw [hg0 p q]
      simp only [flat_idx_eq_iff hlt q.isLt]
      by_cases hp : p = i
      · subst hp
        simp only [true_and]
        by_cases hqj : q.val = j
        · subst hqj
          have h1 : ¬ q.val < q.val := lt_irrefl _
          have h2 : q.val < q.val + 1 := Nat.lt_succ_self _
          simp only [h1, h2, ↓reduceIte, add_zero]
          rfl
        · have hne : j ≠ q.val := Ne.symm hqj
          have hiff : q.val < j ↔ q.val < j + 1 := by omega
          simp [hne, hiff]
      · have hne : i.val ≠ p.val := fun h => hp (Fin.ext h.symm)
        simp [hp, hne]
  · have hja : j = a := by omega
    subst hja
    simp only [hlt, ↓reduceIte]
    exact ⟨hgS, fun p q => by simpa [q.isLt] using hg0 p q⟩
termination_by a - j

private theorem harmonicPhysGramOuter_spec {a : Nat} (w : ℚ) (diff : Array ℚ)
    (i : Nat) (hi : i ≤ a) (g : Array ℚ) (hgS : g.size = a * a)
    (g0 : Array ℚ) (hg0 : ∀ (p q : Fin a),
      g[p.val * a + q.val]! = g0[p.val * a + q.val]! +
        if p.val < i then w * diff[p.val]! * diff[q.val]! else 0) :
    let res := harmonicPhysGramOuter a w diff i g
    res.size = a * a ∧ ∀ (p q : Fin a),
      res[p.val * a + q.val]! = g0[p.val * a + q.val]! + w * diff[p.val]! * diff[q.val]! := by
  unfold harmonicPhysGramOuter
  by_cases hlt : i < a
  · simp only [hlt, ↓reduceIte]
    set di := diff[i]!
    by_cases hdi : (di == 0) = true
    · simp only [hdi, ↓reduceIte]
      have hdi0 : di = 0 := beq_iff_eq.mp hdi
      apply harmonicPhysGramOuter_spec w diff (i + 1) hlt g hgS g0
      intro p q
      rw [hg0 p q]
      by_cases hpi : p.val = i
      · simp [hpi, di, hdi0]
      · have hiff : p.val < i ↔ p.val < i + 1 := by omega
        simp [hiff]
    · simp only [hdi, Bool.false_eq_true, ↓reduceIte]
      have hrow := harmonicPhysGramRow_spec (Rat.mul w di) diff ⟨i, hlt⟩ 0 (Nat.zero_le a) g hgS g
        (fun p q => by simp)
      apply harmonicPhysGramOuter_spec w diff (i + 1) hlt _ hrow.1 g0
      intro p q
      rw [hrow.2 p q, hg0 p q]
      by_cases hpi : p.val = i
      · have hpeq : p = ⟨i, hlt⟩ := Fin.ext hpi
        subst hpeq
        simp only [lt_irrefl, ↓reduceIte, add_zero, Nat.lt_succ_self]
        rfl
      · have hpne : p ≠ ⟨i, hlt⟩ := fun h => hpi (congrArg Fin.val h)
        have hiff : p.val < i ↔ p.val < i + 1 := by omega
        simp [hpne, hiff]
  · have hia : i = a := by omega
    subst hia
    simp only [hlt, ↓reduceIte]
    exact ⟨hgS, fun p q => by simpa [p.isLt] using hg0 p q⟩
termination_by a - i

private theorem harmonicPhysGramLoop_spec {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (resp : Matrix (Fin f) (Fin a) ℚ)
    (k : Nat) (hk : k ≤ e) (g : Array ℚ) (hgS : g.size = a * a)
    (hg : ∀ (p q : Fin a),
      g[p.val * a + q.val]! = ∑ m ∈ Finset.range k,
        if hm : m < e then
          weights ⟨m, hm⟩ *
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference edges
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) ⟨m, hm⟩ p *
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference edges
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) ⟨m, hm⟩ q
        else 0) :
    let res := harmonicPhysGramLoop a e
      (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))
      (Array.ofFn weights) (flatMat resp) k g
    res.size = a * a ∧ ∀ (p q : Fin a),
      res[p.val * a + q.val]! =
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram edges weights
          (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) p q := by
  unfold harmonicPhysGramLoop
  by_cases hlt : k < e
  · simp only [hlt, ↓reduceIte]
    have hed : (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))[k]! =
        ((edges ⟨k, hlt⟩).1.val, (edges ⟨k, hlt⟩).2.val) :=
      array_ofFn_getBang (fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val)) ⟨k, hlt⟩
    have hw : (Array.ofFn weights)[k]! = weights ⟨k, hlt⟩ := array_ofFn_getBang weights ⟨k, hlt⟩
    rw [hed, hw]
    dsimp only
    by_cases hskip : ((edges ⟨k, hlt⟩).1.val == (edges ⟨k, hlt⟩).2.val || weights ⟨k, hlt⟩ == 0) = true
    · simp only [hskip, ↓reduceIte]
      have hst_or_w : (edges ⟨k, hlt⟩).1 = (edges ⟨k, hlt⟩).2 ∨ weights ⟨k, hlt⟩ = 0 := by
        rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hskip :
            (edges ⟨k, hlt⟩).1.val = (edges ⟨k, hlt⟩).2.val ∨ weights ⟨k, hlt⟩ = 0) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h
      apply harmonicPhysGramLoop_spec edges weights resp (k + 1) hlt g hgS
      intro p q
      rw [Finset.sum_range_succ, ← hg p q, dite_eq_left hlt]
      unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
      rcases hst_or_w with heq | hw0
      · rw [heq]; ring
      · rw [hw0]; ring
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hdiff := harmonicBuildDiff_spec resp (edges ⟨k, hlt⟩).1 (edges ⟨k, hlt⟩).2 0 (Nat.zero_le a)
        (Array.emptyWithCapacity a) (by simp) (fun _ h => by omega)
      have hout := harmonicPhysGramOuter_spec (weights ⟨k, hlt⟩)
        (harmonicBuildDiff a (flatMat resp) (edges ⟨k, hlt⟩).1.val (edges ⟨k, hlt⟩).2.val 0 (Array.emptyWithCapacity a))
        0 (Nat.zero_le a) g hgS g (fun _ _ => by simp)
      apply harmonicPhysGramLoop_spec edges weights resp (k + 1) hlt _ hout.1
      intro p q
      rw [hout.2 p q, Finset.sum_range_succ, ← hg p q, dite_eq_left hlt, hdiff.2 p, hdiff.2 q]
      rfl
  · have hke : k = e := by omega
    subst hke
    simp only [hlt, ↓reduceIte]
    refine ⟨hgS, fun p q => ?_⟩
    rw [hg p q]
    unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram
    exact sum_range_dite (fun m =>
      weights m *
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference edges
          (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) m p *
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference edges
          (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) m q)
termination_by e - k

private theorem harmonicPairGramLoop_spec {a k : Nat}
    (pairs : Fin k → Fin a × Fin a) (coeffs : Fin k → ℚ)
    (idx : Nat) (hidx : idx ≤ k) (g : Array ℚ) (hgS : g.size = a * a)
    (hg : ∀ (p q : Fin a),
      g[p.val * a + q.val]! = ∑ m ∈ Finset.range idx,
        if hm : m < k then
          coeffs ⟨m, hm⟩ *
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference pairs
              (1 : Matrix (Fin a) (Fin a) ℚ) ⟨m, hm⟩ p *
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference pairs
              (1 : Matrix (Fin a) (Fin a) ℚ) ⟨m, hm⟩ q
        else 0) :
    let res := harmonicPairGramLoop a k
      (Array.ofFn fun i : Fin k => ((pairs i).1.val, (pairs i).2.val))
      (Array.ofFn coeffs) idx g
    res.size = a * a ∧ ∀ (p q : Fin a),
      res[p.val * a + q.val]! =
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram pairs coeffs
          (1 : Matrix (Fin a) (Fin a) ℚ) p q := by
  unfold harmonicPairGramLoop
  by_cases hlt : idx < k
  · simp only [hlt, ↓reduceIte]
    have hpr : (Array.ofFn fun i : Fin k => ((pairs i).1.val, (pairs i).2.val))[idx]! =
        ((pairs ⟨idx, hlt⟩).1.val, (pairs ⟨idx, hlt⟩).2.val) :=
      array_ofFn_getBang (fun i : Fin k => ((pairs i).1.val, (pairs i).2.val)) ⟨idx, hlt⟩
    have hc : (Array.ofFn coeffs)[idx]! = coeffs ⟨idx, hlt⟩ := array_ofFn_getBang coeffs ⟨idx, hlt⟩
    rw [hpr, hc]
    dsimp only
    set u := (pairs ⟨idx, hlt⟩).1
    set v := (pairs ⟨idx, hlt⟩).2
    set c := coeffs ⟨idx, hlt⟩
    by_cases hskip : (u.val == v.val || c == 0) = true
    · simp only [hskip, ↓reduceIte]
      have huv_or_c : u = v ∨ c = 0 := by
        rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hskip :
            u.val = v.val ∨ c = 0) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h
      apply harmonicPairGramLoop_spec pairs coeffs (idx + 1) hlt g hgS
      intro p q
      rw [Finset.sum_range_succ, ← hg p q, dite_eq_left hlt]
      unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
      rcases huv_or_c with heq | hc0
      · change _ = _ + c * ((1 : Matrix (Fin a) (Fin a) ℚ) u p - (1 : Matrix (Fin a) (Fin a) ℚ) v p) *
            ((1 : Matrix (Fin a) (Fin a) ℚ) u q - (1 : Matrix (Fin a) (Fin a) ℚ) v q)
        rw [heq]; ring
      · change _ = _ + c * _ * _
        rw [hc0]; ring
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hne : u.val ≠ v.val := by intro h; apply hskip; simp [h]
      have hs1 : (harmonicAddCell g (u.val * a + u.val) c).size = a * a := by rw [harmonicAddCell_size, hgS]
      have hs2 : (harmonicAddCell (harmonicAddCell g (u.val * a + u.val) c) (v.val * a + v.val) c).size = a * a := by rw [harmonicAddCell_size, hs1]
      have hs3 : (harmonicAddCell (harmonicAddCell (harmonicAddCell g (u.val * a + u.val) c) (v.val * a + v.val) c) (u.val * a + v.val) (Rat.neg c)).size = a * a := by rw [harmonicAddCell_size, hs2]
      have hs4 : (harmonicAddCell (harmonicAddCell (harmonicAddCell (harmonicAddCell g (u.val * a + u.val) c) (v.val * a + v.val) c) (u.val * a + v.val) (Rat.neg c)) (v.val * a + u.val) (Rat.neg c)).size = a * a := by rw [harmonicAddCell_size, hs3]
      apply harmonicPairGramLoop_spec pairs coeffs (idx + 1) hlt _ hs4
      intro p q
      rw [Finset.sum_range_succ, ← hg p q, dite_eq_left hlt]
      have hlt_uu := flat_idx_lt u u
      have hlt_vv := flat_idx_lt v v
      have hlt_uv := flat_idx_lt u v
      have hlt_vu := flat_idx_lt v u
      have hlt_pq := flat_idx_lt p q
      rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs3]; exact hlt_vu) (by rw [hs3]; exact hlt_pq)]
      rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs2]; exact hlt_uv) (by rw [hs2]; exact hlt_pq)]
      rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs1]; exact hlt_vv) (by rw [hs1]; exact hlt_pq)]
      rw [harmonicAddCell_getBang _ _ _ _ (by rw [hgS]; exact hlt_uu) (by rw [hgS]; exact hlt_pq)]
      simp only [flat_idx_eq_iff u.isLt q.isLt, flat_idx_eq_iff v.isLt q.isLt, rat_neg_eq]
      unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
      change g[p.val * a + q.val]! + _ + _ + _ + _ =
        g[p.val * a + q.val]! + c * ((1 : Matrix (Fin a) (Fin a) ℚ) u p - (1 : Matrix (Fin a) (Fin a) ℚ) v p) *
          ((1 : Matrix (Fin a) (Fin a) ℚ) u q - (1 : Matrix (Fin a) (Fin a) ℚ) v q)
      simp only [Matrix.one_apply, Fin.ext_iff]
      by_cases hp1 : u.val = p.val <;> by_cases hp2 : v.val = p.val <;>
        by_cases hq1 : u.val = q.val <;> by_cases hq2 : v.val = q.val <;>
        (try omega) <;> simp [hp1, hp2, hq1, hq2] <;> split_ifs <;> (try omega) <;> ring
  · have hke : idx = k := by omega
    subst hke
    simp only [hlt, ↓reduceIte]
    refine ⟨hgS, fun p q => ?_⟩
    rw [hg p q]
    unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram
    exact sum_range_dite (fun m =>
      coeffs m *
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference pairs
          (1 : Matrix (Fin a) (Fin a) ℚ) m p *
        DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference pairs
          (1 : Matrix (Fin a) (Fin a) ℚ) m q)
termination_by k - idx

private theorem harmonicCheckWeights_iff {e : Nat} (weights : Fin e → ℚ)
    (idx : Nat) (hidx : idx ≤ e) (acc : ℚ) :
    harmonicCheckWeights (Array.ofFn weights) e idx acc = true ↔
      (∀ x : Fin e, idx ≤ x.val → 0 ≤ weights x) ∧
      acc + (∑ m ∈ Finset.Ico idx e, if hm : m < e then weights ⟨m, hm⟩ else 0) = 1 := by
  unfold harmonicCheckWeights
  by_cases hlt : idx < e
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang weights ⟨idx, hlt⟩, rle_eq]
    by_cases hw : 0 ≤ weights ⟨idx, hlt⟩
    · simp only [hw, decide_true, ↓reduceIte]
      rw [harmonicCheckWeights_iff weights (idx + 1) hlt (Rat.add acc (weights ⟨idx, hlt⟩))]
      have hsplit : (∑ m ∈ Finset.Ico idx e, if hm : m < e then weights ⟨m, hm⟩ else 0) =
          weights ⟨idx, hlt⟩ + ∑ m ∈ Finset.Ico (idx + 1) e, if hm : m < e then weights ⟨m, hm⟩ else 0 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, dite_eq_left hlt]
      constructor
      · rintro ⟨hall, hsum⟩
        refine ⟨fun x hx => ?_, ?_⟩
        · by_cases hxi : x.val = idx
          · have : x = ⟨idx, hlt⟩ := Fin.ext hxi; rw [this]; exact hw
          · exact hall x (by omega)
        · rw [hsplit]; change acc + weights ⟨idx, hlt⟩ + _ = 1 at hsum; linarith
      · rintro ⟨hall, hsum⟩
        refine ⟨fun x hx => hall x (by omega), ?_⟩
        rw [hsplit] at hsum; change acc + weights ⟨idx, hlt⟩ + _ = 1; linarith
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨hall, _⟩
      exact hw (hall ⟨idx, hlt⟩ (le_refl _))
  · have heq : idx = e := by omega
    subst heq
    simp only [hlt, ↓reduceIte, beq_iff_eq, Finset.Ico_self, Finset.sum_empty, add_zero]
    constructor
    · intro h; exact ⟨fun x hx => by omega, h⟩
    · rintro ⟨_, h⟩; exact h
termination_by e - idx

private theorem harmonicDotLapResp_eq {f a : Nat} (lap : Array ℚ) (resp : Matrix (Fin f) (Fin a) ℚ)
    (L : Matrix (Fin f) (Fin f) ℚ)
    (hlap : ∀ i j : Fin f, lap[i.val * f + j.val]! = L i j)
    (i : Fin f) (j : Fin a) (k : Nat) (hk : k ≤ f) (acc : ℚ) :
    harmonicDotLapResp f a lap (flatMat resp) i.val j.val k acc =
      acc + ∑ m ∈ Finset.Ico k f, if hm : m < f then L i ⟨m, hm⟩ * resp ⟨m, hm⟩ j else 0 := by
  unfold harmonicDotLapResp
  by_cases hlt : k < f
  · simp only [hlt, ↓reduceIte]
    rw [hlap i ⟨k, hlt⟩, flatMat_get resp ⟨k, hlt⟩ j]
    have hsplit : (∑ m ∈ Finset.Ico k f, if hm : m < f then L i ⟨m, hm⟩ * resp ⟨m, hm⟩ j else 0) =
        L i ⟨k, hlt⟩ * resp ⟨k, hlt⟩ j +
        ∑ m ∈ Finset.Ico (k + 1) f, if hm : m < f then L i ⟨m, hm⟩ * resp ⟨m, hm⟩ j else 0 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, dite_eq_left hlt]
    by_cases h1 : (L i ⟨k, hlt⟩ == 0) = true
    · simp only [h1, ↓reduceIte]
      rw [harmonicDotLapResp_eq lap resp L hlap i j (k + 1) hlt acc, hsplit, beq_iff_eq.mp h1]
      ring
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (resp ⟨k, hlt⟩ j == 0) = true
      · simp only [h2, ↓reduceIte]
        rw [harmonicDotLapResp_eq lap resp L hlap i j (k + 1) hlt acc, hsplit, beq_iff_eq.mp h2]
        ring
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rw [harmonicDotLapResp_eq lap resp L hlap i j (k + 1) hlt _, hsplit]
        change acc + L i ⟨k, hlt⟩ * resp ⟨k, hlt⟩ j + _ = _
        ring
  · have hkf : k = f := by omega
    subst hkf
    simp
termination_by f - k

private theorem harmonicCheckBalRow_iff {f a : Nat} (lap bnd : Array ℚ)
    (L : Matrix (Fin f) (Fin f) ℚ) (B : Matrix (Fin f) (Fin a) ℚ) (resp : Matrix (Fin f) (Fin a) ℚ)
    (hlap : ∀ i j : Fin f, lap[i.val * f + j.val]! = L i j)
    (hbnd : ∀ (i : Fin f) (j : Fin a), bnd[i.val * a + j.val]! = B i j)
    (i : Fin f) (j : Nat) (hj : j ≤ a) :
    harmonicCheckBalRow f a lap bnd (flatMat resp) i.val j = true ↔
      ∀ col : Fin a, j ≤ col.val → (L * resp + B) i col = 0 := by
  unfold harmonicCheckBalRow
  by_cases hlt : j < a
  · simp only [hlt, ↓reduceIte]
    rw [harmonicDotLapResp_eq lap resp L hlap i ⟨j, hlt⟩ 0 (Nat.zero_le f) 0, hbnd i ⟨j, hlt⟩]
    have hdot : (0 : ℚ) + (∑ m ∈ Finset.Ico 0 f, if hm : m < f then L i ⟨m, hm⟩ * resp ⟨m, hm⟩ ⟨j, hlt⟩ else 0) =
        (L * resp) i ⟨j, hlt⟩ := by
      rw [zero_add, Matrix.mul_apply, Nat.Ico_zero_eq_range]
      exact sum_range_dite (fun m => L i m * resp m ⟨j, hlt⟩)
    change (if ((0 + _ + B i ⟨j, hlt⟩ == 0) = true) then _ else false) = true ↔ _
    rw [hdot]
    by_cases hz : ((L * resp) i ⟨j, hlt⟩ + B i ⟨j, hlt⟩ == 0) = true
    · simp only [hz, ↓reduceIte]
      rw [harmonicCheckBalRow_iff lap bnd L B resp hlap hbnd i (j + 1) hlt]
      have hz' : (L * resp + B) i ⟨j, hlt⟩ = 0 := beq_iff_eq.mp hz
      constructor
      · intro hall col hcol
        by_cases hcj : col.val = j
        · have : col = ⟨j, hlt⟩ := Fin.ext hcj; rw [this]; exact hz'
        · exact hall col (by omega)
      · intro hall col hcol; exact hall col (by omega)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact hz (beq_iff_eq.mpr (hall ⟨j, hlt⟩ (le_refl _)))
  · have hja : j = a := by omega
    subst hja
    simp only [hlt, ↓reduceIte, true_iff]
    intro col hcol; omega
termination_by a - j

private theorem harmonicCheckBal_iff {f a : Nat} (lap bnd : Array ℚ)
    (L : Matrix (Fin f) (Fin f) ℚ) (B : Matrix (Fin f) (Fin a) ℚ) (resp : Matrix (Fin f) (Fin a) ℚ)
    (hlap : ∀ i j : Fin f, lap[i.val * f + j.val]! = L i j)
    (hbnd : ∀ (i : Fin f) (j : Fin a), bnd[i.val * a + j.val]! = B i j)
    (i : Nat) (hi : i ≤ f) :
    harmonicCheckBal f a lap bnd (flatMat resp) i = true ↔
      ∀ (row : Fin f) (col : Fin a), i ≤ row.val → (L * resp + B) row col = 0 := by
  unfold harmonicCheckBal
  by_cases hlt : i < f
  · simp only [hlt, ↓reduceIte]
    by_cases hr : harmonicCheckBalRow f a lap bnd (flatMat resp) i 0 = true
    · simp only [hr, ↓reduceIte]
      rw [harmonicCheckBal_iff lap bnd L B resp hlap hbnd (i + 1) hlt]
      have hr' := (harmonicCheckBalRow_iff lap bnd L B resp hlap hbnd ⟨i, hlt⟩ 0 (Nat.zero_le a)).mp hr
      constructor
      · intro hall row col hrow
        by_cases hri : row.val = i
        · have : row = ⟨i, hlt⟩ := Fin.ext hri; rw [this]; exact hr' col (Nat.zero_le _)
        · exact hall row col (by omega)
      · intro hall row col hrow; exact hall row col (by omega)
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact hr ((harmonicCheckBalRow_iff lap bnd L B resp hlap hbnd ⟨i, hlt⟩ 0 (Nat.zero_le a)).mpr
        (fun col _ => hall ⟨i, hlt⟩ col (le_refl _)))
  · have hif : i = f := by omega
    subst hif
    simp only [hlt, ↓reduceIte, true_iff]
    intro row _ hrow; omega
termination_by f - i

private theorem harmonicArrEqLoop_iff (n : Nat) (x y : Array ℚ) (idx : Nat) (hidx : idx ≤ n) :
    harmonicArrEqLoop n x y idx = true ↔ ∀ m : Nat, idx ≤ m → m < n → x[m]! = y[m]! := by
  unfold harmonicArrEqLoop
  by_cases hlt : idx < n
  · simp only [hlt, ↓reduceIte]
    by_cases heq : (x[idx]! == y[idx]!) = true
    · simp only [heq, ↓reduceIte]
      rw [harmonicArrEqLoop_iff n x y (idx + 1) hlt]
      have heq' : x[idx]! = y[idx]! := beq_iff_eq.mp heq
      constructor
      · intro hall m hm1 hm2
        by_cases hmi : m = idx
        · subst hmi; exact heq'
        · exact hall m (by omega) hm2
      · intro hall m hm1 hm2; exact hall m (by omega) hm2
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact heq (beq_iff_eq.mpr (hall idx (le_refl _) hlt))
  · have hne : idx = n := by omega
    subst hne
    simp only [hlt, ↓reduceIte, true_iff]
    intro m hm1 hm2; omega
termination_by n - idx

/-- Complete exact equivalence between `NativeKernel.harmonicCheckCore` and
`RationalHarmonicCertificate.check`. -/
private theorem fullResponse_castAdd {a f : Nat} (resp : Matrix (Fin f) (Fin a) ℚ) (i j : Fin a) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp (Fin.castAdd f i) j =
      if i = j then 1 else 0 := by
  unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse; simp

private theorem fullResponse_natAdd {a f : Nat} (resp : Matrix (Fin f) (Fin a) ℚ) (i : Fin f) (j : Fin a) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp (Fin.natAdd a i) j = resp i j := by
  unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse; simp

private def schurEdgeTerm {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (resp : Matrix (Fin f) (Fin a) ℚ) (k : Nat) (p q : Fin a) : ℚ :=
  if hk : k < e then
    let ed := edges ⟨k, hk⟩
    let w := weights ⟨k, hk⟩
    let F := DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp
    w * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges ⟨k, hk⟩ (Fin.castAdd f p) *
      (F ed.1 q - F ed.2 q)
  else 0

private theorem harmonicSchurRow_spec {a f : Nat}
    (resp : Matrix (Fin f) (Fin a) ℚ) (bRow : Fin a) (fRow : Fin f) (nw : ℚ)
    (q : Nat) (hq : q ≤ a) (g g0 : Array ℚ) (hgS : g.size = a * a) (hg0S : g0.size = a * a)
    (hg : ∀ p r : Fin a, g[p.val * a + r.val]! =
      g0[p.val * a + r.val]! + if p = bRow ∧ r.val < q then nw * resp fRow r else 0) :
    let res := harmonicSchurRow a bRow.val fRow.val nw (flatMat resp) q g
    res.size = a * a ∧
    ∀ p r : Fin a, res[p.val * a + r.val]! =
      g0[p.val * a + r.val]! + if p = bRow then nw * resp fRow r else 0 := by
  unfold harmonicSchurRow
  by_cases hlt : q < a
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get resp fRow ⟨q, hlt⟩]
    have hstep :
        let g' := if (resp fRow ⟨q, hlt⟩ == 0) = true then g
          else harmonicAddCell g (bRow.val * a + q) (Rat.mul nw (resp fRow ⟨q, hlt⟩))
        g'.size = a * a ∧ ∀ p r : Fin a, g'[p.val * a + r.val]! =
          g0[p.val * a + r.val]! + if p = bRow ∧ r.val < q + 1 then nw * resp fRow r else 0 := by
      dsimp only
      by_cases hz : resp fRow ⟨q, hlt⟩ = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte]
        refine ⟨hgS, fun p r => ?_⟩
        rw [hg p r]
        by_cases hpr : p = bRow ∧ r.val = q
        · have hrq : r = ⟨q, hlt⟩ := Fin.ext hpr.2
          rw [hrq, hz]; simp [hpr.1]
        · have hiff : (p = bRow ∧ r.val < q) ↔ (p = bRow ∧ r.val < q + 1) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra hge; exact hpr ⟨h1, by omega⟩⟩
          simp only [hiff]
      · simp only [hz, beq_iff_eq, ↓reduceIte]
        refine ⟨by rw [harmonicAddCell_size, hgS], fun p r => ?_⟩
        have hlt1 := flat_idx_lt bRow ⟨q, hlt⟩
        have hlt2 := flat_idx_lt p r
        rw [harmonicAddCell_getBang g _ _ _ (by rw [hgS]; exact hlt1) (by rw [hgS]; exact hlt2),
          hg p r]
        simp only [flat_idx_eq_iff hlt r.isLt]
        by_cases hpb : bRow.val = p.val
        · have hpeq : p = bRow := Fin.ext hpb.symm
          by_cases hrq : q = r.val
          · have hreq : r = ⟨q, hlt⟩ := Fin.ext hrq.symm
            simp only [hpb, hpeq, ← hrq, lt_irrefl, Nat.lt_succ_self, and_self, and_false, ↓reduceIte, add_zero]
            rw [hreq]; rfl
          · have hiff : r.val < q ↔ r.val < q + 1 := by omega
            simp [hpb, hpeq, hrq, hiff]
        · have hpne : p ≠ bRow := fun h => hpb (congrArg Fin.val h).symm
          simp [hpb, hpne]
    exact harmonicSchurRow_spec resp bRow fRow nw (q + 1) hlt _ g0 hstep.1 hg0S hstep.2
  · have hqa : q = a := by omega
    subst hqa
    simp only [hlt, ↓reduceIte]
    exact ⟨hgS, fun p r => by simpa [r.isLt] using hg p r⟩
termination_by a - q

private theorem harmonicSchurGramLoop_spec {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (resp : Matrix (Fin f) (Fin a) ℚ) (k : Nat) (hk : k ≤ e)
    (g : Array ℚ) (hgS : g.size = a * a)
    (hg : ∀ p q : Fin a, g[p.val * a + q.val]! = ∑ m ∈ Finset.range k, schurEdgeTerm edges weights resp m p q) :
    let res := harmonicSchurGramLoop a e (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))
      (Array.ofFn weights) (flatMat resp) k g
    res.size = a * a ∧
    ∀ p q : Fin a, res[p.val * a + q.val]! = ∑ m : Fin e, schurEdgeTerm edges weights resp m.val p q := by
  unfold harmonicSchurGramLoop
  by_cases hlt : k < e
  · simp only [hlt, ↓reduceIte]
    have hed : (Array.ofFn fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val))[k]! =
        ((edges ⟨k, hlt⟩).1.val, (edges ⟨k, hlt⟩).2.val) :=
      array_ofFn_getBang (fun idx : Fin e => ((edges idx).1.val, (edges idx).2.val)) ⟨k, hlt⟩
    have hw : (Array.ofFn weights)[k]! = weights ⟨k, hlt⟩ := array_ofFn_getBang weights ⟨k, hlt⟩
    rw [hed, hw]; dsimp only
    set s := (edges ⟨k, hlt⟩).1
    set t := (edges ⟨k, hlt⟩).2
    set w := weights ⟨k, hlt⟩
    by_cases hskip : (s.val == t.val || w == 0) = true
    · simp only [hskip, ↓reduceIte]
      have hst_or_w : s = t ∨ w = 0 := by
        rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hskip : s.val = t.val ∨ w = 0) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h
      apply harmonicSchurGramLoop_spec edges weights resp (k + 1) hlt g hgS
      intro p q
      rw [Finset.sum_range_succ, ← hg p q]
      have hzero : schurEdgeTerm edges weights resp k p q = 0 := by
        simp only [schurEdgeTerm, hlt, ↓reduceDIte]
        rcases hst_or_w with hst | hw0
        · unfold DiskCovering.Energy.Harmonic.DirichletResponse.incidence
          change w * ((if s = _ then 1 else 0) - if t = _ then 1 else 0) * _ = 0
          rw [hst]; ring
        · change w * _ * _ = 0; rw [hw0]; ring
      rw [hzero, add_zero]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hne : s.val ≠ t.val := by intro h; apply hskip; simp [h]
      by_cases hsa : s.val < a
      · simp only [hsa, ↓reduceIte]
        have hsCast : s = Fin.castAdd f ⟨s.val, hsa⟩ := rfl
        by_cases hta : t.val < a
        · simp only [hta, ↓reduceIte]
          have htCast : t = Fin.castAdd f ⟨t.val, hta⟩ := rfl
          have hs1 : (harmonicAddCell g (s.val * a + s.val) w).size = a * a := by rw [harmonicAddCell_size, hgS]
          have hs2 : (harmonicAddCell (harmonicAddCell g (s.val * a + s.val) w) (t.val * a + t.val) w).size = a * a := by rw [harmonicAddCell_size, hs1]
          have hs3 : (harmonicAddCell (harmonicAddCell (harmonicAddCell g (s.val * a + s.val) w) (t.val * a + t.val) w) (s.val * a + t.val) (Rat.neg w)).size = a * a := by rw [harmonicAddCell_size, hs2]
          have hs4 : (harmonicAddCell (harmonicAddCell (harmonicAddCell (harmonicAddCell g (s.val * a + s.val) w) (t.val * a + t.val) w) (s.val * a + t.val) (Rat.neg w)) (t.val * a + s.val) (Rat.neg w)).size = a * a := by rw [harmonicAddCell_size, hs3]
          apply harmonicSchurGramLoop_spec edges weights resp (k + 1) hlt _ hs4
          intro p q
          rw [Finset.sum_range_succ, ← hg p q]
          have hlt_ss := flat_idx_lt ⟨s.val, hsa⟩ ⟨s.val, hsa⟩
          have hlt_tt := flat_idx_lt ⟨t.val, hta⟩ ⟨t.val, hta⟩
          have hlt_st := flat_idx_lt ⟨s.val, hsa⟩ ⟨t.val, hta⟩
          have hlt_ts := flat_idx_lt ⟨t.val, hta⟩ ⟨s.val, hsa⟩
          have hlt_pq := flat_idx_lt p q
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs3]; exact hlt_ts) (by rw [hs3]; exact hlt_pq)]
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs2]; exact hlt_st) (by rw [hs2]; exact hlt_pq)]
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hs1]; exact hlt_tt) (by rw [hs1]; exact hlt_pq)]
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hgS]; exact hlt_ss) (by rw [hgS]; exact hlt_pq)]
          simp only [flat_idx_eq_iff hsa q.isLt, flat_idx_eq_iff hta q.isLt, rat_neg_eq,
            schurEdgeTerm, hlt, ↓reduceDIte, incidence_nat_eq, Fin.val_castAdd]
          change g[p.val * a + q.val]! + _ + _ + _ + _ =
            g[p.val * a + q.val]! + w * ((if s.val = p.val then (1 : ℚ) else 0) - if t.val = p.val then 1 else 0) *
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q -
               DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q)
          have hFs : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q =
              if s.val = q.val then 1 else 0 := by
            rw [hsCast, fullResponse_castAdd]; simp [Fin.ext_iff]
          have hFt : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q =
              if t.val = q.val then 1 else 0 := by
            rw [htCast, fullResponse_castAdd]; simp [Fin.ext_iff]
          rw [hFs, hFt]
          by_cases hp1 : s.val = p.val <;> by_cases hp2 : t.val = p.val <;>
            by_cases hq1 : s.val = q.val <;> by_cases hq2 : t.val = q.val <;>
            (try omega) <;> simp [hp1, hp2, hq1, hq2] <;> split_ifs <;> (try omega) <;> ring
        · simp only [hta, ↓reduceIte]
          have htf : t.val - a < f := by omega
          have htNat : t = Fin.natAdd a ⟨t.val - a, htf⟩ := by ext; dsimp; omega
          have hs1 : (harmonicAddCell g (s.val * a + s.val) w).size = a * a := by rw [harmonicAddCell_size, hgS]
          have hrow := harmonicSchurRow_spec resp ⟨s.val, hsa⟩ ⟨t.val - a, htf⟩ (Rat.neg w) 0 (Nat.zero_le a)
            (harmonicAddCell g (s.val * a + s.val) w) (harmonicAddCell g (s.val * a + s.val) w) hs1 hs1 (fun _ _ => by simp)
          apply harmonicSchurGramLoop_spec edges weights resp (k + 1) hlt _ hrow.1
          intro p q
          rw [Finset.sum_range_succ, ← hg p q, hrow.2 p q]
          have hlt_ss := flat_idx_lt ⟨s.val, hsa⟩ ⟨s.val, hsa⟩
          have hlt_pq := flat_idx_lt p q
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hgS]; exact hlt_ss) (by rw [hgS]; exact hlt_pq)]
          simp only [flat_idx_eq_iff hsa q.isLt, schurEdgeTerm, hlt, ↓reduceDIte, incidence_nat_eq, Fin.val_castAdd, rat_neg_eq]
          change g[p.val * a + q.val]! + _ + _ =
            g[p.val * a + q.val]! + w * ((if s.val = p.val then (1 : ℚ) else 0) - if t.val = p.val then 1 else 0) *
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q -
               DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q)
          have hFs : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q =
              if s.val = q.val then 1 else 0 := by
            rw [hsCast, fullResponse_castAdd]; simp [Fin.ext_iff]
          have hFt : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q =
              resp ⟨t.val - a, htf⟩ q := by
            conv_lhs => rw [htNat]
            exact fullResponse_natAdd resp ⟨t.val - a, htf⟩ q
          rw [hFs, hFt]
          have htp : t.val ≠ p.val := by omega
          have hps : p = ⟨s.val, hsa⟩ ↔ s.val = p.val := by
            constructor
            · intro h; exact (congrArg Fin.val h).symm
            · intro h; exact Fin.ext h.symm
          simp only [htp, ↓reduceIte, hps]
          by_cases hp1 : s.val = p.val <;> by_cases hq1 : s.val = q.val <;>
            simp [hp1, hq1] <;> split_ifs <;> (try omega) <;> ring
      · simp only [hsa, ↓reduceIte]
        have hsf : s.val - a < f := by omega
        have hsNat : s = Fin.natAdd a ⟨s.val - a, hsf⟩ := by ext; dsimp; omega
        by_cases hta : t.val < a
        · simp only [hta, ↓reduceIte]
          have htCast : t = Fin.castAdd f ⟨t.val, hta⟩ := rfl
          have hs1 : (harmonicAddCell g (t.val * a + t.val) w).size = a * a := by rw [harmonicAddCell_size, hgS]
          have hrow := harmonicSchurRow_spec resp ⟨t.val, hta⟩ ⟨s.val - a, hsf⟩ (Rat.neg w) 0 (Nat.zero_le a)
            (harmonicAddCell g (t.val * a + t.val) w) (harmonicAddCell g (t.val * a + t.val) w) hs1 hs1 (fun _ _ => by simp)
          apply harmonicSchurGramLoop_spec edges weights resp (k + 1) hlt _ hrow.1
          intro p q
          rw [Finset.sum_range_succ, ← hg p q, hrow.2 p q]
          have hlt_tt := flat_idx_lt ⟨t.val, hta⟩ ⟨t.val, hta⟩
          have hlt_pq := flat_idx_lt p q
          rw [harmonicAddCell_getBang _ _ _ _ (by rw [hgS]; exact hlt_tt) (by rw [hgS]; exact hlt_pq)]
          simp only [flat_idx_eq_iff hta q.isLt, schurEdgeTerm, hlt, ↓reduceDIte, incidence_nat_eq, Fin.val_castAdd, rat_neg_eq]
          change g[p.val * a + q.val]! + _ + _ =
            g[p.val * a + q.val]! + w * ((if s.val = p.val then (1 : ℚ) else 0) - if t.val = p.val then 1 else 0) *
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q -
               DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q)
          have hFs : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp s q =
              resp ⟨s.val - a, hsf⟩ q := by
            conv_lhs => rw [hsNat]
            exact fullResponse_natAdd resp ⟨s.val - a, hsf⟩ q
          have hFt : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp t q =
              if t.val = q.val then 1 else 0 := by
            rw [htCast, fullResponse_castAdd]; simp [Fin.ext_iff]
          rw [hFs, hFt]
          have hsp : s.val ≠ p.val := by omega
          have hpt : p = ⟨t.val, hta⟩ ↔ t.val = p.val := by
            constructor
            · intro h; exact (congrArg Fin.val h).symm
            · intro h; exact Fin.ext h.symm
          simp only [hsp, ↓reduceIte, hpt]
          by_cases hp2 : t.val = p.val <;> by_cases hq2 : t.val = q.val <;>
            simp [hp2, hq2] <;> split_ifs <;> (try omega) <;> ring
        · simp only [hta, ↓reduceIte]
          apply harmonicSchurGramLoop_spec edges weights resp (k + 1) hlt g hgS
          intro p q
          rw [Finset.sum_range_succ, ← hg p q]
          have hzero : schurEdgeTerm edges weights resp k p q = 0 := by
            simp only [schurEdgeTerm, hlt, ↓reduceDIte, incidence_nat_eq, Fin.val_castAdd]
            have h1 : s.val ≠ p.val := by omega
            have h2 : t.val ≠ p.val := by omega
            change w * ((if s.val = p.val then (1 : ℚ) else 0) - if t.val = p.val then 1 else 0) * _ = 0
            simp [h1, h2]
          rw [hzero, add_zero]
  · have hke : k = e := by omega
    subst k
    simp only [hlt, ↓reduceIte]
    refine ⟨hgS, fun p q => ?_⟩
    rw [hg p q]
    have hsum := sum_range_dite (fun m : Fin e => schurEdgeTerm edges weights resp m.val p q)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m < e
    · simp [hm]
    · simp [schurEdgeTerm, hm]
termination_by e - k

private theorem schur_gram_eq_phys_gram {a f e : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (resp : Matrix (Fin f) (Fin a) ℚ)
    (hbal : ∀ (row : Fin f) (col : Fin a),
      (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights * resp +
       DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights) row col = 0)
    (p q : Fin a) :
    (∑ m : Fin e, schurEdgeTerm edges weights resp m.val p q) =
      DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram edges weights
        (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp) p q := by
  set F := DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse resp
  have hdiff : ∀ (m : Fin e) (r : Fin a),
      F (edges m).1 r - F (edges m).2 r =
        ∑ x : Fin (a + f), DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m x * F x r := by
    intro m r
    simp only [DiskCovering.Energy.Harmonic.DirichletResponse.incidence, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hgram : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram edges weights F p q =
      ∑ x : Fin (a + f), F x p *
        ∑ m : Fin e, weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m x *
          (F (edges m).1 q - F (edges m).2 q) := by
    unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram
      DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
    have h1 : ∀ m : Fin e,
        weights m * (F (edges m).1 p - F (edges m).2 p) * (F (edges m).1 q - F (edges m).2 q) =
          ∑ x : Fin (a + f), F x p * (weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m x *
            (F (edges m).1 q - F (edges m).2 q)) := by
      intro m
      rw [hdiff m p, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
  rw [hgram, Fin.sum_univ_add]
  have hfree : (∑ i : Fin f, F (Fin.natAdd a i) p *
      ∑ m : Fin e, weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
        (F (edges m).1 q - F (edges m).2 q)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hinner : (∑ m : Fin e, weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
        (F (edges m).1 q - F (edges m).2 q)) =
        (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights * resp +
         DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights) i q := by
      have h2 : ∀ m : Fin e,
          weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
            (F (edges m).1 q - F (edges m).2 q) =
          ∑ y : Fin (a + f), weights m *
            DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
            DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m y * F y q := by
        intro m; rw [hdiff m q, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; ring
      simp_rw [h2]
      rw [Finset.sum_comm, Fin.sum_univ_add]
      have hA : (∑ j : Fin a, ∑ m : Fin e, weights m *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.castAdd f j) *
          F (Fin.castAdd f j) q) =
          DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights i q := by
        have hF_ca : ∀ j : Fin a, F (Fin.castAdd f j) q = if j = q then 1 else 0 :=
          fun j => fullResponse_castAdd resp j q
        simp_rw [hF_ca, ← Finset.sum_mul, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      have hF : (∑ j : Fin f, ∑ m : Fin e, weights m *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a i) *
          DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.natAdd a j) *
          F (Fin.natAdd a j) q) =
          (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights * resp) i q := by
        have hF_na : ∀ j : Fin f, F (Fin.natAdd a j) q = resp j q :=
          fun j => fullResponse_natAdd resp j q
        simp_rw [hF_na]
        simp only [Matrix.mul_apply, DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian,
          DiskCovering.Energy.Harmonic.DirichletResponse.laplacian]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
      rw [hA, hF, Matrix.add_apply, add_comm]
    rw [hinner, hbal i q, mul_zero]
  rw [hfree, add_zero]
  have hbnd : (∑ i : Fin a, F (Fin.castAdd f i) p *
      ∑ m : Fin e, weights m * DiskCovering.Energy.Harmonic.DirichletResponse.incidence edges m (Fin.castAdd f i) *
        (F (edges m).1 q - F (edges m).2 q)) =
      ∑ m : Fin e, schurEdgeTerm edges weights resp m.val p q := by
    have hF_ca : ∀ i : Fin a, F (Fin.castAdd f i) p = if i = p then 1 else 0 :=
      fun i => fullResponse_castAdd resp i p
    simp_rw [hF_ca, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    apply Finset.sum_congr rfl; intro m _
    simp [schurEdgeTerm, m.isLt, F]
  exact hbnd.symm

theorem harmonicCheckCore_eq {a f e k : Nat}
    (c : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k) :
    harmonicCheckCore a f e k
      (Array.ofFn fun idx : Fin e => ((c.edges idx).1.val, (c.edges idx).2.val))
      (Array.ofFn c.weights) (flatMat c.response)
      (Array.ofFn fun idx : Fin k => ((c.pairs idx).1.val, (c.pairs idx).2.val))
      (Array.ofFn c.coefficients) =
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c := by
  rw [Bool.eq_iff_iff]
  unfold harmonicCheckCore DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check
    harmonicSchurGram harmonicPairGram
  have hwt := harmonicCheckWeights_iff c.weights 0 (Nat.zero_le e) 0
  have hsum : (0 : ℚ) + (∑ m ∈ Finset.Ico 0 e, if hm : m < e then c.weights ⟨m, hm⟩ else 0) =
      ∑ x : Fin e, c.weights x := by
    rw [zero_add, Nat.Ico_zero_eq_range]
    exact sum_range_dite c.weights
  rw [hsum] at hwt
  have hlb := harmonicLapBnd_spec c.edges c.weights
  have hbal := harmonicCheckBal_iff _ _ _ _ c.response hlb.2.2.1 hlb.2.2.2 0 (Nat.zero_le f)
  have hsg := harmonicSchurGramLoop_spec c.edges c.weights c.response 0 (Nat.zero_le e)
    (Array.replicate (a * a) 0) (Array.size_replicate ..)
    (fun p q => by
      have hlt := flat_idx_lt p q
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]
      simp)
  have hqg := harmonicPairGramLoop_spec c.pairs c.coefficients 0 (Nat.zero_le k)
    (Array.replicate (a * a) 0) (Array.size_replicate ..)
    (fun p q => by
      have hlt := flat_idx_lt p q
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]
      simp)
  have harreq := harmonicArrEqLoop_iff (a * a)
    (harmonicSchurGramLoop a e (Array.ofFn fun idx : Fin e => ((c.edges idx).1.val, (c.edges idx).2.val))
      (Array.ofFn c.weights) (flatMat c.response) 0 (Array.replicate (a * a) 0))
    (harmonicPairGramLoop a k (Array.ofFn fun idx : Fin k => ((c.pairs idx).1.val, (c.pairs idx).2.val))
      (Array.ofFn c.coefficients) 0 (Array.replicate (a * a) 0))
    0 (Nat.zero_le _)
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  by_cases h1 : harmonicCheckWeights (Array.ofFn c.weights) e 0 0 = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1' := hwt.mp h1
    by_cases h2 : harmonicCheckBal f a (harmonicLapBnd a f e
        (Array.ofFn fun idx : Fin e => ((c.edges idx).1.val, (c.edges idx).2.val))
        (Array.ofFn c.weights)).1
        (harmonicLapBnd a f e
        (Array.ofFn fun idx : Fin e => ((c.edges idx).1.val, (c.edges idx).2.val))
        (Array.ofFn c.weights)).2 (flatMat c.response) 0 = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h2' := hbal.mp h2
      have hschur : ∀ p q : Fin a,
          (∑ m : Fin e, schurEdgeTerm c.edges c.weights c.response m.val p q) =
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram c.edges c.weights
              (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse c.response) p q :=
        fun p q => schur_gram_eq_phys_gram c.edges c.weights c.response (fun r col => h2' r col (Nat.zero_le _)) p q
      rw [harreq]
      constructor
      · intro hg
        refine ⟨fun x => h1'.1 x (Nat.zero_le _), h1'.2, fun p => h2' p.1 p.2 (Nat.zero_le _), fun p => ?_⟩
        have hlt := flat_idx_lt p.1 p.2
        have hcell := hg (p.1.val * a + p.2.val) (Nat.zero_le _) hlt
        rwa [hsg.2 p.1 p.2, hschur p.1 p.2, hqg.2 p.1 p.2] at hcell
      · rintro ⟨_, _, _, hg⟩ m _ hm
        have ha : 0 < a := by
          cases a with
          | zero => simp at hm
          | succ _ => exact Nat.succ_pos _
        have hq_lt : m / a < a := Nat.div_lt_of_lt_mul hm
        have hr_lt : m % a < a := Nat.mod_lt m ha
        have hmeq : (m / a) * a + m % a = m := by
          have := Nat.div_add_mod m a; linarith
        rw [← hmeq, hsg.2 ⟨m / a, hq_lt⟩ ⟨m % a, hr_lt⟩, hschur ⟨m / a, hq_lt⟩ ⟨m % a, hr_lt⟩, hqg.2 ⟨m / a, hq_lt⟩ ⟨m % a, hr_lt⟩]
        exact hg (⟨m / a, hq_lt⟩, ⟨m % a, hr_lt⟩)
    · simp only [h2, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro h
      exact h2 (hbal.mpr (fun row col _ => h.2.2.1 (row, col)))
  · simp only [h1, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h
    exact h1 (hwt.mpr ⟨fun x _ => h.1 x, h.2.1⟩)

/-- Untrusted precompiled harmonic proposal returning a `RationalHarmonicCertificate`. -/
@[noinline] def proposeHarmonicNative {a f e k : Nat}
    (edges : Fin e → Fin (a + f) × Fin (a + f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List Nat) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k :=
  let edgeArr := Array.ofFn edges
  let weightArr := Array.ofFn weights
  let pairArr := Array.ofFn pairs
  let edgeNat := edgeArr.map (fun p => (p.1.val, p.2.val))
  let pairNat := pairArr.map (fun p => (p.1.val, p.2.val))
  let (respArr, coeffArr) := harmonicProposeCore a f e k edgeNat weightArr pairNat order.toArray
  { edges := fun i => edgeArr[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)
    weights := fun i => weightArr[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)
    response := fun i j => respArr[i.val * a + j.val]!
    pairs := fun i => pairArr[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)
    coefficients := fun i => coeffArr[i.val]! }

/-- Fast native harmonic check using `NativeKernel.harmonicCheckCore`. -/
@[no_expose, noinline] def checkHarmonicFast {a f e k : Nat}
    (c : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k) : Bool :=
  harmonicCheckCore a f e k
    (Array.ofFn fun idx : Fin e => ((c.edges idx).1.val, (c.edges idx).2.val))
    (Array.ofFn c.weights) (flatMat c.response)
    (Array.ofFn fun idx : Fin k => ((c.pairs idx).1.val, (c.pairs idx).2.val))
    (Array.ofFn c.coefficients)

theorem checkHarmonicFast_eq {a f e k : Nat}
    (c : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k) :
    checkHarmonicFast c = DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c :=
  harmonicCheckCore_eq c

end Harmonic

/-! ## Section B: Pair-polynomial accumulator & homogeneous checker bridge -/

section ElemPoly

private theorem rnat_eq (n : Nat) : rnat n = (n : ℚ) := by
  unfold rnat; rfl

private theorem rpow_eq (q : ℚ) (n : Nat) : rpow q n = q ^ n := by
  induction n with
  | zero => simp [rpow]
  | succ k ih =>
    unfold rpow
    rw [ih, pow_succ]
    rfl

private theorem rbPow_eq (b : Bounds) (n : Nat) :
    rbPow (toRB b) n = toRB (nonnegativePowBounds b n) := by
  unfold rbPow nonnegativePowBounds toRB
  simp [rpow_eq]

private theorem rbAbsUpper_eq (b : Bounds) :
    rbAbsUpper (toRB b) = absUpper b := by
  unfold rbAbsUpper absUpper toRB
  rw [rabs_eq, rabs_eq, rmax_eq]

private theorem segmentSumQ_const (B : Nat) (cap : ℚ) (L R : Nat) :
    DiskCovering.Exact.Interval.GapAngleBox.segmentSumQ (fun _ : Fin B => cap) L R =
      ((let R' := if R ≤ B then R else B; if L < R' then R' - L else 0 : Nat) : ℚ) * cap := by
  unfold DiskCovering.Exact.Interval.GapAngleBox.segmentSumQ DiskCovering.Exact.Interval.GapAngleBox.inSegment
  rw [← sum_range_dite]
  set R' := if R ≤ B then R else B
  have h1 : (∑ m ∈ Finset.range B, if hm : m < B then if L ≤ m ∧ m < R then cap else 0 else 0) =
      ∑ m ∈ Finset.range B, if L ≤ m ∧ m < R then cap else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    simp [Finset.mem_range.mp hm]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.range B).filter (fun k => L ≤ k ∧ k < R) = Finset.Ico L R' := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, R']
    split_ifs <;> omega
  rw [hfilt, Nat.card_Ico]
  by_cases h : L < R'
  · simp [h]
  · have : R' - L = 0 := by omega
    simp [h, this]

private theorem elemPairCoeffs_elementary_eq {B : Nat} (cap : ℚ)
    (p : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair B) :
    elemPairCoeffs B cap p.left.val p.right.val p.weight p.reference
      (toRB p.shift) (toRB p.cosine) (toRB p.sine) false 0 =
    (p.constantLower cap, p.linearLower cap, p.quadratic) := by
  unfold elemPairCoeffs
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.constantLower
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.linearLower
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.quadratic
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.minorant
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.sineCoefficient
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.width
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.energyBounds
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.linearBounds
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.constant
  rw [segmentSumQ_const]
  simp only [rnat_eq, rpow_eq, rle_eq, rmax_eq, rbPoint_eq, rbSub_eq, rbScale_eq, rbAbsUpper_eq,
    rat_add_eq, rat_sub_eq, rat_mul_eq, rat_div_eq, rat_neg_eq,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Nat.cast_ofNat]
  rfl

private theorem elemPairCoeffs_seventh_eq {B : Nat} (cap : ℚ)
    (p : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair B) :
    elemPairCoeffs B cap p.base.left.val p.base.right.val p.base.weight p.base.reference
      (toRB p.base.shift) (toRB p.base.cosine) (toRB p.base.sine) true p.minorant7 =
    (p.constantLower cap, p.linearLower cap, p.quadratic) := by
  unfold elemPairCoeffs
    DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.constantLower
    DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.linearLower
    DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.quadratic
    DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.minorant
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.minorant
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.sineCoefficient
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.width
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.energyBounds
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.linearBounds
    DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.constant
  rw [segmentSumQ_const]
  simp only [rnat_eq, rpow_eq, rle_eq, rmax_eq, rbPoint_eq, rbSub_eq, rbScale_eq, rbAbsUpper_eq,
    rat_add_eq, rat_sub_eq, rat_mul_eq, rat_div_eq, rat_neg_eq,
    ↓reduceIte, decide_eq_true_eq, Nat.cast_ofNat]
  rfl

private theorem elemPairAddLin_spec {B : Nat} (L R : Nat) (hRB : R ≤ B) (linVal : ℚ)
    (i : Nat) (hiL : L ≤ i) (hiR : i ≤ R) (pLin : Array ℚ) (hS : pLin.size = B)
    (pLin0 : Array ℚ) (h0 : ∀ a : Fin B,
      pLin[a.val]! = pLin0[a.val]! + if L ≤ a.val ∧ a.val < i then linVal else 0) :
    let res := elemPairAddLin L R linVal i pLin
    res.size = B ∧ ∀ a : Fin B,
      res[a.val]! = pLin0[a.val]! + if L ≤ a.val ∧ a.val < R then linVal else 0 := by
  unfold elemPairAddLin
  by_cases hlt : i < R
  · simp only [hlt, hiL, ↓reduceIte]
    have hs' : (harmonicAddCell pLin i linVal).size = B := by rw [harmonicAddCell_size, hS]
    apply elemPairAddLin_spec L R hRB linVal (i + 1) (by omega) hlt _ hs' pLin0
    intro a
    rw [harmonicAddCell_getBang pLin i a.val linVal (by omega) (by rw [hS]; exact a.isLt)]
    rw [h0 a]
    by_cases hai : i = a.val
    · subst hai; simp [hiL]
    · have hiff : (L ≤ a.val ∧ a.val < i) ↔ (L ≤ a.val ∧ a.val < i + 1) := by omega
      simp [hai, hiff]
  · have hiR' : i = R := by omega
    subst hiR'
    simp only [hlt, ↓reduceIte]
    exact ⟨hS, h0⟩
termination_by R - i

private theorem elemPairAddQuadRow_spec {B : Nat} (L R : Nat) (hRB : R ≤ B) (qVal : ℚ)
    (row : Fin B) (j : Nat) (hjL : L ≤ j) (hjR : j ≤ R) (pQuad : Array ℚ) (hS : pQuad.size = B * B)
    (pQuad0 : Array ℚ) (h0 : ∀ (a b : Fin B),
      pQuad[a.val * B + b.val]! = pQuad0[a.val * B + b.val]! +
        if a = row ∧ L ≤ b.val ∧ b.val < j then qVal else 0) :
    let res := elemPairAddQuadRow L R qVal (row.val * B) j pQuad
    res.size = B * B ∧ ∀ (a b : Fin B),
      res[a.val * B + b.val]! = pQuad0[a.val * B + b.val]! +
        if a = row ∧ L ≤ b.val ∧ b.val < R then qVal else 0 := by
  unfold elemPairAddQuadRow
  by_cases hlt : j < R
  · simp only [hlt, hjL, ↓reduceIte]
    have hjB : j < B := by omega
    have hs' : (harmonicAddCell pQuad (row.val * B + j) qVal).size = B * B := by
      rw [harmonicAddCell_size, hS]
    apply elemPairAddQuadRow_spec L R hRB qVal row (j + 1) (by omega) hlt _ hs' pQuad0
    intro a b
    have hlt1 : row.val * B + j < B * B := flat_idx_lt row ⟨j, hjB⟩
    have hlt2 : a.val * B + b.val < B * B := flat_idx_lt a b
    rw [harmonicAddCell_getBang pQuad _ _ qVal (by rw [hS]; exact hlt1) (by rw [hS]; exact hlt2)]
    rw [h0 a b]
    simp only [flat_idx_eq_iff hjB b.isLt]
    by_cases ha : a = row
    · subst ha
      by_cases hbj : j = b.val
      · subst hbj; simp [hjL]
      · have hiff : (L ≤ b.val ∧ b.val < j) ↔ (L ≤ b.val ∧ b.val < j + 1) := by omega
        simp [hbj, hiff]
    · have hne : row.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [ha, hne]
  · have hjR' : j = R := by omega
    subst hjR'
    simp only [hlt, ↓reduceIte]
    exact ⟨hS, h0⟩
termination_by R - j

private theorem elemPairAddQuad_spec {B : Nat} (L R : Nat) (hRB : R ≤ B) (qVal : ℚ)
    (i : Nat) (hiL : L ≤ i) (hiR : i ≤ R) (pQuad : Array ℚ) (hS : pQuad.size = B * B)
    (pQuad0 : Array ℚ) (h0 : ∀ (a b : Fin B),
      pQuad[a.val * B + b.val]! = pQuad0[a.val * B + b.val]! +
        if (L ≤ a.val ∧ a.val < i) ∧ (L ≤ b.val ∧ b.val < R) then qVal else 0) :
    let res := elemPairAddQuad B L R qVal i pQuad
    res.size = B * B ∧ ∀ (a b : Fin B),
      res[a.val * B + b.val]! = pQuad0[a.val * B + b.val]! +
        if (L ≤ a.val ∧ a.val < R) ∧ (L ≤ b.val ∧ b.val < R) then qVal else 0 := by
  unfold elemPairAddQuad
  by_cases hlt : i < R
  · simp only [hlt, hiL, ↓reduceIte]
    have hiB : i < B := by omega
    have hrow := elemPairAddQuadRow_spec L R hRB qVal ⟨i, hiB⟩ L (le_refl L) (by omega) pQuad hS pQuad
      (fun a b => by simp)
    apply elemPairAddQuad_spec L R hRB qVal (i + 1) (by omega) hlt _ hrow.1 pQuad0
    intro a b
    rw [hrow.2 a b, h0 a b]
    by_cases hai : a.val = i
    · have haeq : a = ⟨i, hiB⟩ := Fin.ext hai
      subst haeq
      by_cases hb : L ≤ b.val ∧ b.val < R <;> simp [hiL, hb]
    · have hane : a ≠ ⟨i, hiB⟩ := fun h => hai (congrArg Fin.val h)
      have hiff : (L ≤ a.val ∧ a.val < i) ↔ (L ≤ a.val ∧ a.val < i + 1) := by omega
      simp [hane, hiff]
  · have hiR' : i = R := by omega
    subst hiR'
    simp only [hlt, ↓reduceIte]
    exact ⟨hS, h0⟩
termination_by R - i

private theorem elemPolyLoop_spec {B e : Nat}
    (leftF rightF : Fin e → Fin B) (cF lF qF : Fin e → ℚ)
    (k : Nat) (hk : k ≤ e) (pConst : ℚ) (pLin pQuad : Array ℚ)
    (hLinS : pLin.size = B) (hQuadS : pQuad.size = B * B)
    (hC : pConst = ∑ m ∈ Finset.range k, if hm : m < e then cF ⟨m, hm⟩ else 0)
    (hL : ∀ a : Fin B, pLin[a.val]! = ∑ m ∈ Finset.range k,
      if hm : m < e then if (leftF ⟨m, hm⟩).val ≤ a.val ∧ a.val < (rightF ⟨m, hm⟩).val then lF ⟨m, hm⟩ else 0 else 0)
    (hQ : ∀ a b : Fin B, pQuad[a.val * B + b.val]! = ∑ m ∈ Finset.range k,
      if hm : m < e then
        if ((leftF ⟨m, hm⟩).val ≤ a.val ∧ a.val < (rightF ⟨m, hm⟩).val) ∧
           ((leftF ⟨m, hm⟩).val ≤ b.val ∧ b.val < (rightF ⟨m, hm⟩).val) then qF ⟨m, hm⟩ else 0
      else 0) :
    let res := elemPolyLoop B e
      (Array.ofFn fun idx => (leftF idx).val) (Array.ofFn fun idx => (rightF idx).val)
      (Array.ofFn cF) (Array.ofFn lF) (Array.ofFn qF) k pConst pLin pQuad
    res.2.1.size = B ∧ res.2.2.size = B * B ∧
    res.1 = ∑ m : Fin e, cF m ∧
    (∀ a : Fin B, res.2.1[a.val]! = ∑ m : Fin e,
      if (leftF m).val ≤ a.val ∧ a.val < (rightF m).val then lF m else 0) ∧
    (∀ a b : Fin B, res.2.2[a.val * B + b.val]! = ∑ m : Fin e,
      if ((leftF m).val ≤ a.val ∧ a.val < (rightF m).val) ∧
         ((leftF m).val ≤ b.val ∧ b.val < (rightF m).val) then qF m else 0) := by
  unfold elemPolyLoop
  by_cases hlt : k < e
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang (fun idx => (leftF idx).val) ⟨k, hlt⟩,
        array_ofFn_getBang (fun idx => (rightF idx).val) ⟨k, hlt⟩,
        array_ofFn_getBang cF ⟨k, hlt⟩,
        array_ofFn_getBang lF ⟨k, hlt⟩,
        array_ofFn_getBang qF ⟨k, hlt⟩]
    set L := (leftF ⟨k, hlt⟩).val
    set R := (rightF ⟨k, hlt⟩).val
    have hRB : R ≤ B := Nat.le_of_lt (rightF ⟨k, hlt⟩).isLt
    have hR' : (if R ≤ B then R else B) = R := ite_eq_left hRB
    simp only [hR']
    have hC' : Rat.add pConst (cF ⟨k, hlt⟩) =
        ∑ m ∈ Finset.range (k + 1), if hm : m < e then cF ⟨m, hm⟩ else 0 := by
      rw [Finset.sum_range_succ, ← hC, dite_eq_left hlt]; rfl
    have hLinStep :
        let pL' := if (decide (L < R) && lF ⟨k, hlt⟩ != 0) = true then elemPairAddLin L R (lF ⟨k, hlt⟩) L pLin else pLin
        pL'.size = B ∧ ∀ a : Fin B, pL'[a.val]! = ∑ m ∈ Finset.range (k + 1),
          if hm : m < e then if (leftF ⟨m, hm⟩).val ≤ a.val ∧ a.val < (rightF ⟨m, hm⟩).val then lF ⟨m, hm⟩ else 0 else 0 := by
      dsimp only
      by_cases hcond : (decide (L < R) && lF ⟨k, hlt⟩ != 0) = true
      · simp only [hcond, ↓reduceIte]
        have hLR : L < R := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have hres := elemPairAddLin_spec L R hRB (lF ⟨k, hlt⟩) L (le_refl L) (Nat.le_of_lt hLR) pLin hLinS pLin
          (fun a => by simp)
        refine ⟨hres.1, fun a => ?_⟩
        rw [hres.2 a, Finset.sum_range_succ, ← hL a, dite_eq_left hlt]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hLinS, fun a => ?_⟩
        rw [Finset.sum_range_succ, ← hL a, dite_eq_left hlt]
        have hcase : ¬ (L < R) ∨ lF ⟨k, hlt⟩ = 0 := by
          by_cases hLR : L < R
          · right
            by_contra hne
            apply hcond
            simp [hLR, hne]
          · exact Or.inl hLR
        rcases hcase with hnot | hl0
        · have hno : ¬ ((leftF ⟨k, hlt⟩).val ≤ a.val ∧ a.val < (rightF ⟨k, hlt⟩).val) := by omega
          simp only [hno, ↓reduceIte, add_zero]
        · simp [hl0]
    have hQuadStep :
        let pQ' := if (decide (L < R) && qF ⟨k, hlt⟩ != 0) = true then elemPairAddQuad B L R (qF ⟨k, hlt⟩) L pQuad else pQuad
        pQ'.size = B * B ∧ ∀ a b : Fin B, pQ'[a.val * B + b.val]! = ∑ m ∈ Finset.range (k + 1),
          if hm : m < e then
            if ((leftF ⟨m, hm⟩).val ≤ a.val ∧ a.val < (rightF ⟨m, hm⟩).val) ∧
               ((leftF ⟨m, hm⟩).val ≤ b.val ∧ b.val < (rightF ⟨m, hm⟩).val) then qF ⟨m, hm⟩ else 0
          else 0 := by
      dsimp only
      by_cases hcond : (decide (L < R) && qF ⟨k, hlt⟩ != 0) = true
      · simp only [hcond, ↓reduceIte]
        have hLR : L < R := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have hres := elemPairAddQuad_spec L R hRB (qF ⟨k, hlt⟩) L (le_refl L) (Nat.le_of_lt hLR) pQuad hQuadS pQuad
          (fun a b => by simp)
        refine ⟨hres.1, fun a b => ?_⟩
        rw [hres.2 a b, Finset.sum_range_succ, ← hQ a b, dite_eq_left hlt]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hQuadS, fun a b => ?_⟩
        rw [Finset.sum_range_succ, ← hQ a b, dite_eq_left hlt]
        have hcase : ¬ (L < R) ∨ qF ⟨k, hlt⟩ = 0 := by
          by_cases hLR : L < R
          · right; by_contra hne; apply hcond; simp [hLR, hne]
          · exact Or.inl hLR
        rcases hcase with hnot | hq0
        · have hno : ¬ (((leftF ⟨k, hlt⟩).val ≤ a.val ∧ a.val < (rightF ⟨k, hlt⟩).val) ∧
              ((leftF ⟨k, hlt⟩).val ≤ b.val ∧ b.val < (rightF ⟨k, hlt⟩).val)) := by omega
          simp only [hno, ↓reduceIte, add_zero]
        · simp [hq0]
    exact elemPolyLoop_spec leftF rightF cF lF qF (k + 1) hlt _ _ _ hLinStep.1 hQuadStep.1 hC' hLinStep.2 hQuadStep.2
  · have hke : k = e := by omega
    subst hke
    simp only [hlt, ↓reduceIte]
    refine ⟨hLinS, hQuadS, ?_, ?_, ?_⟩
    · rw [hC]; exact sum_range_dite cF
    · intro a; rw [hL a]
      exact sum_range_dite (fun m => if (leftF m).val ≤ a.val ∧ a.val < (rightF m).val then lF m else 0)
    · intro a b; rw [hQ a b]
      exact sum_range_dite (fun m =>
        if ((leftF m).val ≤ a.val ∧ a.val < (rightF m).val) ∧
           ((leftF m).val ≤ b.val ∧ b.val < (rightF m).val) then qF m else 0)
termination_by e - k

private theorem elemPolySubPenalty_spec {B : Nat} (cap : ℚ) (gapLo gapHi : Fin B → ℚ)
    (i : Nat) (hi : i ≤ B) (c0 : ℚ) (pLin0 : Array ℚ) (hS0 : pLin0.size = B)
    (pConst : ℚ) (pLin : Array ℚ) (hS : pLin.size = B)
    (hC : pConst = c0 - ∑ m ∈ Finset.range i, if hm : m < B then gapLo ⟨m, hm⟩ * cap else 0)
    (hL : ∀ a : Fin B, pLin[a.val]! = pLin0[a.val]! - if a.val < i then gapHi a - gapLo a else 0) :
    let res := elemPolySubPenalty B cap (Array.ofFn gapLo) (Array.ofFn gapHi) i pConst pLin
    res.2.size = B ∧
    res.1 = c0 - ∑ m : Fin B, gapLo m * cap ∧
    (∀ a : Fin B, res.2[a.val]! = pLin0[a.val]! - (gapHi a - gapLo a)) := by
  unfold elemPolySubPenalty
  by_cases hlt : i < B
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang gapLo ⟨i, hlt⟩, array_ofFn_getBang gapHi ⟨i, hlt⟩]
    have hC' : Rat.sub pConst (Rat.mul (gapLo ⟨i, hlt⟩) cap) =
        c0 - ∑ m ∈ Finset.range (i + 1), if hm : m < B then gapLo ⟨m, hm⟩ * cap else 0 := by
      rw [Finset.sum_range_succ, dite_eq_left hlt]
      change pConst - gapLo ⟨i, hlt⟩ * cap = _
      rw [hC]; ring
    have hs' : (pLin.set! i (Rat.sub pLin[i]! (Rat.sub (gapHi ⟨i, hlt⟩) (gapLo ⟨i, hlt⟩)))).size = B := by
      rw [array_size_set!, hS]
    apply elemPolySubPenalty_spec cap gapLo gapHi (i + 1) hlt c0 pLin0 hS0 _ _ hs' hC'
    intro a
    rw [array_getBang_set! pLin i a.val _ (by rw [hS]; exact hlt) (by rw [hS]; exact a.isLt)]
    by_cases hai : i = a.val
    · have haeq : ⟨i, hlt⟩ = a := Fin.ext hai
      simp only [hai, ↓reduceIte, Nat.lt_succ_self]
      have hprev := hL a
      rw [← hai] at hprev
      simp only [lt_irrefl, ↓reduceIte, sub_zero] at hprev
      change pLin[a.val]! - (gapHi a - gapLo a) = _
      rw [← hai, hprev]
    · simp only [hai, ↓reduceIte]
      have hiff : a.val < i ↔ a.val < i + 1 := by omega
      rw [hL a]
      simp only [hiff]
  · have hiB : i = B := by omega
    subst hiB
    simp only [hlt, ↓reduceIte]
    refine ⟨hS, ?_, fun a => by simpa [a.isLt] using hL a⟩
    rw [hC, sum_range_dite (fun m => gapLo m * cap)]
termination_by B - i

private theorem elemPolyAccum_spec {B e : Nat} (cap : ℚ)
    (leftF rightF : Fin e → Fin B) (cF lF qF : Fin e → ℚ) (gapLo gapHi : Fin B → ℚ) :
    let res := elemPolyAccum B e cap
      (Array.ofFn fun idx => (leftF idx).val) (Array.ofFn fun idx => (rightF idx).val)
      (Array.ofFn cF) (Array.ofFn lF) (Array.ofFn qF)
      (Array.ofFn gapLo) (Array.ofFn gapHi)
    res.1 = (∑ m : Fin e, cF m) - ∑ i : Fin B, gapLo i * cap ∧
    res.2.1 = Array.ofFn (fun a : Fin B =>
      (∑ m : Fin e, if (leftF m).val ≤ a.val ∧ a.val < (rightF m).val then lF m else 0) -
        (gapHi a - gapLo a)) ∧
    res.2.2 = flatMat (fun a b : Fin B =>
      ∑ m : Fin e,
        if ((leftF m).val ≤ a.val ∧ a.val < (rightF m).val) ∧
           ((leftF m).val ≤ b.val ∧ b.val < (rightF m).val) then qF m else 0) := by
  unfold elemPolyAccum
  have hloop := elemPolyLoop_spec leftF rightF cF lF qF 0 (Nat.zero_le e) 0
    (Array.replicate B 0) (Array.replicate (B * B) 0)
    (Array.size_replicate ..) (Array.size_replicate ..)
    (by simp)
    (fun a => by
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact a.isLt), Array.getElem_replicate]; simp)
    (fun a b => by
      have hlt := flat_idx_lt a b
      rw [array_getBang_eq _ _ (by rw [Array.size_replicate]; exact hlt), Array.getElem_replicate]; simp)
  rcases hloop with ⟨hLS, hQS, hC, hL, hQ⟩
  set p := elemPolyLoop B e (Array.ofFn fun idx => (leftF idx).val)
    (Array.ofFn fun idx => (rightF idx).val)
    (Array.ofFn cF) (Array.ofFn lF) (Array.ofFn qF) 0 0
    (Array.replicate B 0) (Array.replicate (B * B) 0)
  have hsub := elemPolySubPenalty_spec cap gapLo gapHi 0 (Nat.zero_le B) p.1 p.2.1 hLS p.1 p.2.1 hLS
    (by simp) (fun a => by simp)
  rcases hsub with ⟨hLS', hC', hL'⟩
  refine ⟨by rw [hC', hC], ?_, ?_⟩
  · apply Array.ext
    · rw [hLS', Array.size_ofFn]
    · intro i hi1 hi2
      have hiB : i < B := by rwa [hLS'] at hi1
      rw [Array.getElem_ofFn, ← array_getBang_eq _ i hi1, hL' ⟨i, hiB⟩, hL ⟨i, hiB⟩]
  · apply Array.ext
    · unfold flatMat
      rw [hQS, Array.size_ofFn]
    · intro idx h1 h2
      have hlt : idx < B * B := by rwa [hQS] at h1
      have hB : 0 < B := by
        cases B with
        | zero => simp at hlt
        | succ _ => exact Nat.succ_pos _
      have ha : idx / B < B := Nat.div_lt_of_lt_mul hlt
      have hb : idx % B < B := Nat.mod_lt idx hB
      have hidxeq : (idx / B) * B + idx % B = idx := by have := Nat.div_add_mod idx B; linarith
      dsimp only at h1 ⊢
      rw [← array_getBang_eq _ idx h1, ← array_getBang_eq (flatMat _) idx h2,
        ← hidxeq, flatMat_get _ ⟨idx / B, ha⟩ ⟨idx % B, hb⟩, hQ ⟨idx / B, ha⟩ ⟨idx % B, hb⟩]

/-- Compute `(pConst, pLin, pQuad)` for an `ElementaryPhaseBatch.Certificate` in `N27Native`. -/
@[noinline] def elementaryPolyNative {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate B e) :
    ℚ × Array ℚ × Array ℚ :=
  let lefts := Array.ofFn fun i : Fin e => (c.pair i).left.val
  let rights := Array.ofFn fun i : Fin e => (c.pair i).right.val
  let triples := Array.ofFn fun i : Fin e =>
    let p := c.pair i
    elemPairCoeffs B c.cap p.left.val p.right.val p.weight p.reference
      (toRB p.shift) (toRB p.cosine) (toRB p.sine) false 0
  let cVals := triples.map fun t => t.1
  let lVals := triples.map fun t => t.2.1
  let qVals := triples.map fun t => t.2.2
  elemPolyAccum B e c.cap lefts rights cVals lVals qVals
    (Array.ofFn c.gapLowerPrice) (Array.ofFn c.gapUpperPrice)

theorem elementaryPolyNative_eq {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate B e) :
    elementaryPolyNative c =
      (c.polynomial.constant, Array.ofFn c.polynomial.linear, flatMat c.polynomial.quadratic) := by
  unfold elementaryPolyNative
  dsimp only
  have hcV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.left.val p.right.val p.weight p.reference
        (toRB p.shift) (toRB p.cosine) (toRB p.sine) false 0).map (fun t => t.1) =
      Array.ofFn fun i : Fin e => (c.pair i).constantLower c.cap := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg Prod.fst (elemPairCoeffs_elementary_eq c.cap (c.pair i))
  have hlV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.left.val p.right.val p.weight p.reference
        (toRB p.shift) (toRB p.cosine) (toRB p.sine) false 0).map (fun t => t.2.1) =
      Array.ofFn fun i : Fin e => (c.pair i).linearLower c.cap := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg (fun t => t.2.1) (elemPairCoeffs_elementary_eq c.cap (c.pair i))
  have hqV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.left.val p.right.val p.weight p.reference
        (toRB p.shift) (toRB p.cosine) (toRB p.sine) false 0).map (fun t => t.2.2) =
      Array.ofFn fun i : Fin e => (c.pair i).quadratic := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg (fun t => t.2.2) (elemPairCoeffs_elementary_eq c.cap (c.pair i))
  rw [hcV, hlV, hqV]
  have hspec := elemPolyAccum_spec c.cap
    (fun i => (c.pair i).left) (fun i => (c.pair i).right)
    (fun i => (c.pair i).constantLower c.cap)
    (fun i => (c.pair i).linearLower c.cap)
    (fun i => (c.pair i).quadratic)
    c.gapLowerPrice c.gapUpperPrice
  rcases hspec with ⟨h1, h2, h3⟩
  apply Prod.ext
  · rw [h1]
    simp [DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.polynomial,
      DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.pairPolynomial,
      DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.gapPenalty,
      DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
      DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
      DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.polynomial]
  · apply Prod.ext
    · rw [h2]
      congr 1; funext a
      simp [DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.pairPolynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.gapPenalty,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.inSegment]
    · rw [h3]
      congr 1; funext a b
      simp [DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.pairPolynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate.gapPenalty,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.inSegment]

/-- Compute `(pConst, pLin, pQuad)` for a `SeventhPhaseBatch.Certificate` in `N27Native`. -/
@[noinline] def seventhPolyNative {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate B e) :
    ℚ × Array ℚ × Array ℚ :=
  let lefts := Array.ofFn fun i : Fin e => (c.pair i).base.left.val
  let rights := Array.ofFn fun i : Fin e => (c.pair i).base.right.val
  let triples := Array.ofFn fun i : Fin e =>
    let p := c.pair i
    elemPairCoeffs B c.cap p.base.left.val p.base.right.val p.base.weight p.base.reference
      (toRB p.base.shift) (toRB p.base.cosine) (toRB p.base.sine) true p.minorant7
  let cVals := triples.map fun t => t.1
  let lVals := triples.map fun t => t.2.1
  let qVals := triples.map fun t => t.2.2
  elemPolyAccum B e c.cap lefts rights cVals lVals qVals
    (Array.ofFn c.gapLowerPrice) (Array.ofFn c.gapUpperPrice)

theorem seventhPolyNative_eq {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate B e) :
    seventhPolyNative c =
      (c.polynomial.constant, Array.ofFn c.polynomial.linear, flatMat c.polynomial.quadratic) := by
  unfold seventhPolyNative
  dsimp only
  have hcV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.base.left.val p.base.right.val p.base.weight p.base.reference
        (toRB p.base.shift) (toRB p.base.cosine) (toRB p.base.sine) true p.minorant7).map (fun t => t.1) =
      Array.ofFn fun i : Fin e => (c.pair i).constantLower c.cap := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg Prod.fst (elemPairCoeffs_seventh_eq c.cap (c.pair i))
  have hlV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.base.left.val p.base.right.val p.base.weight p.base.reference
        (toRB p.base.shift) (toRB p.base.cosine) (toRB p.base.sine) true p.minorant7).map (fun t => t.2.1) =
      Array.ofFn fun i : Fin e => (c.pair i).linearLower c.cap := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg (fun t => t.2.1) (elemPairCoeffs_seventh_eq c.cap (c.pair i))
  have hqV : (Array.ofFn fun i : Fin e =>
      let p := c.pair i
      elemPairCoeffs B c.cap p.base.left.val p.base.right.val p.base.weight p.base.reference
        (toRB p.base.shift) (toRB p.base.cosine) (toRB p.base.sine) true p.minorant7).map (fun t => t.2.2) =
      Array.ofFn fun i : Fin e => (c.pair i).quadratic := by
    rw [Array.map_ofFn]
    congr 1; funext i; exact congrArg (fun t => t.2.2) (elemPairCoeffs_seventh_eq c.cap (c.pair i))
  rw [hcV, hlV, hqV]
  have hspec := elemPolyAccum_spec c.cap
    (fun i => (c.pair i).base.left) (fun i => (c.pair i).base.right)
    (fun i => (c.pair i).constantLower c.cap)
    (fun i => (c.pair i).linearLower c.cap)
    (fun i => (c.pair i).quadratic)
    c.gapLowerPrice c.gapUpperPrice
  rcases hspec with ⟨h1, h2, h3⟩
  apply Prod.ext
  · rw [h1]
    simp [DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.polynomial,
      DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.pairPolynomial,
      DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.gapPenalty,
      DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
      DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
      DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.polynomial]
  · apply Prod.ext
    · rw [h2]
      congr 1; funext a
      simp [DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.polynomial,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.pairPolynomial,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.gapPenalty,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.inSegment]
    · rw [h3]
      congr 1; funext a b
      simp [DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.polynomial,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.pairPolynomial,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate.gapPenalty,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.sub,
        DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Polynomial.weightedSum,
        DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair.polynomial,
        DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair.inSegment]

private theorem homogeneousCheckRow_iff {n : Nat}
    (c : DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate n)
    (i : Fin n) (j : Nat) (hj : j ≤ n) :
    homogeneousCheckRow n (c.polynomial.linear i)
      (rbScale (rbPow (toRB c.inverse) 2) (Rat.sub c.polynomial.constant c.target)).lo
      (toRB c.inverse) (Array.ofFn c.polynomial.linear)
      (flatMat c.polynomial.quadratic) (flatMat c.matrix) (i.val * n) j = true ↔
    ∀ b : Fin n, j ≤ b.val → c.matrix i b ≤ (c.coefficientBounds i b).lo := by
  unfold homogeneousCheckRow
  by_cases hlt : j < n
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang c.polynomial.linear ⟨j, hlt⟩,
        flatMat_get c.polynomial.quadratic i ⟨j, hlt⟩,
        flatMat_get c.matrix i ⟨j, hlt⟩, rle_eq]
    have hbound : Rat.add (c.polynomial.quadratic i ⟨j, hlt⟩)
        (Rat.add (rbScale (toRB c.inverse) (Rat.div (Rat.add (c.polynomial.linear i) (c.polynomial.linear ⟨j, hlt⟩)) (rnat 2))).lo
          (rbScale (rbPow (toRB c.inverse) 2) (Rat.sub c.polynomial.constant c.target)).lo) =
        (c.coefficientBounds i ⟨j, hlt⟩).lo := by
      unfold DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate.coefficientBounds
      rw [rbPow_eq, rbScale_eq, rbScale_eq]
      simp only [rnat_eq, rat_add_eq, rat_sub_eq, rat_div_eq, toRB,
        addBounds, pointBounds, Nat.cast_ofNat]
    rw [hbound]
    by_cases hok : c.matrix i ⟨j, hlt⟩ ≤ (c.coefficientBounds i ⟨j, hlt⟩).lo
    · simp only [hok, decide_true, ↓reduceIte]
      rw [homogeneousCheckRow_iff c i (j + 1) hlt]
      constructor
      · intro hall b hb
        by_cases hbj : b.val = j
        · have : b = ⟨j, hlt⟩ := Fin.ext hbj; rw [this]; exact hok
        · exact hall b (by omega)
      · intro hall b hb; exact hall b (by omega)
    · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall; exact hok (hall ⟨j, hlt⟩ (le_refl _))
  · have hjn : j = n := by omega
    subst hjn
    simp only [hlt, ↓reduceIte, true_iff]
    intro b hb; omega
termination_by n - j

private theorem homogeneousCheckLoop_iff {n : Nat}
    (c : DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate n)
    (i : Nat) (hi : i ≤ n) :
    homogeneousCheckLoop n
      (rbScale (rbPow (toRB c.inverse) 2) (Rat.sub c.polynomial.constant c.target)).lo
      (toRB c.inverse) (Array.ofFn c.polynomial.linear)
      (flatMat c.polynomial.quadratic) (flatMat c.matrix) i = true ↔
    ∀ a b : Fin n, i ≤ a.val → c.matrix a b ≤ (c.coefficientBounds a b).lo := by
  unfold homogeneousCheckLoop
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang c.polynomial.linear ⟨i, hlt⟩]
    by_cases hr : homogeneousCheckRow n (c.polynomial.linear ⟨i, hlt⟩)
        (rbScale (rbPow (toRB c.inverse) 2) (Rat.sub c.polynomial.constant c.target)).lo
        (toRB c.inverse) (Array.ofFn c.polynomial.linear)
        (flatMat c.polynomial.quadratic) (flatMat c.matrix) (i * n) 0 = true
    · simp only [hr, ↓reduceIte]
      rw [homogeneousCheckLoop_iff c (i + 1) hlt]
      have hr' := (homogeneousCheckRow_iff c ⟨i, hlt⟩ 0 (Nat.zero_le n)).mp hr
      constructor
      · intro hall a b ha
        by_cases hai : a.val = i
        · have : a = ⟨i, hlt⟩ := Fin.ext hai; rw [this]; exact hr' b (Nat.zero_le _)
        · exact hall a b (by omega)
      · intro hall a b ha; exact hall a b (by omega)
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact hr ((homogeneousCheckRow_iff c ⟨i, hlt⟩ 0 (Nat.zero_le n)).mpr
        (fun b _ => hall ⟨i, hlt⟩ b (le_refl _)))
  · have hin : i = n := by omega
    subst hin
    simp only [hlt, ↓reduceIte, true_iff]
    intro a _ ha; omega
termination_by n - i

theorem homogeneousCheckCore_eq {n : Nat}
    (c : DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate n) :
    homogeneousCheckCore n c.polynomial.constant (Array.ofFn c.polynomial.linear)
      (flatMat c.polynomial.quadratic) c.target c.mass.lo c.mass.hi (flatMat c.matrix) =
    c.check := by
  rw [Bool.eq_iff_iff]
  unfold homogeneousCheckCore DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate.check
  dsimp only
  have hinv : (⟨Rat.inv c.mass.hi, Rat.inv c.mass.lo⟩ : RBounds) = toRB c.inverse := rfl
  have hinvLo : Rat.inv c.mass.hi = c.inverse.lo := rfl
  rw [rlt_eq, rle_eq, decide_eq_true_eq]
  change (if !(decide (0 < c.mass.lo) && decide (0 ≤ c.inverse.lo)) then false
    else homogeneousCheckLoop n
      (rbScale (rbPow (toRB c.inverse) 2) (Rat.sub c.polynomial.constant c.target)).lo
      (toRB c.inverse) (Array.ofFn c.polynomial.linear)
      (flatMat c.polynomial.quadratic) (flatMat c.matrix) 0) = true ↔ _
  by_cases h0 : 0 < c.mass.lo ∧ 0 ≤ c.inverse.lo
  · simp only [h0.1, h0.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, true_and]
    rw [homogeneousCheckLoop_iff c 0 (Nat.zero_le n)]
    constructor
    · intro h a b; exact h a b (Nat.zero_le _)
    · intro h a b _; exact h a b
  · have hf : (decide (0 < c.mass.lo) && decide (0 ≤ c.inverse.lo)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact h0 h
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    exact h0 ⟨h1, h2⟩

/-- Fast native homogeneous check for an `ElementaryPhaseBatch.Certificate`, reusing a
precomputed polynomial triple `(pConst, pLin, pQuad)`. -/
theorem elementaryHomogeneousCheck_eq {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate B e)
    (target : ℚ) (mass : Bounds) (matrix : Fin B → Fin B → ℚ) :
    let (pC, pL, pQ) := elementaryPolyNative c
    homogeneousCheckCore B pC pL pQ target mass.lo mass.hi (flatMat matrix) =
    (DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate.mk c.polynomial target mass matrix).check := by
  dsimp only
  rw [elementaryPolyNative_eq]
  exact homogeneousCheckCore_eq ⟨c.polynomial, target, mass, matrix⟩

/-- Fast native homogeneous check for a `SeventhPhaseBatch.Certificate`, reusing a
precomputed polynomial triple `(pConst, pLin, pQuad)`. -/
theorem seventhHomogeneousCheck_eq {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate B e)
    (target : ℚ) (mass : Bounds) (matrix : Fin B → Fin B → ℚ) :
    let (pC, pL, pQ) := seventhPolyNative c
    homogeneousCheckCore B pC pL pQ target mass.lo mass.hi (flatMat matrix) =
    (DiskCovering.N27.Lower.Residual.HomogeneousPhaseBatch.Certificate.mk c.polynomial target mass matrix).check := by
  dsimp only
  rw [seventhPolyNative_eq]
  exact homogeneousCheckCore_eq ⟨c.polynomial, target, mass, matrix⟩

/-- Untrusted precompiled Gram proposal using `NativeKernel.gramProposeCore`. -/
@[noinline] def proposeGramNative {n r : Nat}
    (matArr : Array ℚ) (keep : Fin r → Fin n) (lift : Fin r → Fin n → ℚ) :
    DiskCovering.Energy.Graph.GramDomination.Certificate n r :=
  let keepArr := Array.ofFn fun i : Fin r => (keep i).val
  let liftArr := flatMat lift
  let (factorArr, pivotArr) := gramProposeCore n r matArr keepArr liftArr
  { factor := fun k i => factorArr[k.val * n + i.val]!
    pivot := fun k => pivotArr[k.val]! }

/-- Untrusted precompiled Gram proposal for full-rank identity keep/lift. -/
@[noinline] def proposeGramIdNative {n : Nat} (mat : Fin n → Fin n → ℚ) :
    DiskCovering.Energy.Graph.GramDomination.Certificate n n :=
  let matArr := flatMat mat
  let keepArr := Array.ofFn fun i : Fin n => i.val
  let liftArr := flatMat (fun i j : Fin n => if i = j then (1 : ℚ) else 0)
  let (factorArr, pivotArr) := gramProposeCore n n matArr keepArr liftArr
  { factor := fun k i => factorArr[k.val * n + i.val]!
    pivot := fun k => pivotArr[k.val]! }

/-- Eagerly materialized square matrix backed by a flat `Array ℚ` so callers do not
re-evaluate the producer closure on every `(i, j)` lookup. -/
structure MatTable (B : Nat) where
  data : Array ℚ

def MatTable.get {B : Nat} (t : MatTable B) (i j : Fin B) : ℚ :=
  t.data[i.val * B + j.val]!

/-- Untrusted precompiled homogeneous matrix proposal for a `SeventhPhaseBatch.Certificate`. -/
@[noinline] def seventhHomogeneousMatrix {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate B e)
    (target : ℚ) (mass : Bounds) : MatTable B :=
  let (pC, pL, pQ) := seventhPolyNative c
  ⟨homogeneousMatrixCore B pC pL pQ target mass.lo mass.hi⟩

/-- Untrusted precompiled homogeneous matrix proposal for an `ElementaryPhaseBatch.Certificate`. -/
@[noinline] def elementaryHomogeneousMatrix {B e : Nat}
    (c : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate B e)
    (target : ℚ) (mass : Bounds) : MatTable B :=
  let (pC, pL, pQ) := elementaryPolyNative c
  ⟨homogeneousMatrixCore B pC pL pQ target mass.lo mass.hi⟩

end ElemPoly

/-! ## Section C: Native Ordinary Source Tree & Leaf Evaluator (`OrdinaryStream`) -/

section OrdinaryNative

private theorem array_ofFn_getBang_eq {α : Type} [Inhabited α] {n : Nat} (a : Array α)
    (hs : a.size = n) :
    Array.ofFn (fun i : Fin n => a[i.val]!) = a := by
  apply Array.ext
  · rw [Array.size_ofFn, hs]
  · intro i h1 h2
    rw [Array.getElem_ofFn, array_getBang_eq a i h2]

private theorem affineClipPrices_size (m : Nat) (raw : Array ℚ) (j : Nat) (hj : j ≤ m)
    (acc : Array ℚ) (ha : acc.size = j) :
    (affineClipPrices m raw j acc).size = m := by
  unfold affineClipPrices
  by_cases hlt : j < m
  · simp only [hlt, ↓reduceIte]
    exact affineClipPrices_size m raw (j + 1) hlt _ (by rw [Array.size_push, ha])
  · have hjm : j = m := by omega
    rw [hjm] at hlt ha ⊢; simp [ha]
termination_by m - j

private theorem affineBuildPayment_size (n : Nat) (box g : Array RBounds) (priced : Array ℚ)
    (i : Nat) (hi : i ≤ n) (acc : Array ℚ) (ha : acc.size = i) :
    (affineBuildPayment n box g priced i acc).size = n := by
  unfold affineBuildPayment
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    exact affineBuildPayment_size n box g priced (i + 1) hlt _ (by rw [Array.size_push, ha])
  · have hin : i = n := by omega
    rw [hin] at hlt ha ⊢; simp [ha]
termination_by n - i

private theorem affineProposeCore_size (n m : Nat) (A : Array ℚ) (box g : Array RBounds)
    (code : NativePriceCode) :
    (affineProposeCore n m A box g code).1.size = m ∧
    (affineProposeCore n m A box g code).2.size = n := by
  unfold affineProposeCore
  exact ⟨affineClipPrices_size m _ 0 (Nat.zero_le m) _ (by simp),
    affineBuildPayment_size n box g _ 0 (Nat.zero_le n) _ (by simp)⟩

private theorem piBoundsNative_eq :
    piBoundsNative = toRB DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds := by
  unfold piBoundsNative toRB DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds
  congr 1 <;> norm_num [Rat.divInt_eq_div]

private theorem hessianBoundLoNative_eq {n e : Nat}
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e) (j : Fin e) :
    hessianBoundLoNative (model.weight j) (model.curvature j) = (model.hessianBound j).lo := by
  unfold hessianBoundLoNative DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.hessianBound
  rw [piBoundsNative_eq, rbPow_eq, rbPoint_eq, rbMul_eq, rbScale_eq]
  rfl

private theorem cosineCurvatureCheckNative_eq (lo hi curv : ℚ) :
    cosineCurvatureCheckNative lo hi curv =
      DiskCovering.Energy.Analytic.CosineCurvature.check lo hi curv := by
  unfold cosineCurvatureCheckNative
  exact cosineCurvature_check_eq lo hi curv

private theorem ordinaryModelStaticLoop_sound {n e : Nat}
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e) (j : Nat) (hj : j ≤ e)
    (h : ordinaryModelStaticLoop e (Array.ofFn model.weight) (Array.ofFn model.lo)
      (Array.ofFn model.hi) (Array.ofFn model.curvature) (Array.ofFn model.hessianWeight) j = true) :
    ∀ k : Fin e, j ≤ k.val →
      0 ≤ model.weight k ∧
      model.hessianWeight k ≤ (model.hessianBound k).lo ∧
      DiskCovering.Energy.Analytic.CosineCurvature.check (model.lo k) (model.hi k) (model.curvature k) = true := by
  unfold ordinaryModelStaticLoop at h
  by_cases hlt : j < e
  · simp only [hlt, ↓reduceIte] at h
    rw [array_ofFn_getBang model.weight ⟨j, hlt⟩,
      array_ofFn_getBang model.lo ⟨j, hlt⟩,
      array_ofFn_getBang model.hi ⟨j, hlt⟩,
      array_ofFn_getBang model.curvature ⟨j, hlt⟩,
      array_ofFn_getBang model.hessianWeight ⟨j, hlt⟩] at h
    split at h
    · rename_i hcond
      have hrest := ordinaryModelStaticLoop_sound model (j + 1) hlt h
      rw [Bool.and_eq_true, Bool.and_eq_true, rle_eq, rle_eq,
        decide_eq_true_eq, decide_eq_true_eq,
        hessianBoundLoNative_eq, cosineCurvatureCheckNative_eq] at hcond
      intro k hk
      by_cases hkj : k.val = j
      · have hkeq : k = ⟨j, hlt⟩ := Fin.ext hkj
        rw [hkeq]
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      · exact hrest k (by omega)
    · simp at h
  · intro k hk; omega
termination_by e - j

private theorem ordinaryAllNonneg_sound {q : Nat} (f : Fin q → ℚ) (i : Nat) (hi : i ≤ q)
    (h : ordinaryAllNonneg (Array.ofFn f) q i = true) :
    ∀ k : Fin q, i ≤ k.val → 0 ≤ f k := by
  unfold ordinaryAllNonneg at h
  by_cases hlt : i < q
  · simp only [hlt, ↓reduceIte] at h
    rw [array_ofFn_getBang f ⟨i, hlt⟩, rle_eq] at h
    split at h
    · rename_i h0
      have h0' : 0 ≤ f ⟨i, hlt⟩ := of_decide_eq_true h0
      have hrest := ordinaryAllNonneg_sound f (i + 1) hlt h
      intro k hk
      by_cases hki : k.val = i
      · have : k = ⟨i, hlt⟩ := Fin.ext hki; rw [this]; exact h0'
      · exact hrest k (by omega)
    · simp at h
  · intro k hk; omega
termination_by q - i

private theorem ordinaryDot_spec {n r : Nat} (mat : Fin r → Fin n → ℚ) (j : Fin r)
    (pt : Array ℚ) (i : Nat) (hi : i ≤ n) (acc : ℚ)
    (hacc : acc = ∑ k ∈ Finset.range i, if hk : k < n then mat j ⟨k, hk⟩ * pt[k]! else 0) :
    ordinaryDot n (flatMat mat) (j.val * n) pt i acc =
      DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (mat j) (fun k : Fin n => pt[k.val]!) := by
  unfold ordinaryDot
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get mat j ⟨i, hlt⟩]
    have hacc' : (if (mat j ⟨i, hlt⟩ == 0) = true then acc else Rat.add acc (Rat.mul (mat j ⟨i, hlt⟩) pt[i]!)) =
        ∑ k ∈ Finset.range (i + 1), if hk : k < n then mat j ⟨k, hk⟩ * pt[k]! else 0 := by
      rw [Finset.sum_range_succ, dite_eq_left hlt, ← hacc]
      by_cases hz : mat j ⟨i, hlt⟩ = 0
      · simp [hz]
      · simp [hz]; rfl
    exact ordinaryDot_spec mat j pt (i + 1) hlt _ hacc'
  · have hin : i = n := by omega
    subst i
    simp only [hlt, ↓reduceIte]
    rw [hacc, sum_range_dite (fun k : Fin n => mat j k * pt[k.val]!)]
    rfl
termination_by n - i

private theorem ordinaryBuildExtARow_spec {n q : Nat} (V : Fin q → Fin n → ℚ) (j : Fin q)
    (neg : Bool) (i : Nat) (hi : i ≤ n) (acc : Array ℚ)
    (_hsz : acc.size = acc.size) :
    let res := ordinaryBuildExtARow n (flatMat V) (j.val * n) neg i acc
    res.size = acc.size + (n - i) ∧
    (∀ t < acc.size, res[t]! = acc[t]!) ∧
    (∀ k : Fin n, i ≤ k.val → res[acc.size + (k.val - i)]! = if neg then -V j k else V j k) := by
  unfold ordinaryBuildExtARow
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get V j ⟨i, hlt⟩]
    have hrec := ordinaryBuildExtARow_spec V j neg (i + 1) hlt
      (acc.push (if neg then Rat.neg (V j ⟨i, hlt⟩) else V j ⟨i, hlt⟩)) rfl
    rcases hrec with ⟨h1, h2, h3⟩
    refine ⟨by rw [h1, Array.size_push]; omega, ?_, ?_⟩
    · intro t ht
      rw [h2 t (by rw [Array.size_push]; omega)]
      rw [array_getBang_eq _ t (by rw [Array.size_push]; omega),
        array_getBang_eq acc t ht, Array.getElem_push_lt ht]
    · intro k hk
      by_cases hki : k.val = i
      · have hkeq : k = ⟨i, hlt⟩ := Fin.ext hki
        rw [hkeq]
        have hidx : acc.size + (i - i) = acc.size := by omega
        rw [hidx, h2 acc.size (by rw [Array.size_push]; omega)]
        rw [array_getBang_eq _ acc.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
        cases neg <;> simp [rat_neg_eq]
      · have hidx : acc.size + (k.val - i) = (acc.push (if neg then Rat.neg (V j ⟨i, hlt⟩) else V j ⟨i, hlt⟩)).size + (k.val - (i + 1)) := by
          rw [Array.size_push]; omega
        rw [hidx]
        exact h3 k (by omega)
  · have hin : i = n := by omega
    rw [hin] at hlt ⊢
    simp only [hlt, ↓reduceIte, Nat.sub_self, add_zero, true_and]
    exact ⟨fun _ _ => trivial, fun k hk => by omega⟩
termination_by n - i

private theorem ordinaryBuildExtALoop_spec {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (j : Nat) (hj : j ≤ q) (acc : Array ℚ)
    (hsz : acc.size = (m + 2 * j) * n)
    (hold : ∀ row : Fin m, ∀ col : Fin n, acc[row.val * n + col.val]! = S.A row col)
    (hnew : ∀ r : Fin q, r.val < j → ∀ col : Fin n,
      acc[(m + 2 * r.val) * n + col.val]! = V r col ∧
      acc[(m + 2 * r.val + 1) * n + col.val]! = -V r col) :
    let res := ordinaryBuildExtALoop n q (flatMat V) j acc
    res.size = (m + q * 2) * n ∧
    (∀ row : Fin m, ∀ col : Fin n, res[row.val * n + col.val]! = S.A row col) ∧
    (∀ r : Fin q, ∀ col : Fin n,
      res[(m + 2 * r.val) * n + col.val]! = V r col ∧
      res[(m + 2 * r.val + 1) * n + col.val]! = -V r col) := by
  unfold ordinaryBuildExtALoop
  by_cases hlt : j < q
  · simp only [hlt, ↓reduceIte]
    have hrow1 := ordinaryBuildExtARow_spec V ⟨j, hlt⟩ false 0 (Nat.zero_le n) acc rfl
    set acc1 := ordinaryBuildExtARow n (flatMat V) (j * n) false 0 acc
    have hrow2 := ordinaryBuildExtARow_spec V ⟨j, hlt⟩ true 0 (Nat.zero_le n) acc1 rfl
    set acc2 := ordinaryBuildExtARow n (flatMat V) (j * n) true 0 acc1
    have hs1 : acc1.size = (m + 2 * j + 1) * n := by simp only [hrow1.1, hsz, Nat.sub_zero]; ring
    have hs2 : acc2.size = (m + 2 * (j + 1)) * n := by simp only [hrow2.1, hs1, Nat.sub_zero]; ring
    have hle1 : acc.size ≤ acc1.size := by rw [hsz, hs1]; exact Nat.mul_le_mul_right n (by omega)
    apply ordinaryBuildExtALoop_spec S V (j + 1) hlt acc2 hs2
    · intro row col
      have hidx : row.val * n + col.val < acc.size := by
        rw [hsz]; have := flat_idx_lt (⟨row.val, by omega⟩ : Fin (m + 2 * j)) col; exact this
      rw [hrow2.2.1 _ (Nat.lt_of_lt_of_le hidx hle1), hrow1.2.1 _ hidx, hold row col]
    · intro r hr col
      by_cases hrj : r.val = j
      · have hreq : r = ⟨j, hlt⟩ := Fin.ext hrj
        rw [hreq]
        constructor
        · have hidx1 : (m + 2 * j) * n + col.val < acc1.size := by
            rw [hs1]; have := flat_idx_lt (⟨m + 2 * j, by omega⟩ : Fin (m + 2 * j + 1)) col; exact this
          rw [hrow2.2.1 _ hidx1]
          have hpos : (m + 2 * j) * n + col.val = acc.size + (col.val - 0) := by rw [hsz]; omega
          rw [hpos, hrow1.2.2 col (Nat.zero_le _)]; simp
        · have hpos : (m + 2 * j + 1) * n + col.val = acc1.size + (col.val - 0) := by rw [hs1]; omega
          rw [hpos, hrow2.2.2 col (Nat.zero_le _)]; simp
      · have hlt_r : r.val < j := by omega
        have hidx1 : (m + 2 * r.val) * n + col.val < acc.size := by
          rw [hsz]; exact flat_idx_lt (⟨m + 2 * r.val, by omega⟩ : Fin (m + 2 * j)) col
        have hidx2 : (m + 2 * r.val + 1) * n + col.val < acc.size := by
          rw [hsz]; exact flat_idx_lt (⟨m + 2 * r.val + 1, by omega⟩ : Fin (m + 2 * j)) col
        constructor
        · rw [hrow2.2.1 _ (Nat.lt_of_lt_of_le hidx1 hle1), hrow1.2.1 _ hidx1, (hnew r hlt_r col).1]
        · rw [hrow2.2.1 _ (Nat.lt_of_lt_of_le hidx2 hle1), hrow1.2.1 _ hidx2, (hnew r hlt_r col).2]
  · have hjq : j = q := by omega
    subst j
    simp only [hlt, ↓reduceIte]
    refine ⟨by rw [hsz]; ring, hold, fun r col => hnew r r.isLt col⟩
termination_by q - j

private theorem ordinaryBuildExtA_eq {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) :
    ordinaryBuildExtA n q (flatMat S.A) (flatMat V) =
      flatMat (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).A := by
  unfold ordinaryBuildExtA
  have hspec := ordinaryBuildExtALoop_spec S V 0 (Nat.zero_le q) (flatMat S.A)
    (by simp [flatMat]) (fun r c => flatMat_get S.A r c) (fun r hr => by omega)
  rcases hspec with ⟨hsz, hold, hnew⟩
  apply Array.ext
  · rw [hsz]; simp [flatMat]
  · intro idx h1 h2
    have hlt : idx < (m + q * 2) * n := by rwa [hsz] at h1
    have hn : 0 < n := by cases n with | zero => simp at hlt | succ _ => exact Nat.succ_pos _
    have hr : idx / n < m + q * 2 := by rw [Nat.mul_comm] at hlt; exact Nat.div_lt_of_lt_mul hlt
    have hc : idx % n < n := Nat.mod_lt idx hn
    have heq : (idx / n) * n + idx % n = idx := by have := Nat.div_add_mod idx n; linarith
    rw [← array_getBang_eq _ idx h1, ← array_getBang_eq (flatMat _) idx h2,
      ← heq, flatMat_get _ ⟨idx / n, hr⟩ ⟨idx % n, hc⟩]
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    by_cases hm : idx / n < m
    · have hrow : (⟨idx / n, hr⟩ : Fin (m + q * 2)) = Fin.castAdd (q * 2) ⟨idx / n, hm⟩ := rfl
      rw [hrow, Fin.addCases_left]
      exact hold ⟨idx / n, hm⟩ ⟨idx % n, hc⟩
    · have hk : idx / n - m < q * 2 := by omega
      have hrow : (⟨idx / n, hr⟩ : Fin (m + q * 2)) = Fin.natAdd m ⟨idx / n - m, hk⟩ := by
        ext; dsimp; omega
      rw [hrow, Fin.addCases_right]
      have hq : (idx / n - m) / 2 < q := by omega
      by_cases heven : (idx / n - m) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hpos : idx / n = m + 2 * ((idx / n - m) / 2) := by omega
        have hne := (hnew ⟨(idx / n - m) / 2, hq⟩ ⟨idx % n, hc⟩).1
        dsimp only at hne
        rwa [show (m + 2 * ((idx / n - m) / 2)) * n + idx % n = (idx / n) * n + idx % n by rw [← hpos]] at hne
      · simp only [heven, ↓reduceIte]
        have hpos : idx / n = m + 2 * ((idx / n - m) / 2) + 1 := by omega
        have hne := (hnew ⟨(idx / n - m) / 2, hq⟩ ⟨idx % n, hc⟩).2
        dsimp only at hne
        rwa [show (m + 2 * ((idx / n - m) / 2) + 1) * n + idx % n = (idx / n) * n + idx % n by rw [← hpos]] at hne

private theorem ordinaryBuildExtRhsLoop_spec {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) (j : Nat) (hj : j ≤ q)
    (acc : Array ℚ) (hsz : acc.size = m + 2 * j)
    (hold : ∀ row : Fin m, acc[row.val]! = S.rhs row)
    (hnew : ∀ r : Fin q, r.val < j →
      acc[m + 2 * r.val]! = (box r).lo ∧ acc[m + 2 * r.val + 1]! = -(box r).hi) :
    let res := ordinaryBuildExtRhsLoop q (Array.ofFn fun i => toRB (box i)) j acc
    res.size = m + q * 2 ∧
    (∀ row : Fin m, res[row.val]! = S.rhs row) ∧
    (∀ r : Fin q, res[m + 2 * r.val]! = (box r).lo ∧ res[m + 2 * r.val + 1]! = -(box r).hi) := by
  unfold ordinaryBuildExtRhsLoop
  by_cases hlt : j < q
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang (fun i => toRB (box i)) ⟨j, hlt⟩]
    dsimp only [toRB]
    set acc1 := acc.push (box ⟨j, hlt⟩).lo
    set acc2 := acc1.push (Rat.neg (box ⟨j, hlt⟩).hi)
    have hs1 : acc1.size = m + 2 * j + 1 := by rw [Array.size_push, hsz]
    have hs2 : acc2.size = m + 2 * (j + 1) := by rw [Array.size_push, hs1]; omega
    apply ordinaryBuildExtRhsLoop_spec S box (j + 1) hlt acc2 hs2
    · intro row
      rw [array_getBang_eq acc2 row.val (by rw [hs2]; omega),
        Array.getElem_push_lt (by rw [hs1]; omega),
        Array.getElem_push_lt (by rw [hsz]; omega),
        ← array_getBang_eq acc row.val (by rw [hsz]; omega), hold row]
    · intro r hr
      by_cases hrj : r.val = j
      · have hreq : r = ⟨j, hlt⟩ := Fin.ext hrj
        rw [hreq]
        constructor
        · rw [array_getBang_eq acc2 (m + 2 * j) (by rw [hs2]; omega),
            Array.getElem_push_lt (by rw [hs1]; omega)]
          have : acc1[m + 2 * j]'(by rw [hs1]; omega) = acc1[acc.size]'(by rw [Array.size_push]; omega) := by
            congr 1; exact hsz.symm
          rw [this, Array.getElem_push_eq]
        · rw [array_getBang_eq acc2 (m + 2 * j + 1) (by rw [hs2]; omega)]
          have : acc2[m + 2 * j + 1]'(by rw [hs2]; omega) = acc2[acc1.size]'(by rw [Array.size_push]; omega) := by
            congr 1; exact hs1.symm
          rw [this, Array.getElem_push_eq]; exact rat_neg_eq _
      · have hlt_r : r.val < j := by omega
        constructor
        · rw [array_getBang_eq acc2 (m + 2 * r.val) (by rw [hs2]; omega),
            Array.getElem_push_lt (by rw [hs1]; omega),
            Array.getElem_push_lt (by rw [hsz]; omega),
            ← array_getBang_eq acc (m + 2 * r.val) (by rw [hsz]; omega), (hnew r hlt_r).1]
        · rw [array_getBang_eq acc2 (m + 2 * r.val + 1) (by rw [hs2]; omega),
            Array.getElem_push_lt (by rw [hs1]; omega),
            Array.getElem_push_lt (by rw [hsz]; omega),
            ← array_getBang_eq acc (m + 2 * r.val + 1) (by rw [hsz]; omega), (hnew r hlt_r).2]
  · have hjq : j = q := by omega
    subst j
    simp only [hlt, ↓reduceIte]
    exact ⟨by rw [hsz]; omega, hold, fun r => hnew r r.isLt⟩
termination_by q - j

private theorem ordinaryBuildExtRhs_eq {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q) :
    ordinaryBuildExtRhs q (Array.ofFn S.rhs) (Array.ofFn fun i => toRB (box i)) =
      Array.ofFn (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).rhs := by
  unfold ordinaryBuildExtRhs
  have hspec := ordinaryBuildExtRhsLoop_spec S box 0 (Nat.zero_le q) (Array.ofFn S.rhs)
    (by simp) (fun r => array_ofFn_getBang S.rhs r) (fun r hr => by omega)
  rcases hspec with ⟨hsz, hold, hnew⟩
  apply Array.ext
  · rw [hsz, Array.size_ofFn]
  · intro idx h1 h2
    have hlt : idx < m + q * 2 := by rwa [hsz] at h1
    rw [Array.getElem_ofFn, ← array_getBang_eq _ idx h1]
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    by_cases hm : idx < m
    · have hrow : (⟨idx, hlt⟩ : Fin (m + q * 2)) = Fin.castAdd (q * 2) ⟨idx, hm⟩ := rfl
      rw [hrow, Fin.addCases_left]; exact hold ⟨idx, hm⟩
    · have hk : idx - m < q * 2 := by omega
      have hrow : (⟨idx, hlt⟩ : Fin (m + q * 2)) = Fin.natAdd m ⟨idx - m, hk⟩ := by ext; dsimp; omega
      rw [hrow, Fin.addCases_right]
      have hq : (idx - m) / 2 < q := by omega
      by_cases heven : (idx - m) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hne := (hnew ⟨(idx - m) / 2, hq⟩).1
        dsimp only at hne
        rwa [show m + 2 * ((idx - m) / 2) = idx by omega] at hne
      · simp only [heven, ↓reduceIte]
        have hne := (hnew ⟨(idx - m) / 2, hq⟩).2
        dsimp only at hne
        rwa [show m + 2 * ((idx - m) / 2) + 1 = idx by omega] at hne

private theorem ordinaryRowPointBounds_spec {n r : Nat} (M : Fin r → Fin n → ℚ) (j : Fin r)
    (neg : Bool) (i : Nat) (hi : i ≤ n) (acc : Array RBounds) (hsz : acc.size = i)
    (hacc : ∀ k : Fin n, k.val < i →
      acc[k.val]! = toRB (pointBounds (if neg then -M j k else M j k))) :
    ordinaryRowPointBounds n (flatMat M) (j.val * n) neg i acc =
      Array.ofFn (fun k : Fin n => toRB (pointBounds (if neg then -M j k else M j k))) := by
  unfold ordinaryRowPointBounds
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get M j ⟨i, hlt⟩]
    apply ordinaryRowPointBounds_spec M j neg (i + 1) hlt _ (by rw [Array.size_push, hsz])
    intro k hk
    by_cases hki : k.val = i
    · have hkeq : k = ⟨i, hlt⟩ := Fin.ext hki
      set elem := rbPoint (if neg = true then Rat.neg (M j ⟨i, hlt⟩) else M j ⟨i, hlt⟩)
      rw [hkeq, array_getBang_eq (acc.push elem) i (by rw [Array.size_push, hsz]; exact Nat.lt_succ_self i)]
      have hpos : (acc.push elem)[i]'(by rw [Array.size_push, hsz]; exact Nat.lt_succ_self i) =
          (acc.push elem)[acc.size]'(by rw [Array.size_push]; exact Nat.lt_succ_self _) := by
        congr 1; exact hsz.symm
      rw [hpos, Array.getElem_push_eq]
      cases neg <;> simp [elem, rbPoint_eq, rat_neg_eq]
    · rw [array_getBang_eq _ k.val (by rw [Array.size_push, hsz]; omega),
        Array.getElem_push_lt (by rw [hsz]; omega),
        ← array_getBang_eq acc k.val (by rw [hsz]; omega)]
      exact hacc k (by omega)
  · have hin : i = n := by omega
    rw [hin] at hlt hsz hacc ⊢
    simp only [hlt, ↓reduceIte]
    apply Array.ext
    · rw [hsz, Array.size_ofFn]
    · intro idx h1 h2
      have hk : idx < n := by rwa [hsz] at h1
      rw [Array.getElem_ofFn, ← array_getBang_eq acc idx h1]
      exact hacc ⟨idx, hk⟩ hk
termination_by n - i

private theorem ordinaryProjBoundsLoop_sound {n m q : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (loCodes hiCodes : Fin q → NativePriceCode) (j : Nat) (hj : j ≤ q)
    (h : ordinaryProjBoundsLoop n m q (flatMat S.A) (Array.ofFn S.rhs)
      (Array.ofFn fun i => toRB (S.box i)) (flatMat V)
      (Array.ofFn fun i => toRB (rootBox i))
      (Array.ofFn loCodes) (Array.ofFn hiCodes) j = true) :
    ∀ k : Fin q, j ≤ k.val →
      let gLo := Array.ofFn fun i : Fin n => toRB (pointBounds (V k i))
      let resLo := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i)) gLo (loCodes k)
      let cLo : DiskCovering.Exact.Interval.AffineBound.Certificate n m :=
        ⟨fun r => resLo.1[r.val]!, fun i => resLo.2[i.val]!⟩
      let gHi := Array.ofFn fun i : Fin n => toRB (pointBounds (-V k i))
      let resHi := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i)) gHi (hiCodes k)
      let cHi : DiskCovering.Exact.Interval.AffineBound.Certificate n m :=
        ⟨fun r => resHi.1[r.val]!, fun i => resHi.2[i.val]!⟩
      DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (V k i)) cLo = true ∧
      DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (-V k i)) cHi = true ∧
      (rootBox k).lo ≤ DiskCovering.Exact.Interval.AffineBound.value S cLo ∧
      -(rootBox k).hi ≤ DiskCovering.Exact.Interval.AffineBound.value S cHi := by
  unfold ordinaryProjBoundsLoop at h
  by_cases hlt : j < q
  · simp only [hlt, ↓reduceIte] at h
    rw [array_ofFn_getBang (fun i => toRB (rootBox i)) ⟨j, hlt⟩,
      array_ofFn_getBang loCodes ⟨j, hlt⟩, array_ofFn_getBang hiCodes ⟨j, hlt⟩] at h
    have hgLo : ordinaryRowPointBounds n (flatMat V) (j * n) false 0 (Array.emptyWithCapacity n) =
        Array.ofFn (fun i : Fin n => toRB (pointBounds (V ⟨j, hlt⟩ i))) := by
      simpa using ordinaryRowPointBounds_spec V ⟨j, hlt⟩ false 0 (Nat.zero_le n) _ (by simp) (fun _ hk => by omega)
    have hgHi : ordinaryRowPointBounds n (flatMat V) (j * n) true 0 (Array.emptyWithCapacity n) =
        Array.ofFn (fun i : Fin n => toRB (pointBounds (-V ⟨j, hlt⟩ i))) := by
      simpa using ordinaryRowPointBounds_spec V ⟨j, hlt⟩ true 0 (Nat.zero_le n) _ (by simp) (fun _ hk => by omega)
    rw [hgLo, hgHi] at h
    set resLo := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (V ⟨j, hlt⟩ i))) (loCodes ⟨j, hlt⟩)
    set resHi := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (-V ⟨j, hlt⟩ i))) (hiCodes ⟨j, hlt⟩)
    have hszLo := affineProposeCore_size n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (V ⟨j, hlt⟩ i))) (loCodes ⟨j, hlt⟩)
    have hszHi := affineProposeCore_size n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (-V ⟨j, hlt⟩ i))) (hiCodes ⟨j, hlt⟩)
    set cLo : DiskCovering.Exact.Interval.AffineBound.Certificate n m :=
      ⟨fun r => resLo.1[r.val]!, fun i => resLo.2[i.val]!⟩
    set cHi : DiskCovering.Exact.Interval.AffineBound.Certificate n m :=
      ⟨fun r => resHi.1[r.val]!, fun i => resHi.2[i.val]!⟩
    have hpLo1 : resLo.1 = Array.ofFn cLo.price := (array_ofFn_getBang_eq resLo.1 hszLo.1).symm
    have hpLo2 : resLo.2 = Array.ofFn cLo.payment := (array_ofFn_getBang_eq resLo.2 hszLo.2).symm
    have hpHi1 : resHi.1 = Array.ofFn cHi.price := (array_ofFn_getBang_eq resHi.1 hszHi.1).symm
    have hpHi2 : resHi.2 = Array.ofFn cHi.payment := (array_ofFn_getBang_eq resHi.2 hszHi.2).symm
    by_cases hchkLo : affineBoundCheckCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
        (Array.ofFn fun i : Fin n => toRB (pointBounds (V ⟨j, hlt⟩ i))) resLo.1 resLo.2 = true
    · simp only [hchkLo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hvalLo : rle (toRB (rootBox ⟨j, hlt⟩)).lo (affineBoundValueCore n m (Array.ofFn S.rhs) resLo.1 resLo.2) = true
      · simp only [hvalLo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hchkHi : affineBoundCheckCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
            (Array.ofFn fun i : Fin n => toRB (pointBounds (-V ⟨j, hlt⟩ i))) resHi.1 resHi.2 = true
        · simp only [hchkHi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hvalHi : rle (Rat.neg (toRB (rootBox ⟨j, hlt⟩)).hi) (affineBoundValueCore n m (Array.ofFn S.rhs) resHi.1 resHi.2) = true
          · simp only [hvalHi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hrest := ordinaryProjBoundsLoop_sound S V rootBox loCodes hiCodes (j + 1) hlt h
            have hcLo_ok : DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (V ⟨j, hlt⟩ i)) cLo = true := by
              rw [← affineBoundCheckCore_eq, ← hpLo1, ← hpLo2]; exact hchkLo
            have hvLo_ok : (rootBox ⟨j, hlt⟩).lo ≤ DiskCovering.Exact.Interval.AffineBound.value S cLo := by
              rw [← affineBoundValueCore_eq, ← hpLo1, ← hpLo2]
              change rle (rootBox ⟨j, hlt⟩).lo _ = true at hvalLo
              rwa [rle_eq, decide_eq_true_eq] at hvalLo
            have hcHi_ok : DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (-V ⟨j, hlt⟩ i)) cHi = true := by
              rw [← affineBoundCheckCore_eq, ← hpHi1, ← hpHi2]; exact hchkHi
            have hvHi_ok : -(rootBox ⟨j, hlt⟩).hi ≤ DiskCovering.Exact.Interval.AffineBound.value S cHi := by
              rw [← affineBoundValueCore_eq, ← hpHi1, ← hpHi2]
              change rle (Rat.neg (rootBox ⟨j, hlt⟩).hi) _ = true at hvalHi
              rwa [rat_neg_eq, rle_eq, decide_eq_true_eq] at hvalHi
            intro k hk
            by_cases hkj : k.val = j
            · have hkeq : k = ⟨j, hlt⟩ := Fin.ext hkj
              rw [hkeq]; exact ⟨hcLo_ok, hcHi_ok, hvLo_ok, hvHi_ok⟩
            · exact hrest k (by omega)
          · simp only [hvalHi, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
        · simp only [hchkHi, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
      · simp only [hvalLo, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [hchkLo, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  · intro k hk; omega
termination_by q - j

private theorem ordinaryPhaseBoundsLoop_sound {n m e : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (loPrices hiPrices : Fin e → Fin m → ℚ) (j : Nat) (hj : j ≤ e)
    (h : ordinaryPhaseBoundsLoop n m e (flatMat S.A) (Array.ofFn S.rhs)
      (Array.ofFn fun i => toRB (S.box i)) (flatMat model.frequency)
      (Array.ofFn model.lo) (Array.ofFn model.hi)
      (Array.ofFn fun k => Array.ofFn (loPrices k))
      (Array.ofFn fun k => Array.ofFn (hiPrices k)) j = true) :
    ∀ k : Fin e, j ≤ k.val →
      let cLo : DiskCovering.Exact.Interval.AffineBound.Certificate n m := ⟨loPrices k, fun _ => 0⟩
      let cHi : DiskCovering.Exact.Interval.AffineBound.Certificate n m := ⟨hiPrices k, fun _ => 0⟩
      DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (model.frequency k i)) cLo = true ∧
      DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (-model.frequency k i)) cHi = true ∧
      model.lo k ≤ DiskCovering.Exact.Interval.AffineBound.value S cLo ∧
      -model.hi k ≤ DiskCovering.Exact.Interval.AffineBound.value S cHi := by
  unfold ordinaryPhaseBoundsLoop at h
  by_cases hlt : j < e
  · simp only [hlt, ↓reduceIte] at h
    rw [array_ofFn_getBang model.lo ⟨j, hlt⟩, array_ofFn_getBang model.hi ⟨j, hlt⟩,
      array_ofFn_getBang (fun k => Array.ofFn (loPrices k)) ⟨j, hlt⟩,
      array_ofFn_getBang (fun k => Array.ofFn (hiPrices k)) ⟨j, hlt⟩] at h
    have hgLo : ordinaryRowPointBounds n (flatMat model.frequency) (j * n) false 0 (Array.emptyWithCapacity n) =
        Array.ofFn (fun i : Fin n => toRB (pointBounds (model.frequency ⟨j, hlt⟩ i))) := by
      simpa using ordinaryRowPointBounds_spec model.frequency ⟨j, hlt⟩ false 0 (Nat.zero_le n) _ (by simp) (fun _ hk => by omega)
    have hgHi : ordinaryRowPointBounds n (flatMat model.frequency) (j * n) true 0 (Array.emptyWithCapacity n) =
        Array.ofFn (fun i : Fin n => toRB (pointBounds (-model.frequency ⟨j, hlt⟩ i))) := by
      simpa using ordinaryRowPointBounds_spec model.frequency ⟨j, hlt⟩ true 0 (Nat.zero_le n) _ (by simp) (fun _ hk => by omega)
    have hzero : Array.replicate n (0 : ℚ) = Array.ofFn (fun _ : Fin n => (0 : ℚ)) := by
      apply Array.ext <;> simp
    rw [hgLo, hgHi, hzero] at h
    split at h
    · simp at h
    · rename_i hchkLo
      split at h
      · simp at h
      · rename_i hvalLo
        split at h
        · simp at h
        · rename_i hchkHi
          split at h
          · simp at h
          · rename_i hvalHi
            have hrest := ordinaryPhaseBoundsLoop_sound S model loPrices hiPrices (j + 1) hlt h
            have hcLo_ok : DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (model.frequency ⟨j, hlt⟩ i)) ⟨loPrices ⟨j, hlt⟩, fun _ => 0⟩ = true := by
              rw [← affineBoundCheckCore_eq]; simpa using hchkLo
            have hvLo_ok : model.lo ⟨j, hlt⟩ ≤ DiskCovering.Exact.Interval.AffineBound.value S ⟨loPrices ⟨j, hlt⟩, fun _ => 0⟩ := by
              rw [← affineBoundValueCore_eq]
              have : rle (model.lo ⟨j, hlt⟩) (affineBoundValueCore n m (Array.ofFn S.rhs) (Array.ofFn (loPrices ⟨j, hlt⟩)) (Array.ofFn fun _ : Fin n => (0 : ℚ))) = true := by
                simpa using hvalLo
              rwa [rle_eq, decide_eq_true_eq] at this
            have hcHi_ok : DiskCovering.Exact.Interval.AffineBound.check S (fun i => pointBounds (-model.frequency ⟨j, hlt⟩ i)) ⟨hiPrices ⟨j, hlt⟩, fun _ => 0⟩ = true := by
              rw [← affineBoundCheckCore_eq]; simpa using hchkHi
            have hvHi_ok : -model.hi ⟨j, hlt⟩ ≤ DiskCovering.Exact.Interval.AffineBound.value S ⟨hiPrices ⟨j, hlt⟩, fun _ => 0⟩ := by
              rw [← affineBoundValueCore_eq]
              have : rle (Rat.neg (model.hi ⟨j, hlt⟩)) (affineBoundValueCore n m (Array.ofFn S.rhs) (Array.ofFn (hiPrices ⟨j, hlt⟩)) (Array.ofFn fun _ : Fin n => (0 : ℚ))) = true := by
                simpa using hvalHi
              rwa [rat_neg_eq, rle_eq, decide_eq_true_eq] at this
            intro k hk
            by_cases hkj : k.val = j
            · have hkeq : k = ⟨j, hlt⟩ := Fin.ext hkj
              rw [hkeq]; exact ⟨hcLo_ok, hcHi_ok, hvLo_ok, hvHi_ok⟩
            · exact hrest k (by omega)
  · intro k hk; omega
termination_by e - j

private theorem extend_lowerProjection_valid {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (j : Fin q) :
    let ext := DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box
    let c : DiskCovering.Exact.Interval.AffineBound.Certificate n (m + q * 2) :=
      ⟨fun k => if k.val = m + 2 * j.val then 1 else 0, fun _ => 0⟩
    DiskCovering.Exact.Interval.AffineBound.check ext (fun i => pointBounds (V j i)) c = true ∧
    (box j).lo ≤ DiskCovering.Exact.Interval.AffineBound.value ext c := by
  dsimp only
  set k0 : Fin (m + q * 2) := ⟨m + 2 * j.val, by omega⟩
  have hk0_eq : ∀ k : Fin (m + q * 2), (k.val = m + 2 * j.val) ↔ k = k0 := fun k => by
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  have hA : (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).A k0 = V j := by
    funext i
    have hk0_nat : k0 = Fin.natAdd m ⟨2 * j.val, by omega⟩ := by ext; rfl
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    rw [hk0_nat, Fin.addCases_right]
    have hev : (2 * j.val) % 2 = 0 := by omega
    have hdiv : DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex (⟨2 * j.val, by omega⟩ : Fin (q * 2)) = j := by
      ext; simp [DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex]
    simp [hev, hdiv]
  have hrhs : (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).rhs k0 = (box j).lo := by
    have hk0_nat : k0 = Fin.natAdd m ⟨2 * j.val, by omega⟩ := by ext; rfl
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    rw [hk0_nat, Fin.addCases_right]
    have hev : (2 * j.val) % 2 = 0 := by omega
    have hdiv : DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex (⟨2 * j.val, by omega⟩ : Fin (q * 2)) = j := by
      ext; simp [DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex]
    simp [hev, hdiv]
  constructor
  · unfold DiskCovering.Exact.Interval.AffineBound.check
    rw [decide_eq_true_eq]
    constructor
    · intro k; dsimp only; split_ifs <;> norm_num
    · intro i
      unfold DiskCovering.Exact.Interval.AffineBound.residual pointBounds
      dsimp only
      have hsum : (∑ k : Fin (m + q * 2), (if k.val = m + 2 * j.val then (1 : ℚ) else 0) *
          (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).A k i) = V j i := by
        simp only [hk0_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact congrFun hA i
      rw [hsum, sub_self]
      norm_num
  · unfold DiskCovering.Exact.Interval.AffineBound.value
    dsimp only
    have hsum : (∑ k : Fin (m + q * 2), (if k.val = m + 2 * j.val then (1 : ℚ) else 0) *
        (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).rhs k) = (box j).lo := by
      simp only [hk0_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hrhs
    rw [hsum]; simp

private theorem extend_upperProjection_valid {n q m : Nat}
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (V : Fin q → Fin n → ℚ) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (j : Fin q) :
    let ext := DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box
    let c : DiskCovering.Exact.Interval.AffineBound.Certificate n (m + q * 2) :=
      ⟨fun k => if k.val = m + 2 * j.val + 1 then 1 else 0, fun _ => 0⟩
    DiskCovering.Exact.Interval.AffineBound.check ext (fun i => pointBounds (-V j i)) c = true ∧
    -(box j).hi ≤ DiskCovering.Exact.Interval.AffineBound.value ext c := by
  dsimp only
  set k1 : Fin (m + q * 2) := ⟨m + 2 * j.val + 1, by omega⟩
  have hk1_eq : ∀ k : Fin (m + q * 2), (k.val = m + 2 * j.val + 1) ↔ k = k1 := fun k => by
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  have hA : (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).A k1 = fun i => -V j i := by
    funext i
    have hjlt := j.isLt
    have hk1_nat : k1 = Fin.natAdd m ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp [k1]; omega
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    rw [hk1_nat, Fin.addCases_right]
    have hdiv : DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex (⟨2 * j.val + 1, by omega⟩ : Fin (q * 2)) = j := by
      ext; dsimp [DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex]; omega
    simp [hdiv]
  have hrhs : (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).rhs k1 = -(box j).hi := by
    have hjlt := j.isLt
    have hk1_nat : k1 = Fin.natAdd m ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp [k1]; omega
    unfold DiskCovering.N27.Lower.Residual.SourceChecker.extend
    dsimp only
    rw [hk1_nat, Fin.addCases_right]
    have hdiv : DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex (⟨2 * j.val + 1, by omega⟩ : Fin (q * 2)) = j := by
      ext; dsimp [DiskCovering.N27.Lower.Residual.SourceChecker.projectionIndex]; omega
    simp [hdiv]
  constructor
  · unfold DiskCovering.Exact.Interval.AffineBound.check
    rw [decide_eq_true_eq]
    constructor
    · intro k; dsimp only; split_ifs <;> norm_num
    · intro i
      unfold DiskCovering.Exact.Interval.AffineBound.residual pointBounds
      dsimp only
      have hsum : (∑ k : Fin (m + q * 2), (if k.val = m + 2 * j.val + 1 then (1 : ℚ) else 0) *
          (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).A k i) = -V j i := by
        simp only [hk1_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact congrFun hA i
      rw [hsum, sub_self]
      norm_num
  · unfold DiskCovering.Exact.Interval.AffineBound.value
    dsimp only
    have hsum : (∑ k : Fin (m + q * 2), (if k.val = m + 2 * j.val + 1 then (1 : ℚ) else 0) *
        (DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box).rhs k) = -(box j).hi := by
      simp only [hk1_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hrhs
    rw [hsum]; simp

private theorem ordinaryAddGradPair_spec {n e : Nat}
    (freq : Fin e → Fin n → ℚ) (j : Fin e) (piSin : Bounds) (w4 : ℚ)
    (i : Nat) (hi : i ≤ n) (grad grad0 : Array RBounds)
    (hsz : grad.size = n) (hsz0 : grad0.size = n)
    (hgrad : ∀ a : Fin n, grad[a.val]! =
      if a.val < i then toRB (addBounds ⟨(grad0[a.val]!).lo, (grad0[a.val]!).hi⟩ (scaleBounds piSin (w4 * freq j a)))
      else grad0[a.val]!) :
    let res := ordinaryAddGradPair n (toRB piSin) w4 (flatMat freq) (j.val * n) i grad
    res.size = n ∧
    ∀ a : Fin n, res[a.val]! =
      toRB (addBounds ⟨(grad0[a.val]!).lo, (grad0[a.val]!).hi⟩ (scaleBounds piSin (w4 * freq j a))) := by
  unfold ordinaryAddGradPair
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get freq j ⟨i, hlt⟩]
    have hstep :
        let grad' := if (freq j ⟨i, hlt⟩ == 0) = true then grad
          else grad.set! i (rbAdd grad[i]! (rbScale (toRB piSin) (Rat.mul w4 (freq j ⟨i, hlt⟩))))
        grad'.size = n ∧ ∀ a : Fin n, grad'[a.val]! =
          if a.val < i + 1 then toRB (addBounds ⟨(grad0[a.val]!).lo, (grad0[a.val]!).hi⟩ (scaleBounds piSin (w4 * freq j a)))
          else grad0[a.val]! := by
      dsimp only
      by_cases hz : freq j ⟨i, hlt⟩ = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte]
        refine ⟨hsz, fun a => ?_⟩
        rw [hgrad a]
        by_cases hai : a.val = i
        · have haeq : a = ⟨i, hlt⟩ := Fin.ext hai
          rw [hai]
          simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
          rw [haeq, hz, mul_zero]
          simp [scaleBounds, mulBounds, pointBounds, addBounds, toRB]
        · have hiff : a.val < i ↔ a.val < i + 1 := by omega
          simp only [hiff]
      · simp only [hz, beq_iff_eq, ↓reduceIte]
        refine ⟨by rw [array_size_set!, hsz], fun a => ?_⟩
        rw [array_getBang_set! grad i a.val _ (by rw [hsz]; exact hlt) (by rw [hsz]; exact a.isLt)]
        by_cases hai : i = a.val
        · have hprev' : grad[a.val]! = grad0[a.val]! := by
            rw [hgrad a]; simp [← hai]
          simp only [hai, ↓reduceIte, Nat.lt_succ_self]
          rw [hprev', rat_mul_eq]
          have hrbg : grad0[a.val]! = toRB ⟨(grad0[a.val]!).lo, (grad0[a.val]!).hi⟩ := rfl
          rw [hrbg, rbScale_eq, rbAdd_eq]; rfl
        · simp only [hai, ↓reduceIte]
          have hiff : a.val < i ↔ a.val < i + 1 := by omega
          rw [hgrad a]; simp only [hiff]
    exact ordinaryAddGradPair_spec freq j piSin w4 (i + 1) hlt _ grad0 hstep.1 hsz0 hstep.2
  · have hin : i = n := by omega
    subst i
    simp only [hlt, ↓reduceIte]
    exact ⟨hsz, fun a => by simpa [a.isLt] using hgrad a⟩
termination_by n - i

private theorem ordinaryLeafCosLoop_sound {n e : Nat}
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (pt : Array ℚ) (j : Nat) (hj : j ≤ e)
    (energyLo : ℚ) (grad : Array RBounds) (hsz : grad.size = n)
    (resE : ℚ) (resG : Array RBounds)
    (ptFn : Fin n → ℚ) (hpt : ∀ i : Fin n, ptFn i = pt[i.val]!)
    (cosFn sinFn : Fin e → Bounds)
    (hcos : ∀ k : Fin e, cosFn k =
      let rb := cosTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency k) ptFn)
      ⟨rb.lo, rb.hi⟩)
    (hsin : ∀ k : Fin e, sinFn k =
      let rb := sinTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency k) ptFn)
      ⟨rb.lo, rb.hi⟩)
    (hE : energyLo = ∑ k ∈ Finset.range j, if hk : k < e then
      (scaleBounds (subBounds (pointBounds 1) (cosFn ⟨k, hk⟩)) (2 * model.weight ⟨k, hk⟩)).lo else 0)
    (hG : ∀ i : Fin n, grad[i.val]! = toRB
      ⟨∑ k ∈ Finset.range j, if hk : k < e then
          (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨k, hk⟩))
            (4 * model.weight ⟨k, hk⟩ * model.frequency ⟨k, hk⟩ i)).lo else 0,
       ∑ k ∈ Finset.range j, if hk : k < e then
          (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨k, hk⟩))
            (4 * model.weight ⟨k, hk⟩ * model.frequency ⟨k, hk⟩ i)).hi else 0⟩)
    (h : ordinaryLeafCosLoop n e (flatMat model.frequency) (Array.ofFn model.weight)
      (Array.ofFn model.lo) (Array.ofFn model.hi) pt j energyLo grad = some (resE, resG)) :
    (∀ k : Fin e, j ≤ k.val →
      let ph := DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency k) ptFn
      model.lo k ≤ ph ∧ ph ≤ model.hi k ∧
      DiskCovering.Exact.Interval.RationalTrig.checkCosTurn ph (cosFn k).lo (cosFn k).hi = true ∧
      DiskCovering.Exact.Interval.RationalTrig.checkSinTurn ph (sinFn k).lo (sinFn k).hi = true) ∧
    resE = (DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.energyAtBounds
      { model with point := ptFn, cosine := cosFn, sine := sinFn }).lo ∧
    resG = Array.ofFn (fun i : Fin n => toRB (DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.gradientBounds
      { model with point := ptFn, cosine := cosFn, sine := sinFn } i)) := by
  unfold ordinaryLeafCosLoop at h
  by_cases hlt : j < e
  · simp only [hlt, ↓reduceIte] at h
    have hph : ordinaryDot n (flatMat model.frequency) (j * n) pt 0 0 =
        DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn := by
      rw [ordinaryDot_spec model.frequency ⟨j, hlt⟩ pt 0 (Nat.zero_le n) 0 (by simp)]
      unfold DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ
      congr 1; funext i; rw [hpt i]
    rw [hph, array_ofFn_getBang model.lo ⟨j, hlt⟩, array_ofFn_getBang model.hi ⟨j, hlt⟩] at h
    split at h
    · simp at h
    · rename_i hbox
      split at h
      · simp at h
      · rename_i htrig
        rw [array_ofFn_getBang model.weight ⟨j, hlt⟩] at h
        have hbox' : model.lo ⟨j, hlt⟩ ≤ DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn ∧
            DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn ≤ model.hi ⟨j, hlt⟩ := by
          have : (rle (model.lo ⟨j, hlt⟩) (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn) &&
            rle (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn) (model.hi ⟨j, hlt⟩)) = true := by
            simpa using hbox
          rwa [Bool.and_eq_true, rle_eq, rle_eq, decide_eq_true_eq, decide_eq_true_eq] at this
        have htrig' : DiskCovering.Exact.Interval.RationalTrig.checkCosTurn
              (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn)
              (cosFn ⟨j, hlt⟩).lo (cosFn ⟨j, hlt⟩).hi = true ∧
            DiskCovering.Exact.Interval.RationalTrig.checkSinTurn
              (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn)
              (sinFn ⟨j, hlt⟩).lo (sinFn ⟨j, hlt⟩).hi = true := by
          set phj := DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn
          have : (checkCosTurn phj (cosTurnBound18Native phj).lo (cosTurnBound18Native phj).hi &&
            checkSinTurn phj (sinTurnBound18Native phj).lo (sinTurnBound18Native phj).hi) = true := by
            simpa [phj] using htrig
          rw [Bool.and_eq_true, checkCosTurn_eq, checkSinTurn_eq] at this
          rw [hcos ⟨j, hlt⟩, hsin ⟨j, hlt⟩]; exact this
        have hcosRB : cosTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn) =
            toRB (cosFn ⟨j, hlt⟩) := by rw [hcos ⟨j, hlt⟩]; rfl
        have hsinRB : sinTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn) =
            toRB (sinFn ⟨j, hlt⟩) := by rw [hsin ⟨j, hlt⟩]; rfl
        have hpiSin : rbMul piBoundsNative (sinTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn)) =
            toRB (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨j, hlt⟩)) := by
          rw [piBoundsNative_eq, hsinRB, rbMul_eq]
        have hE' : Rat.add energyLo (rbScale (rbSub (rbPoint 1) (cosTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn)))
              (Rat.mul (rnat 2) (model.weight ⟨j, hlt⟩))).lo =
            ∑ k ∈ Finset.range (j + 1), if hk : k < e then
              (scaleBounds (subBounds (pointBounds 1) (cosFn ⟨k, hk⟩)) (2 * model.weight ⟨k, hk⟩)).lo else 0 := by
          rw [Finset.sum_range_succ, dite_eq_left hlt, ← hE, hcosRB, rbPoint_eq, rbSub_eq, rnat_eq, rat_mul_eq, rbScale_eq]
          rfl
        have hgradStep := ordinaryAddGradPair_spec model.frequency ⟨j, hlt⟩
          (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨j, hlt⟩))
          (4 * model.weight ⟨j, hlt⟩) 0 (Nat.zero_le n) grad grad hsz hsz (fun a => by simp)
        rw [← hpiSin] at hgradStep
        have hw4 : Rat.mul (rnat 4) (model.weight ⟨j, hlt⟩) = 4 * model.weight ⟨j, hlt⟩ := by
          rw [rnat_eq, rat_mul_eq]; norm_num
        rw [hw4] at h
        have hG' : ∀ i : Fin n,
            (ordinaryAddGradPair n (rbMul piBoundsNative (sinTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency ⟨j, hlt⟩) ptFn)))
              (4 * model.weight ⟨j, hlt⟩) (flatMat model.frequency) (j * n) 0 grad)[i.val]! =
            toRB ⟨∑ k ∈ Finset.range (j + 1), if hk : k < e then
                (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨k, hk⟩))
                  (4 * model.weight ⟨k, hk⟩ * model.frequency ⟨k, hk⟩ i)).lo else 0,
              ∑ k ∈ Finset.range (j + 1), if hk : k < e then
                (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn ⟨k, hk⟩))
                  (4 * model.weight ⟨k, hk⟩ * model.frequency ⟨k, hk⟩ i)).hi else 0⟩ := by
          intro i
          rw [hgradStep.2 i, hG i]
          simp only [Finset.sum_range_succ, dite_eq_left hlt, addBounds, toRB]
        have hrec := ordinaryLeafCosLoop_sound model pt (j + 1) hlt _ _ hgradStep.1 resE resG
          ptFn hpt cosFn sinFn hcos hsin hE' hG' h
        refine ⟨?_, hrec.2.1, hrec.2.2⟩
        intro k hk
        by_cases hkj : k.val = j
        · have hkeq : k = ⟨j, hlt⟩ := Fin.ext hkj
          rw [hkeq]; exact ⟨hbox'.1, hbox'.2, htrig'.1, htrig'.2⟩
        · exact hrec.1 k (by omega)
  · have hje : j = e := by omega
    subst j
    simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨fun k hk => by omega, ?_, ?_⟩
    · rw [hE, sum_range_dite (fun k : Fin e => (scaleBounds (subBounds (pointBounds 1) (cosFn k)) (2 * model.weight k)).lo)]
      rfl
    · apply Array.ext
      · rw [hsz, Array.size_ofFn]
      · intro idx h1 h2
        have hk : idx < n := by rwa [hsz] at h1
        rw [Array.getElem_ofFn, ← array_getBang_eq grad idx h1, hG ⟨idx, hk⟩]
        simp only [DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.gradientBounds,
          DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds, toRB]
        congr 1
        · exact sum_range_dite (fun k : Fin e =>
            (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn k))
              (4 * model.weight k * model.frequency k ⟨idx, hk⟩)).lo)
        · exact sum_range_dite (fun k : Fin e =>
            (scaleBounds (mulBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds (sinFn k))
              (4 * model.weight k * model.frequency k ⟨idx, hk⟩)).hi)
termination_by e - j

private theorem ordinaryAddShiftRow_spec {n q : Nat} (V : Fin q → Fin n → ℚ) (j : Fin q)
    (coef : ℚ) (i : Nat) (hi : i ≤ n) (shift shift0 : Array ℚ)
    (hsz : shift.size = n) (hsz0 : shift0.size = n)
    (hshift : ∀ a : Fin n, shift[a.val]! = shift0[a.val]! + if a.val < i then coef * V j a else 0) :
    let res := ordinaryAddShiftRow n coef (flatMat V) (j.val * n) i shift
    res.size = n ∧ ∀ a : Fin n, res[a.val]! = shift0[a.val]! + coef * V j a := by
  unfold ordinaryAddShiftRow
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [flatMat_get V j ⟨i, hlt⟩]
    have hstep :
        let shift' := if (V j ⟨i, hlt⟩ == 0) = true then shift
          else shift.set! i (Rat.add shift[i]! (Rat.mul coef (V j ⟨i, hlt⟩)))
        shift'.size = n ∧ ∀ a : Fin n, shift'[a.val]! = shift0[a.val]! + if a.val < i + 1 then coef * V j a else 0 := by
      dsimp only
      by_cases hz : V j ⟨i, hlt⟩ = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte]
        refine ⟨hsz, fun a => ?_⟩
        rw [hshift a]
        by_cases hai : a.val = i
        · have haeq : a = ⟨i, hlt⟩ := Fin.ext hai
          rw [hai]
          simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
          rw [haeq, hz]; simp
        · have hiff : a.val < i ↔ a.val < i + 1 := by omega
          simp only [hiff]
      · simp only [hz, beq_iff_eq, ↓reduceIte]
        refine ⟨by rw [array_size_set!, hsz], fun a => ?_⟩
        rw [array_getBang_set! shift i a.val _ (by rw [hsz]; exact hlt) (by rw [hsz]; exact a.isLt)]
        by_cases hai : i = a.val
        · have hprev' : shift[a.val]! = shift0[a.val]! := by
            rw [hshift a]; simp [← hai]
          simp only [hai, ↓reduceIte, Nat.lt_succ_self]
          rw [hprev']; rfl
        · simp only [hai, ↓reduceIte]
          have hiff : a.val < i ↔ a.val < i + 1 := by omega
          rw [hshift a]; simp only [hiff]
    exact ordinaryAddShiftRow_spec V j coef (i + 1) hlt _ shift0 hstep.1 hsz0 hstep.2
  · have hin : i = n := by omega
    subst i
    simp only [hlt, ↓reduceIte]
    exact ⟨hsz, fun a => by simpa [a.isLt] using hshift a⟩
termination_by n - i

private theorem ordinaryLeafCorrLoop_sound {n q : Nat}
    (V : Fin q → Fin n → ℚ) (beta : Fin q → ℚ)
    (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (pt : Array ℚ) (ptFn : Fin n → ℚ) (hpt : ∀ i : Fin n, ptFn i = pt[i.val]!)
    (j : Nat) (hj : j ≤ q) (ptVal pen : ℚ) (shift : Array ℚ) (hsz : shift.size = n)
    (resPtVal resPen : ℚ) (resShift : Array ℚ)
    (hPV : ptVal = ∑ k ∈ Finset.range j, if hk : k < q then
      beta ⟨k, hk⟩ / 2 * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨k, hk⟩) ptFn -
        ((box ⟨k, hk⟩).lo + (box ⟨k, hk⟩).hi) / 2) ^ 2 else 0)
    (hPen : pen = ∑ k ∈ Finset.range j, if hk : k < q then
      beta ⟨k, hk⟩ * ((box ⟨k, hk⟩).hi - (box ⟨k, hk⟩).lo) ^ 2 / 8 else 0)
    (hSh : ∀ i : Fin n, shift[i.val]! = ∑ k ∈ Finset.range j, if hk : k < q then
      beta ⟨k, hk⟩ * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨k, hk⟩) ptFn -
        ((box ⟨k, hk⟩).lo + (box ⟨k, hk⟩).hi) / 2) * V ⟨k, hk⟩ i else 0)
    (h : ordinaryLeafCorrLoop n q (flatMat V) (Array.ofFn beta) pt
      (Array.ofFn fun k => toRB (box k)) j ptVal pen shift = some (resPtVal, resPen, resShift)) :
    let corr : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q :=
      ⟨V, beta, fun k => (box k).lo, fun k => (box k).hi⟩
    (∀ k : Fin q, j ≤ k.val → (box k).lo ≤ (box k).hi) ∧
    resPtVal = corr.pointValue ptFn ∧
    resPen = corr.penalty ∧
    resShift.size = n ∧
    (∀ i : Fin n, resShift[i.val]! = corr.shift ptFn i) := by
  unfold ordinaryLeafCorrLoop at h
  by_cases hlt : j < q
  · simp only [hlt, ↓reduceIte] at h
    rw [array_ofFn_getBang (fun k => toRB (box k)) ⟨j, hlt⟩] at h
    by_cases hle : rle (toRB (box ⟨j, hlt⟩)).lo (toRB (box ⟨j, hlt⟩)).hi = true
    · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hle' : (box ⟨j, hlt⟩).lo ≤ (box ⟨j, hlt⟩).hi := by
        change rle (box ⟨j, hlt⟩).lo (box ⟨j, hlt⟩).hi = true at hle
        rwa [rle_eq, decide_eq_true_eq] at hle
      rw [array_ofFn_getBang beta ⟨j, hlt⟩] at h
      have hdot : ordinaryDot n (flatMat V) (j * n) pt 0 0 =
          DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨j, hlt⟩) ptFn := by
        rw [ordinaryDot_spec V ⟨j, hlt⟩ pt 0 (Nat.zero_le n) 0 (by simp)]
        unfold DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ
        congr 1; funext i; rw [hpt i]
      rw [hdot] at h
      set mid := ((box ⟨j, hlt⟩).lo + (box ⟨j, hlt⟩).hi) / 2
      set diff := DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨j, hlt⟩) ptFn - mid
      have hmid_eq : Rat.div (Rat.add (toRB (box ⟨j, hlt⟩)).lo (toRB (box ⟨j, hlt⟩)).hi) (rnat 2) = mid := by
        simp [mid, toRB, rnat_eq, rat_add_eq, rat_div_eq]
      have hdiff_eq : Rat.sub (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨j, hlt⟩) ptFn) mid = diff := rfl
      simp only [hmid_eq, hdiff_eq] at h
      have hPV' : Rat.add ptVal (Rat.mul (Rat.div (beta ⟨j, hlt⟩) (rnat 2)) (rpow diff 2)) =
          ∑ k ∈ Finset.range (j + 1), if hk : k < q then
            beta ⟨k, hk⟩ / 2 * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨k, hk⟩) ptFn -
              ((box ⟨k, hk⟩).lo + (box ⟨k, hk⟩).hi) / 2) ^ 2 else 0 := by
        rw [Finset.sum_range_succ, dite_eq_left hlt, ← hPV]
        simp [rnat_eq, rpow_eq, rat_add_eq, rat_mul_eq, rat_div_eq, diff, mid]
      have hPen' : Rat.add pen (Rat.div (Rat.mul (beta ⟨j, hlt⟩) (rpow (Rat.sub (box ⟨j, hlt⟩).hi (box ⟨j, hlt⟩).lo) 2)) (rnat 8)) =
          ∑ k ∈ Finset.range (j + 1), if hk : k < q then
            beta ⟨k, hk⟩ * ((box ⟨k, hk⟩).hi - (box ⟨k, hk⟩).lo) ^ 2 / 8 else 0 := by
        rw [Finset.sum_range_succ, dite_eq_left hlt, ← hPen]
        simp [rnat_eq, rpow_eq, rat_add_eq, rat_mul_eq, rat_div_eq, rat_sub_eq]
      have hShStep :
          let sh' := if (Rat.mul (beta ⟨j, hlt⟩) diff == 0) = true then shift
            else ordinaryAddShiftRow n (Rat.mul (beta ⟨j, hlt⟩) diff) (flatMat V) (j * n) 0 shift
          sh'.size = n ∧ ∀ i : Fin n, sh'[i.val]! = ∑ k ∈ Finset.range (j + 1), if hk : k < q then
            beta ⟨k, hk⟩ * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V ⟨k, hk⟩) ptFn -
              ((box ⟨k, hk⟩).lo + (box ⟨k, hk⟩).hi) / 2) * V ⟨k, hk⟩ i else 0 := by
        dsimp only
        by_cases hcz : beta ⟨j, hlt⟩ * diff = 0
        · have hcz' : Rat.mul (beta ⟨j, hlt⟩) diff = 0 := hcz
          simp only [hcz', beq_self_eq_true, ↓reduceIte]
          refine ⟨hsz, fun i => ?_⟩
          rw [Finset.sum_range_succ, dite_eq_left hlt, ← hSh i]
          change shift[i.val]! = shift[i.val]! + (beta ⟨j, hlt⟩ * diff) * V ⟨j, hlt⟩ i
          rw [hcz]; ring
        · have hcz' : (Rat.mul (beta ⟨j, hlt⟩) diff == 0) = false := by
            rw [beq_eq_false_iff_ne]; exact hcz
          simp only [hcz', Bool.false_eq_true, ↓reduceIte]
          have hadd := ordinaryAddShiftRow_spec V ⟨j, hlt⟩ (beta ⟨j, hlt⟩ * diff) 0 (Nat.zero_le n)
            shift shift hsz hsz (fun a => by simp)
          refine ⟨hadd.1, fun i => ?_⟩
          rw [Finset.sum_range_succ, dite_eq_left hlt, ← hSh i]
          exact hadd.2 i
      have hrec := ordinaryLeafCorrLoop_sound V beta box pt ptFn hpt (j + 1) hlt _ _ _ hShStep.1
        resPtVal resPen resShift hPV' hPen' hShStep.2 h
      refine ⟨?_, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
      intro k hk
      by_cases hkj : k.val = j
      · have hkeq : k = ⟨j, hlt⟩ := Fin.ext hkj; rw [hkeq]; exact hle'
      · exact hrec.1 k (by omega)
    · simp [hle] at h
  · have hjq : j = q := by omega
    subst j
    simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨fun k hk => by omega, ?_, ?_, hsz, ?_⟩
    · rw [hPV, sum_range_dite (fun k : Fin q =>
        beta k / 2 * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V k) ptFn -
          ((box k).lo + (box k).hi) / 2) ^ 2)]
      rfl
    · rw [hPen, sum_range_dite (fun k : Fin q => beta k * ((box k).hi - (box k).lo) ^ 2 / 8)]
      rfl
    · intro i
      rw [hSh i, sum_range_dite (fun k : Fin q =>
        beta k * (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (V k) ptFn -
          ((box k).lo + (box k).hi) / 2) * V k i)]
      rfl
termination_by q - j

private theorem ordinaryCombineGrad_spec {n : Nat}
    (gBase : Fin n → Bounds) (sh : Fin n → ℚ) (shArr : Array ℚ)
    (hsh : ∀ i : Fin n, shArr[i.val]! = sh i)
    (i : Nat) (hi : i ≤ n) (acc : Array RBounds) (hsz : acc.size = i)
    (hacc : ∀ k : Fin n, k.val < i → acc[k.val]! = toRB (addBounds (gBase k) (pointBounds (sh k)))) :
    ordinaryCombineGrad n (Array.ofFn fun k => toRB (gBase k)) shArr i acc =
      Array.ofFn fun k : Fin n => toRB (addBounds (gBase k) (pointBounds (sh k))) := by
  unfold ordinaryCombineGrad
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang (fun k => toRB (gBase k)) ⟨i, hlt⟩, hsh ⟨i, hlt⟩, rbPoint_eq, rbAdd_eq]
    apply ordinaryCombineGrad_spec gBase sh shArr hsh (i + 1) hlt _ (by rw [Array.size_push, hsz])
    intro k hk
    by_cases hki : k.val = i
    · have hkeq : k = ⟨i, hlt⟩ := Fin.ext hki
      set elem := toRB (addBounds (gBase ⟨i, hlt⟩) (pointBounds (sh ⟨i, hlt⟩)))
      rw [hkeq, array_getBang_eq (acc.push elem) i (by rw [Array.size_push, hsz]; exact Nat.lt_succ_self i)]
      have hpos : (acc.push elem)[i]'(by rw [Array.size_push, hsz]; exact Nat.lt_succ_self i) =
          (acc.push elem)[acc.size]'(by rw [Array.size_push]; exact Nat.lt_succ_self _) := by
        congr 1; exact hsz.symm
      rw [hpos, Array.getElem_push_eq]
    · rw [array_getBang_eq _ k.val (by rw [Array.size_push, hsz]; omega),
        Array.getElem_push_lt (by rw [hsz]; omega),
        ← array_getBang_eq acc k.val (by rw [hsz]; omega)]
      exact hacc k (by omega)
  · have hin : i = n := by omega
    rw [hin] at hlt hsz hacc ⊢
    simp only [hlt, ↓reduceIte]
    apply Array.ext
    · rw [hsz, Array.size_ofFn]
    · intro idx h1 h2
      have hk : idx < n := by rwa [hsz] at h1
      rw [Array.getElem_ofFn, ← array_getBang_eq acc idx h1]
      exact hacc ⟨idx, hk⟩ hk
termination_by n - i

private theorem ordinaryGradPtHi_spec {n : Nat}
    (corrGrad : Fin n → Bounds) (pt : Array ℚ) (ptFn : Fin n → ℚ)
    (hpt : ∀ i : Fin n, ptFn i = pt[i.val]!)
    (i : Nat) (hi : i ≤ n) (acc : ℚ)
    (hacc : acc = ∑ k ∈ Finset.range i, if hk : k < n then (scaleBounds (corrGrad ⟨k, hk⟩) (ptFn ⟨k, hk⟩)).hi else 0) :
    ordinaryGradPtHi n (Array.ofFn fun k => toRB (corrGrad k)) pt i acc =
      (DiskCovering.N27.Lower.Residual.PhaseLeaf.sumBounds fun k : Fin n => scaleBounds (corrGrad k) (ptFn k)).hi := by
  unfold ordinaryGradPtHi
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte]
    rw [array_ofFn_getBang (fun k => toRB (corrGrad k)) ⟨i, hlt⟩, ← hpt ⟨i, hlt⟩, rbScale_eq]
    have hacc' : Rat.add acc (toRB (scaleBounds (corrGrad ⟨i, hlt⟩) (ptFn ⟨i, hlt⟩))).hi =
        ∑ k ∈ Finset.range (i + 1), if hk : k < n then (scaleBounds (corrGrad ⟨k, hk⟩) (ptFn ⟨k, hk⟩)).hi else 0 := by
      rw [Finset.sum_range_succ, dite_eq_left hlt, ← hacc]; rfl
    exact ordinaryGradPtHi_spec corrGrad pt ptFn hpt (i + 1) hlt _ hacc'
  · have hin : i = n := by omega
    subst i
    simp only [hlt, ↓reduceIte]
    rw [hacc, sum_range_dite (fun k : Fin n => (scaleBounds (corrGrad k) (ptFn k)).hi)]
    rfl
termination_by n - i

private theorem box_update_arr_eq {q : Nat} (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (coord : Fin q) (b : Bounds) :
    (Array.ofFn fun i : Fin q => toRB (box i)).set! coord.val (toRB b) =
      Array.ofFn fun i : Fin q => toRB (Function.update box coord b i) := by
  apply Array.ext
  · simp
  · intro idx h1 h2
    have hk : idx < q := by simpa using h2
    rw [Array.getElem_ofFn, ← array_getBang_eq _ idx h1,
      array_getBang_set! _ coord.val idx _ (by simp) (by simp [hk])]
    by_cases heq : coord.val = idx
    · have hfin : (⟨idx, hk⟩ : Fin q) = coord := Fin.ext heq.symm
      simp [heq, hfin]
    · have hne : (⟨idx, hk⟩ : Fin q) ≠ coord := fun h => heq (congrArg Fin.val h).symm
      rw [ite_eq_right heq, array_ofFn_getBang (fun i => toRB (box i)) ⟨idx, hk⟩, Function.update_of_ne hne]

private theorem ordinaryTreeCheckCore_sound {n e q rank m : Nat}
    (target : ℚ) (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (V : Fin q → Fin n → ℚ) (beta : Fin q → ℚ)
    (gram : DiskCovering.Energy.Graph.GramDomination.Certificate n rank)
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (pLo pHi : Fin q → DiskCovering.Exact.Interval.AffineBound.Certificate n m)
    (phLo phHi : Fin e → DiskCovering.Exact.Interval.AffineBound.Certificate n m)
    (rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (hStatic : ∀ k : Fin e, 0 ≤ model.weight k ∧ model.hessianWeight k ≤ (model.hessianBound k).lo ∧
      DiskCovering.Energy.Analytic.CosineCurvature.check (model.lo k) (model.hi k) (model.curvature k) = true)
    (hBeta : ∀ k : Fin q, 0 ≤ beta k)
    (hGram : ∀ corr : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q,
      corr.vector = V → corr.beta = beta →
      ∀ cd : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e,
      cd.frequency = model.frequency → cd.hessianWeight = model.hessianWeight →
      DiskCovering.Energy.Graph.GramDomination.check (cd.correctedMatrix corr) gram = true)
    (nt : NativeTree) (box : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (h : ordinaryTreeCheckCore n e q m target (flatMat model.frequency) (Array.ofFn model.weight)
      (Array.ofFn model.lo) (Array.ofFn model.hi) (flatMat V) (Array.ofFn beta)
      (Array.ofFn S.rhs) (ordinaryBuildExtA n q (flatMat S.A) (flatMat V))
      (Array.ofFn fun i => toRB (S.box i)) (Array.ofFn fun i => toRB (box i)) nt = true) :
    ∃ tree : DiskCovering.N27.Lower.Residual.ProjectionCover.Tree q
      (DiskCovering.N27.Lower.Residual.SourceChecker.Evidence n e q rank m),
      let src : DiskCovering.N27.Lower.Residual.SourceChecker.Source n e q rank m :=
        ⟨model, V, rootBox, S, pLo, pHi, phLo, phHi, tree⟩
      tree.check () (fun _ => ()) (src.leafCheck target) box = true := by
  induction nt generalizing box with
  | empty code =>
    unfold ordinaryTreeCheckCore ordinaryEmptyLeafCheckCore at h
    rw [ordinaryBuildExtA_eq S V box, ordinaryBuildExtRhs_eq S V box] at h
    have hzero : Array.replicate n (rbPoint 0) =
        Array.ofFn (fun _ : Fin n => toRB (pointBounds (0 : ℚ))) := by
      apply Array.ext <;> simp [rbPoint_eq]
    rw [hzero] at h
    set ext := DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box
    set res := affineProposeCore n (m + q * 2) (flatMat ext.A)
      (Array.ofFn fun i => toRB (ext.box i))
      (Array.ofFn fun _ : Fin n => toRB (pointBounds (0 : ℚ))) code
    have hsz := affineProposeCore_size n (m + q * 2) (flatMat ext.A)
      (Array.ofFn fun i => toRB (ext.box i))
      (Array.ofFn fun _ : Fin n => toRB (pointBounds (0 : ℚ))) code
    set dual : DiskCovering.Exact.Interval.AffineBound.Certificate n (m + q * 2) :=
      ⟨fun k => res.1[k.val]!, fun i => res.2[i.val]!⟩
    have hp1 : res.1 = Array.ofFn dual.price := (array_ofFn_getBang_eq res.1 hsz.1).symm
    have hp2 : res.2 = Array.ofFn dual.payment := (array_ofFn_getBang_eq res.2 hsz.2).symm
    have hboxEq : (Array.ofFn fun i => toRB (S.box i)) = (Array.ofFn fun i => toRB (ext.box i)) := rfl
    rw [hboxEq] at h
    have hand := Bool.and_eq_true_iff.mp h
    have hchk : DiskCovering.Exact.Interval.AffineBound.check ext (fun _ => pointBounds 0) dual = true := by
      rw [← affineBoundCheckCore_eq, ← hp1, ← hp2]; exact hand.1
    have hval : 0 < DiskCovering.Exact.Interval.AffineBound.value ext dual := by
      rw [← affineBoundValueCore_eq, ← hp1, ← hp2]
      have hv := hand.2; rwa [rlt_eq, decide_eq_true_eq] at hv
    refine ⟨.leaf (.empty dual), ?_⟩
    simp [DiskCovering.N27.Lower.Residual.ProjectionCover.Tree.check,
      DiskCovering.N27.Lower.Residual.SourceChecker.Source.leafCheck, ext, hchk, hval]
  | tangent pt code =>
    unfold ordinaryTreeCheckCore ordinaryTangentLeafCheckCore at h
    set ptFn : Fin n → ℚ := fun i => pt[i.val]!
    set cosFn : Fin e → Bounds := fun k =>
      let rb := cosTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency k) ptFn)
      ⟨rb.lo, rb.hi⟩
    set sinFn : Fin e → Bounds := fun k =>
      let rb := sinTurnBound18Native (DiskCovering.N27.Lower.Residual.PhaseLeaf.dotQ (model.frequency k) ptFn)
      ⟨rb.lo, rb.hi⟩
    cases hcosLoop : ordinaryLeafCosLoop n e (flatMat model.frequency) (Array.ofFn model.weight)
        (Array.ofFn model.lo) (Array.ofFn model.hi) pt 0 0 (Array.replicate n (rbPoint 0)) with
    | none => simp [hcosLoop] at h
    | some cosRes =>
      rcases cosRes with ⟨energyLo, gradBase⟩
      rw [hcosLoop] at h; dsimp only at h
      have hcosSpec := ordinaryLeafCosLoop_sound model pt 0 (Nat.zero_le e) 0
        (Array.replicate n (rbPoint 0)) (Array.size_replicate ..) energyLo gradBase
        ptFn (fun _ => rfl) cosFn sinFn (fun _ => rfl) (fun _ => rfl)
        (by simp)
        (fun i => by
          rw [array_getBang_eq _ i.val (by rw [Array.size_replicate]; exact i.isLt), Array.getElem_replicate]
          simp [rbPoint, toRB])
        hcosLoop
      cases hcorrLoop : ordinaryLeafCorrLoop n q (flatMat V) (Array.ofFn beta) pt
          (Array.ofFn fun i => toRB (box i)) 0 0 0 (Array.replicate n 0) with
      | none => simp [hcorrLoop] at h
      | some corrRes =>
        rcases corrRes with ⟨ptVal, pen, shift⟩
        rw [hcorrLoop] at h; dsimp only at h
        have hcorrSpec := ordinaryLeafCorrLoop_sound V beta box pt ptFn (fun _ => rfl)
          0 (Nat.zero_le q) 0 0 (Array.replicate n 0) (Array.size_replicate ..)
          ptVal pen shift (by simp) (by simp)
          (fun i => by
            rw [array_getBang_eq _ i.val (by rw [Array.size_replicate]; exact i.isLt), Array.getElem_replicate]
            simp)
          hcorrLoop
        set cd : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e :=
          { model with point := ptFn, cosine := cosFn, sine := sinFn }
        set corr : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q :=
          ⟨V, beta, fun k => (box k).lo, fun k => (box k).hi⟩
        set ext := DiskCovering.N27.Lower.Residual.SourceChecker.extend S V box
        have hcomb : ordinaryCombineGrad n gradBase shift 0 (Array.emptyWithCapacity n) =
            Array.ofFn (fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) := by
          rw [hcosSpec.2.2]
          exact ordinaryCombineGrad_spec cd.gradientBounds (corr.shift ptFn) shift hcorrSpec.2.2.2.2
            0 (Nat.zero_le n) _ (by simp) (fun _ hk => by omega)
        rw [hcomb, ordinaryBuildExtA_eq S V box, ordinaryBuildExtRhs_eq S V box] at h
        have hboxEq : (Array.ofFn fun i => toRB (S.box i)) = (Array.ofFn fun i => toRB (ext.box i)) := rfl
        rw [hboxEq] at h
        set res := affineProposeCore n (m + q * 2) (flatMat ext.A)
          (Array.ofFn fun i => toRB (ext.box i))
          (Array.ofFn fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) code
        have hsz := affineProposeCore_size n (m + q * 2) (flatMat ext.A)
          (Array.ofFn fun i => toRB (ext.box i))
          (Array.ofFn fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) code
        set dual : DiskCovering.Exact.Interval.AffineBound.Certificate n (m + q * 2) :=
          ⟨fun k => res.1[k.val]!, fun i => res.2[i.val]!⟩
        have hp1 : res.1 = Array.ofFn dual.price := (array_ofFn_getBang_eq res.1 hsz.1).symm
        have hp2 : res.2 = Array.ofFn dual.payment := (array_ofFn_getBang_eq res.2 hsz.2).symm
        change (if !affineBoundCheckCore n (m + q * 2) (flatMat ext.A)
            (Array.ofFn fun i => toRB (ext.box i))
            (Array.ofFn fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) res.1 res.2 then false
          else rlt target (Rat.sub (Rat.add (Rat.sub (Rat.add energyLo ptVal)
            (ordinaryGradPtHi n (Array.ofFn fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) pt 0 0))
            (affineBoundValueCore n (m + q * 2) (Array.ofFn ext.rhs) res.1 res.2)) pen)) = true at h
        by_cases hdualChk : affineBoundCheckCore n (m + q * 2) (flatMat ext.A)
            (Array.ofFn fun i => toRB (ext.box i))
            (Array.ofFn fun i : Fin n => toRB (cd.correctedGradientBounds corr i)) res.1 res.2 = true
        · simp only [hdualChk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hdual_ok : DiskCovering.Exact.Interval.AffineBound.check ext (cd.correctedGradientBounds corr) dual = true := by
            rw [← affineBoundCheckCore_eq, ← hp1, ← hp2]; exact hdualChk
          set leaf : DiskCovering.N27.Lower.Residual.PhaseLeaf.Leaf n e q rank (m + q * 2) := {
            cosine := cd
            correction := corr
            gram := gram
            system := ext
            lowerProjection := fun j => ⟨fun k => if k.val = m + 2 * j.val then 1 else 0, fun _ => 0⟩
            upperProjection := fun j => ⟨fun k => if k.val = m + 2 * j.val + 1 then 1 else 0, fun _ => 0⟩
            tangentDual := dual }
          have hgp : ordinaryGradPtHi n (Array.ofFn fun i => toRB (cd.correctedGradientBounds corr i)) pt 0 0 =
              leaf.gradientPointBounds.hi :=
            ordinaryGradPtHi_spec (cd.correctedGradientBounds corr) pt ptFn (fun _ => rfl) 0 (Nat.zero_le n) 0 (by simp)
          have hdv : affineBoundValueCore n (m + q * 2) (Array.ofFn ext.rhs) res.1 res.2 =
              DiskCovering.Exact.Interval.AffineBound.value ext dual := by
            rw [hp1, hp2, affineBoundValueCore_eq]
          have hlt_ok : target < leaf.lowerValue := by
            rw [hgp, hdv, hcosSpec.2.1, hcorrSpec.2.1, hcorrSpec.2.2.1, rlt_eq, decide_eq_true_eq] at h
            exact h
          have hcd_ok : cd.check = true := by
            unfold DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.check
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            refine ⟨fun k => ?_, fun k => ?_⟩
            · have hs := hStatic k
              have hc := hcosSpec.1 k (Nat.zero_le _)
              exact ⟨hs.1, hc.1, hc.2.1, hs.2.1⟩
            · have hs := hStatic k
              have hc := hcosSpec.1 k (Nat.zero_le _)
              exact ⟨hs.2.2, hc.2.2.1, hc.2.2.2⟩
          have hgram_ok : DiskCovering.Energy.Graph.GramDomination.check (cd.correctedMatrix corr) gram = true :=
            hGram corr rfl rfl cd rfl rfl
          have hleaf_ok : leaf.check target = true := by
            unfold DiskCovering.N27.Lower.Residual.PhaseLeaf.Leaf.check
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨hcd_ok, hgram_ok⟩, fun j => ?_⟩, hdual_ok⟩, hlt_ok⟩
            have hlo := extend_lowerProjection_valid S V box j
            have hhi := extend_upperProjection_valid S V box j
            exact ⟨hBeta j, hcorrSpec.1 j (Nat.zero_le _), hlo.1, hhi.1, hlo.2, hhi.2⟩
          refine ⟨.leaf (.tangent leaf), ?_⟩
          simp only [DiskCovering.N27.Lower.Residual.ProjectionCover.Tree.check,
            DiskCovering.N27.Lower.Residual.SourceChecker.Source.leafCheck,
            Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨trivial, ?_, hleaf_ok⟩
          simp [DiskCovering.N27.Lower.Residual.SourceChecker.Source.Compatible,
            DiskCovering.N27.Lower.Residual.SourceChecker.extend, leaf, cd, corr, ext]
        · simp only [hdualChk, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  | split coord cut left right ihl ihr =>
    unfold ordinaryTreeCheckCore at h
    by_cases hcq : coord < q
    · simp only [hcq, ↓reduceIte] at h
      rw [array_ofFn_getBang (fun i => toRB (box i)) ⟨coord, hcq⟩] at h
      by_cases hcut : (rle (toRB (box ⟨coord, hcq⟩)).lo cut && rle cut (toRB (box ⟨coord, hcq⟩)).hi) = true
      · simp only [hcut, ↓reduceIte] at h
        change (rle (box ⟨coord, hcq⟩).lo cut && rle cut (box ⟨coord, hcq⟩).hi) = true at hcut
        rw [Bool.and_eq_true, rle_eq, rle_eq, decide_eq_true_eq, decide_eq_true_eq] at hcut
        have hlr := Bool.and_eq_true_iff.mp h
        have hleftArr : (Array.ofFn fun i : Fin q => toRB (box i)).set! coord ⟨(toRB (box ⟨coord, hcq⟩)).lo, cut⟩ =
            Array.ofFn fun i : Fin q => toRB (DiskCovering.N27.Lower.Residual.ProjectionCover.leftBox box ⟨coord, hcq⟩ cut i) :=
          box_update_arr_eq box ⟨coord, hcq⟩ ⟨(box ⟨coord, hcq⟩).lo, cut⟩
        have hrightArr : (Array.ofFn fun i : Fin q => toRB (box i)).set! coord ⟨cut, (toRB (box ⟨coord, hcq⟩)).hi⟩ =
            Array.ofFn fun i : Fin q => toRB (DiskCovering.N27.Lower.Residual.ProjectionCover.rightBox box ⟨coord, hcq⟩ cut i) :=
          box_update_arr_eq box ⟨coord, hcq⟩ ⟨cut, (box ⟨coord, hcq⟩).hi⟩
        rw [hleftArr] at hlr
        rw [hrightArr] at hlr
        obtain ⟨tL, htL⟩ := ihl (DiskCovering.N27.Lower.Residual.ProjectionCover.leftBox box ⟨coord, hcq⟩ cut) hlr.1
        obtain ⟨tR, htR⟩ := ihr (DiskCovering.N27.Lower.Residual.ProjectionCover.rightBox box ⟨coord, hcq⟩ cut) hlr.2
        refine ⟨.split ⟨coord, hcq⟩ cut tL tR, ?_⟩
        simp only [DiskCovering.N27.Lower.Residual.ProjectionCover.Tree.check,
          Bool.and_eq_true, decide_eq_true_eq]
        have hleafEq : ∀ t1 t2 : DiskCovering.N27.Lower.Residual.ProjectionCover.Tree q
            (DiskCovering.N27.Lower.Residual.SourceChecker.Evidence n e q rank m),
            (DiskCovering.N27.Lower.Residual.SourceChecker.Source.mk model V rootBox S pLo pHi phLo phHi t1).leafCheck target =
            (DiskCovering.N27.Lower.Residual.SourceChecker.Source.mk model V rootBox S pLo pHi phLo phHi t2).leafCheck target := by
          intro t1 t2; funext b ev
          cases ev <;> rfl
        refine ⟨⟨hcut, ?_⟩, ?_⟩
        · rwa [hleafEq (.split ⟨coord, hcq⟩ cut tL tR) tL]
        · rwa [hleafEq (.split ⟨coord, hcq⟩ cut tL tR) tR]
      · simp [hcut] at h
    · simp [hcq] at h

/-- Complete native ordinary-source checker running harmonic, Gram, projection/phase
bounds, and the entire binary projection tree inside `N27Native`. -/
@[no_expose, noinline] def ordinarySourceCheckNative {n e q rank m : Nat} (target : ℚ)
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (V : Fin q → Fin n → ℚ) (beta : Fin q → ℚ)
    (rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (keep : Fin rank → Fin n) (lift : Fin rank → Fin n → ℚ)
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (phLo phHi : Fin e → Fin m → ℚ)
    (projLoCodes projHiCodes : Fin q → NativePriceCode)
    (nt : NativeTree) : Bool :=
  let freqArr := flatMat model.frequency
  let weightArr := Array.ofFn model.weight
  let loArr := Array.ofFn model.lo
  let hiArr := Array.ofFn model.hi
  let curvArr := Array.ofFn model.curvature
  let hWeightArr := Array.ofFn model.hessianWeight
  let vecArr := flatMat V
  let betaArr := Array.ofFn beta
  let sysA := flatMat S.A
  let sysRhs := Array.ofFn S.rhs
  let sysBox := Array.ofFn fun i => toRB (S.box i)
  let rootBoxArr := Array.ofFn fun i => toRB (rootBox i)
  let corrMat := correctedMatrixCore n e q hWeightArr freqArr betaArr vecArr
  let gram := proposeGramNative corrMat keep lift
  let extA := ordinaryBuildExtA n q sysA vecArr
  ordinaryModelStaticLoop e weightArr loArr hiArr curvArr hWeightArr 0 &&
  ordinaryAllNonneg betaArr q 0 &&
  gramCheckCore n rank corrMat (flatMat gram.factor) (Array.ofFn gram.pivot) &&
  ordinaryProjBoundsLoop n m q sysA sysRhs sysBox vecArr rootBoxArr
    (Array.ofFn projLoCodes) (Array.ofFn projHiCodes) 0 &&
  ordinaryPhaseBoundsLoop n m e sysA sysRhs sysBox freqArr loArr hiArr
    (Array.ofFn fun k => Array.ofFn (phLo k))
    (Array.ofFn fun k => Array.ofFn (phHi k)) 0 &&
  ordinaryTreeCheckCore n e q m target freqArr weightArr loArr hiArr vecArr betaArr
    sysRhs extA sysBox rootBoxArr nt

/-- Soundness of `ordinarySourceCheckNative`: produces an exact `SourceChecker.Source`
witness whose `check target = true`, enabling direct reuse of `FramedSourceFamily.ordinary`. -/
theorem ordinarySourceCheckNative_sound {n e q rank m : Nat} (target : ℚ)
    (model : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e)
    (V : Fin q → Fin n → ℚ) (beta : Fin q → ℚ)
    (rootBox : DiskCovering.N27.Lower.Residual.ProjectionCover.Box q)
    (keep : Fin rank → Fin n) (lift : Fin rank → Fin n → ℚ)
    (S : DiskCovering.Exact.Interval.AffineBound.System n m)
    (phLo phHi : Fin e → Fin m → ℚ)
    (projLoCodes projHiCodes : Fin q → NativePriceCode)
    (nt : NativeTree)
    (h : ordinarySourceCheckNative target model V beta rootBox keep lift S phLo phHi projLoCodes projHiCodes nt = true) :
    ∃ s : DiskCovering.N27.Lower.Residual.SourceChecker.Source n e q rank m,
      s.model = model ∧ s.system = S ∧ s.check target = true := by
  unfold ordinarySourceCheckNative at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hStat, hBeta⟩, hGramC⟩, hProjB⟩, hPhaseB⟩, hTree⟩
  have hStat' := fun k => ordinaryModelStaticLoop_sound model 0 (Nat.zero_le e) hStat k (Nat.zero_le _)
  have hBeta' := fun k => ordinaryAllNonneg_sound beta 0 (Nat.zero_le q) hBeta k (Nat.zero_le _)
  set corrMat := correctedMatrixCore n e q (Array.ofFn model.hessianWeight)
    (flatMat model.frequency) (Array.ofFn beta) (flatMat V)
  set gram := proposeGramNative corrMat keep lift
  have hGram' : ∀ corr : DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction n q,
      corr.vector = V → corr.beta = beta →
      ∀ cd : DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData n e,
      cd.frequency = model.frequency → cd.hessianWeight = model.hessianWeight →
      DiskCovering.Energy.Graph.GramDomination.check (cd.correctedMatrix corr) gram = true := by
    intro corr hV hB cd hF hH
    rw [← gramCheckCore_eq]
    have hcm : flatMat (cd.correctedMatrix corr) = corrMat := by
      unfold DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.correctedMatrix
        DiskCovering.N27.Lower.Residual.PhaseLeaf.CosineData.hessianMatrix
        DiskCovering.N27.Lower.Residual.PhaseLeaf.Correction.matrix
      rw [← correctedMatrixCore_eq_flatMat cd.hessianWeight cd.frequency corr.beta corr.vector]
      simp [corrMat, hV, hB, hF, hH]
    rw [hcm]; exact hGramC
  have hProj' := ordinaryProjBoundsLoop_sound S V rootBox projLoCodes projHiCodes 0 (Nat.zero_le q) hProjB
  have hPhase' := ordinaryPhaseBoundsLoop_sound S model phLo phHi 0 (Nat.zero_le e) hPhaseB
  let pLo : Fin q → DiskCovering.Exact.Interval.AffineBound.Certificate n m := fun k =>
    let res := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (V k i))) (projLoCodes k)
    ⟨fun r => res.1[r.val]!, fun i => res.2[i.val]!⟩
  let pHi : Fin q → DiskCovering.Exact.Interval.AffineBound.Certificate n m := fun k =>
    let res := affineProposeCore n m (flatMat S.A) (Array.ofFn fun i => toRB (S.box i))
      (Array.ofFn fun i : Fin n => toRB (pointBounds (-V k i))) (projHiCodes k)
    ⟨fun r => res.1[r.val]!, fun i => res.2[i.val]!⟩
  let phLoC : Fin e → DiskCovering.Exact.Interval.AffineBound.Certificate n m := fun k => ⟨phLo k, fun _ => 0⟩
  let phHiC : Fin e → DiskCovering.Exact.Interval.AffineBound.Certificate n m := fun k => ⟨phHi k, fun _ => 0⟩
  obtain ⟨tree, htree⟩ := ordinaryTreeCheckCore_sound target model V beta gram S pLo pHi phLoC phHiC
    rootBox hStat' hBeta' hGram' nt rootBox hTree
  refine ⟨⟨model, V, rootBox, S, pLo, pHi, phLoC, phHiC, tree⟩, rfl, rfl, ?_⟩
  unfold DiskCovering.N27.Lower.Residual.SourceChecker.Source.check
  rw [Bool.and_eq_true]
  refine ⟨?_, htree⟩
  unfold DiskCovering.N27.Lower.Residual.SourceChecker.Source.boundChecks
  rw [decide_eq_true_eq]
  exact ⟨fun k => hProj' k (Nat.zero_le _), fun k => hPhase' k (Nat.zero_le _)⟩

end OrdinaryNative

end DiskCovering.N27.Lower.Residual.Posterior.NativeBridge
