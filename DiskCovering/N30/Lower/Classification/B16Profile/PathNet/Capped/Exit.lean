module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.Angles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Network Node Packet amount angular checkCore_sound circle coeff coeff_nonneg coeff_total fin_sum_ge_step fvec gap income loss net node pin_charge_at rodCap separating_work unit)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

def CappedAccept (E : Network) (v : Packet) : Prop :=
  (∀ e,0≤rodCap v e ∧ (fvec v e false)^2+(fvec v e true)^2≤(rodCap v e)^2) ∧
  (∀ i : Fin 69,net E v (Fin.natAdd 16 i) false=0 ∧ net E v (Fin.natAdd 16 i) true=0) ∧
  (∀ i : Fin 16,0≤amount v i true ∧ 0≤amount v i false) ∧
  ∀ j k : Fin 16,j≠k → 218039432*unit*(∑ e,rodCap v e)+1000000000*(∑ i,loss E v i)+1≤
    1000000000*(∑ i,income v Net.bill i (j,k))
instance (E : Network) (v : Packet) : Decidable (CappedAccept E v) := by unfold CappedAccept;infer_instance

theorem capped_excluded {E : Network} {v : Packet} (accepted : CappedAccept E v)
    (z : Node→Point) (p : Fin 16→ℝ) (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (bounds : ∀ i,0≤gap p i ∧ gap p i≤7/100)
    (rod : ∀ e,sqDist (z (E e).1) (z (E e).2)≤upperRadius^2) : False := by
  have low:=coeff_nonneg p (fun i=>(bounds i).2)
  have cap (i : Fin 16) : coeff p i≤2/3:=by
    unfold coeff Energy.Analytic.GapSimplex.coordinate
    linarith only [(bounds i).1]
  obtain ⟨D⟩:=Net.exists_distribution (coeff p) low cap (coeff_total p)
  apply separating_work accepted.1 accepted.2.1 z p pin rod D.weight (income v Net.bill) D.positive D.mass
  · intro i
    exact pin_charge_at E v accepted.2.2.1 D.weight Net.bill i _
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (Net.angular D i)
  · rintro ⟨j,k⟩ hj
    have off : j≠k:=by rintro rfl; rw [D.diagonal] at hj;exact lt_irrefl 0 hj
    exact accepted.2.2.2 j k off

private theorem native_cappedCosts (d : Fin 46) :
    DiskCovering.N30.Lower.NativeKernel.NativeNet.cappedCosts.getD d.val 0 = Net.costs d := by
  revert d; decide +kernel

private theorem cappedSum_eq (v : Packet) (j k : Fin 16) (i : ℕ) (acc : ℤ) :
    DiskCovering.N30.Lower.NativeKernel.NativeNet.cappedSum v j.val k.val i acc =
    acc + ∑ p : Fin 16, if i ≤ p.val then income v Net.bill p (j, k) else 0 := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.cappedSum
  by_cases hi : i < 16
  · simp only [hi, ↓reduceIte]
    rw [cappedSum_eq v j k (i + 1), fin_sum_ge_step (fun p => income v Net.bill p (j, k)) i hi]
    let pf : Fin 16 := ⟨i, hi⟩
    let col : Fin 46 := Net.column pf (j, k)
    have hcol : 2 * ((i + 31 - j.val) % 16) + (i + 31 - k.val) % 16 = col.val := rfl
    have hrev : 45 - col.val = (Fin.rev col).val := by rw [Fin.val_rev]; omega
    have hinc :
        v.getD (304 + 2 * i) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.cappedCosts.getD (2 * ((i + 31 - j.val) % 16) + (i + 31 - k.val) % 16) 0 +
        v.getD (304 + 2 * i + 1) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.cappedCosts.getD (45 - (2 * ((i + 31 - j.val) % 16) + (i + 31 - k.val) % 16)) 0 =
        income v Net.bill pf (j, k) := by
      rw [hcol, hrev, native_cappedCosts col, native_cappedCosts (Fin.rev col)]
      rfl
    rw [hinc]; dsimp only [pf]; ring
  · simp only [hi, ↓reduceIte]
    have hge : ∀ p : Fin 16, ¬(i ≤ p.val) := fun p => by omega
    simp [hge]
termination_by 16 - i

private theorem checkCappedInner_sound (v : Packet) (lhs : ℤ) (j : Fin 16) (k : ℕ)
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedInner v lhs j.val k = true) :
    ∀ k' : Fin 16, k ≤ k'.val → j ≠ k' → lhs ≤ 1000000000 * ∑ i, income v Net.bill i (j, k') := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedInner at h
  by_cases hk : k < 16
  · simp only [hk, ↓reduceIte] at h
    by_cases hjk : (j.val == k) = true
    · simp only [hjk, ↓reduceIte] at h
      have ih := checkCappedInner_sound v lhs j (k + 1) h
      intro k' hk' hne
      have hne' : k'.val ≠ k := by
        have hjkeq : j.val = k := beq_iff_eq.mp hjk
        intro heq; exact hne (Fin.ext (hjkeq.trans heq.symm))
      exact ih k' (by omega) hne
    · simp only [hjk, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hle
      have ih := checkCappedInner_sound v lhs j (k + 1) h
      intro k' hk' hne
      by_cases hkk' : k'.val = k
      · have hk'eq : k' = ⟨k, hk⟩ := Fin.ext hkk'
        rw [hk'eq]
        simpa [cappedSum_eq v j ⟨k, hk⟩ 0 0] using hle
      · exact ih k' (by omega) hne
  · intro k' hk'; omega
termination_by 16 - k

private theorem checkCappedOuter_sound (v : Packet) (lhs : ℤ) (j : ℕ)
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedOuter v lhs j = true) :
    ∀ j' k' : Fin 16, j ≤ j'.val → j' ≠ k' → lhs ≤ 1000000000 * ∑ i, income v Net.bill i (j', k') := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedOuter at h
  by_cases hj : j < 16
  · simp only [hj, ↓reduceIte] at h
    split_ifs at h with hinner
    have ih := checkCappedOuter_sound v lhs (j + 1) h
    intro j' k' hj' hne
    by_cases hjj' : j'.val = j
    · have hj'eq : j' = ⟨j, hj⟩ := Fin.ext hjj'
      rw [hj'eq] at hne ⊢
      exact checkCappedInner_sound v lhs ⟨j, hj⟩ 0 hinner k' (Nat.zero_le _) hne
    · exact ih j' k' (by omega) hne
  · intro j' _ hj'; omega
termination_by 16 - j

theorem checkCappedAccept_sound {E : Network} {v : Packet}
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedAccept E v = true) : CappedAccept E v := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedAccept at h
  cases hc : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCore E v with
  | none => rw [hc] at h; cases h
  | some lhs =>
    rw [hc] at h
    obtain ⟨hrod, hint, hfund, hlhs⟩ := checkCore_sound hc
    have houter := checkCappedOuter_sound v lhs 0 h
    refine ⟨hrod, hint, hfund, fun j k hne => ?_⟩
    rw [← hlhs]
    exact houter j k (Nat.zero_le _) hne

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
