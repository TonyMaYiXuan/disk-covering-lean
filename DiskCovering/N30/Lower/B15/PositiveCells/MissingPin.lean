module

public import DiskCovering.N30.Lower.B15.PositiveCells.Routes

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

include H in
/-- A zero-weight label lies strictly inside an actual run of consecutive
zero-weight labels bounded by positive switches, even across the seam. -/
theorem missing_interval (z : Fin (original M).val.B) (hz : radialWeight (scaled M) w z≤0) :
    ∃ (i : Fin (original M).val.B) (t : ℕ),2≤t ∧ t≤(original M).val.B ∧
      0<radialWeight (scaled M) w i ∧ 0<radialWeight (scaled M) w (afterPin M i t) ∧
      (∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) ∧
      ∃ k : ℕ,0<k ∧ k<t ∧ afterPin M i k=z := by
  classical
  let D:=(original M).val
  let f:=radialWeight (scaled M) w
  let X:=(Finset.range D.B).filter (fun k=>0<f (afterPin M z k))
  have mem (k : ℕ) : k∈X ↔ k<D.B ∧ 0<f (afterPin M z k) := by simp [X]
  obtain ⟨⟨j,b⟩,hj⟩:=H.positive_switch
  have positive : 0<f j:=(radial_mass M H j).2.mpr
    (by cases b with
        | false => exact Or.inl hj
        | true => exact Or.inr hj)
  have nonempty : X.Nonempty := by
    obtain ⟨k,hk⟩:=(rotateAt_bijective z).2 j
    have klt : k.val<D.B := by exact k.isLt
    exact ⟨k.val,(mem _).mpr ⟨klt,by change 0<f (rotateAt z k); rw [hk];exact positive⟩⟩
  let a:=X.min' nonempty
  let b:=X.max' nonempty
  have ha:= (mem a).mp (X.min'_mem nonempty)
  have hb':=(mem b).mp (X.max'_mem nonempty)
  have ha0 : 0<a := by
    by_contra! h
    have eqn : a=0:=by omega
    have hm:=ha.2
    rw [eqn] at hm
    exact (not_lt_of_ge hz) hm
  have hab : a≤b := X.min'_le b (X.max'_mem nonempty)
  let i:=afterPin M z b
  let t:=D.B-b+a
  have ht : 2≤t ∧ t≤D.B := by dsimp [t]; omega
  have after (k : ℕ) : afterPin M i k=afterPin M z ((b+k)%D.B) := by
    apply Fin.ext
    dsimp only [i,afterPin,D]
    simp only [finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  have he : (b+t)%D.B=a := by
    have e : b+t=a+D.B:=by dsimp [t];omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt ha.1]
  have empty (k : ℕ) (hpos : 0<k) (hk : k<t) : f (afterPin M i k)≤0 := by
    by_contra! h
    rw [after] at h
    have hx : (b+k)%D.B∈X := (mem _).mpr ⟨Nat.mod_lt _ (by omega : 0<D.B),h⟩
    have hlo : a≤(b+k)%D.B := X.min'_le _ hx
    have hhi : (b+k)%D.B≤b := X.le_max' _ hx
    dsimp [t] at hk
    by_cases lt : b+k<D.B
    · rw [Nat.mod_eq_of_lt lt] at hhi
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : D.B≤b+k),
        Nat.mod_eq_of_lt (by omega : b+k-D.B<D.B)] at hlo
      omega
  have hj' : 0<f (afterPin M i t) := by rw [after,he]; exact ha.2
  have inside : 0<D.B-b ∧ D.B-b<t:=by dsimp [t];omega
  have at_z : afterPin M i (D.B-b)=z:=by
    rw [after,show b+(D.B-b)=D.B by omega,Nat.mod_self]; rfl
  exact ⟨i,t,ht.1,ht.2,hb'.2,hj',empty,D.B-b,inside.1,inside.2,at_z⟩

include hB H in
/-- A missing pin gives an actual deficient interval. Only two through seven
consecutive owner arcs can occur, including an interval across index zero. -/
theorem missing_pin_interval (z : Fin (original M).val.B) (hz : radialWeight (scaled M) w z≤0) :
    ∃ (i : Fin (original M).val.B) (t : ℕ), 2≤t ∧ t≤7 ∧
      0<radialWeight (scaled M) w i ∧ 0<radialWeight (scaled M) w (afterPin M i t) ∧
      ∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0 := by
  obtain ⟨i,t,lo,room,first,last,empty,_⟩:=missing_interval M H z hz
  have hb : (original M).val.B=15:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  exact ⟨i,t,lo,gap_count M hB H i t (by omega) empty,first,last,empty⟩

include hB H in
/-- It suffices to produce a directed path in the actual nonnegative end-rod
cone for each pair of consecutive positive switches that skips a switch.
No combinatorial list of face types or continuous price is part of this
finite graph criterion. -/
theorem all_switches_of_routes
    (route : ∀ (i : Fin (original M).val.B) (t : ℕ),2≤t → t≤7 →
      0<radialWeight (scaled M) w i → 0<radialWeight (scaled M) w (afterPin M i t) →
      (∀ k : ℕ,0<k → k<t → radialWeight (scaled M) w (afterPin M i k)≤0) →
      Nonempty (GapRoute M w i t)) :
    ∀ i, 0<radialWeight (scaled M) w i := by
  intro z
  by_contra! h
  obtain ⟨i,t,lo,hi,first,last,empty⟩:=missing_pin_interval M hB H z h
  exact no_gap_route M hB H i t lo (by omega) first last empty (route i t lo hi first last empty)

end
end DiskCovering.N30.Lower.B15.PositiveCells
