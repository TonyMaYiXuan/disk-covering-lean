module

public import DiskCovering.N25.Lower.B16.Wheel.Paths

@[expose] public section

/-! Two exact rounds on the same sixteen true switch phases. A short-circle
chord gives a disjunction. A bound derived earlier in the circuit can select
one side. Every Floyd relaxation is then a sum of inequalities on this vector. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Paths

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open Exact.Root.IntegerDifferenceClosure

def Contains (D : M) (x : Fin 16 → ℝ) : Prop := ∀ i j,x j-x i≤(D.get i j:ℝ)

def base : M := Exact.Certificate.FiniteTable.materialize fun a b =>
  min ((B15.K9.Exterior.NineExterior.WindowReplay.width a b:Int)*ticks 0-seam a b) (seam b a)

def insertCuts (pairs : K) (D : M) : M := Exact.Certificate.FiniteTable.materialize fun i j =>
  if i.val<j.val then match pairs.get i j with
    | some k => if D.get i j≤scale-ticks k then min (D.get i j) (ticks k) else D.get i j
    | none => D.get i j
  else if j.val < i.val then match pairs.get j i with
    | some k => if ticks k≤ -(D.get i j) then min (D.get i j) (ticks k-scale) else D.get i j
    | none => D.get i j
  else D.get i j

def close (D : M) : M :=
  let table := closeFrom 16 scale (matrixOfFn D.get)
  Exact.Certificate.FiniteTable.materialize (matrixGet scale table)

def windows (s : Supports) : M :=
  let pairs := shortest s
  close (insertCuts pairs (close (insertCuts pairs base)))

def fails (s : Supports) : Bool :=
  let M := windows s
  Finset.univ.checkAny (fun i : Fin 16 => decide (M.get i i<0))

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

private theorem cast_min (a b : Int) : ((min a b:Int):ℝ)=min (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (show (a:ℝ)≤(b:ℝ) by exact_mod_cast h)]
  · rw [min_eq_right h,min_eq_right (show (b:ℝ)≤(a:ℝ) by exact_mod_cast h)]

theorem base_sound : Contains base (angle C hB) := by
  intro i j
  rw [base,Exact.Certificate.FiniteTable.materialize_get,cast_min]
  apply le_min
  · have h := B15.K9.Exterior.NineExterior.WindowReplay.turn_le C (index16 C hB i) (index16 C hB j)
    have hw : B15.K9.Exterior.NineExterior.WindowReplay.width (index16 C hB i) (index16 C hB j)=B15.K9.Exterior.NineExterior.WindowReplay.width i j := by
      dsimp only [B15.K9.Exterior.NineExterior.WindowReplay.width]
      have hi : (index16 C hB i).val = i.val := rfl
      have hj : (index16 C hB j).val = j.val := rfl
      rw [hi, hj, hB]
    rw [hw] at h
    have scaled := mul_le_mul_of_nonneg_left h (show 0≤(scale:ℝ) by norm_num [scale,B15.K9.Exterior.NineExterior.WindowReplay.scale])
    rw [convert_turn]
    push_cast
    rw [B15.K9.Exterior.NineExterior.WindowReplay.ticks_eq]
    nlinarith only [scaled]
  · have h := B15.K9.Exterior.NineExterior.WindowReplay.turn_nonneg C (index16 C hB j) (index16 C hB i)
    have scaled := mul_nonneg (show 0≤(scale:ℝ) by norm_num [scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]) h
    linarith only [convert_turn C hB j i,scaled]

theorem insert_general (pairs : K) (x : Fin 16 → ℝ)
    (alt : ∀ a b : Fin 16,a.val<b.val → ∀ k,pairs.get a b=some k →
      x b-x a<(ticks k:ℝ) ∨ ((scale-ticks k:Int):ℝ)<x b-x a)
    (D : M) (h : Contains D x) : Contains (insertCuts pairs D) x := by
  intro i j
  have old := h i j
  rw [insertCuts,Exact.Certificate.FiniteTable.materialize_get]
  by_cases ij : i.val<j.val
  · rw [ite_eq_left ij]
    cases eqn : pairs.get i j with
    | none => exact old
    | some k =>
      dsimp only
      by_cases hk : D.get i j≤scale-ticks k
      · rw [ite_eq_left hk,cast_min]
        refine le_min old ?_
        rcases alt i j ij k eqn with small | large
        · exact small.le
        · have hd : (D.get i j:ℝ)≤((scale-ticks k:Int):ℝ) := by exact_mod_cast hk
          linarith
      · rw [ite_eq_right hk]
        exact old
  · rw [ite_eq_right ij]
    by_cases ji : j.val < i.val
    · rw [ite_eq_left ji]
      cases eqn : pairs.get j i with
      | none => exact old
      | some k =>
        dsimp only
        by_cases hk : ticks k≤ -(D.get i j)
        · rw [ite_eq_left hk,cast_min]
          refine le_min old ?_
          rcases alt j i ji k eqn with small | large
          · have hd : (ticks k:ℝ)≤ -(D.get i j:ℝ) := by exact_mod_cast hk
            linarith
          · push_cast at large ⊢
            linarith
        · rw [ite_eq_right hk]
          exact old
    · rw [ite_eq_right ji]
      exact old

theorem insert_sound (P : CatalogPlacement C hB) (hw : P.row=21)
    (D : M) (h : Contains D (angle C hB)) : Contains (insertCuts (shortest (support C hB)) D) (angle C hB) :=
  insert_general _ _ (short_or_long C hB P hw) D h

theorem close_sound (D : M) (x : Fin 16→ℝ) (h : Contains D x) : Contains (close D) x := by
  let extend := fun i : Nat => x ⟨i%16,by omega⟩
  have get (i : Fin 16) : extend i.val=x i := congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have step := closeFrom_sound (B:=16) scale (matrixOfFn D.get) extend (fun i j => by
    rw [matrixOfFn_get,get,get]
    exact h i j)
  intro i j
  rw [close,Exact.Certificate.FiniteTable.materialize_get]
  simpa only [get] using step i j

theorem physical_windows (P : CatalogPlacement C hB) (hw : P.row=21) :
    Contains (windows (support C hB)) (angle C hB) := by
  exact close_sound _ _ (insert_sound C hB P hw _ (close_sound _ _
    (insert_sound C hB P hw _ (base_sound C hB))))

theorem physical_gate (P : CatalogPlacement C hB) (hw : P.row=21) :
    fails (support C hB)=false := by
  have h := physical_windows C hB P hw
  cases code : fails (support C hB)
  · rfl
  · obtain ⟨i,_,hn⟩ := (Finset.checkAny_eq_true _ _).mp code
    have neg : ((windows (support C hB)).get i i:ℝ)<0 := by
      exact_mod_cast (of_decide_eq_true hn : (windows (support C hB)).get i i<0)
    exact (not_lt_of_ge (by simpa only [sub_self] using h i i) neg).elim

end DiskCovering.N25.Lower.B16.Wheel.Paths
