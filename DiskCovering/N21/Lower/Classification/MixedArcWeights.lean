module

public import DiskCovering.N21.Lower.Classification.MixedOuterRing

@[expose] public section

/-!
The active outer ring retains the weights of all original boundary
owners.  Removing a true BBB cap shortens the active list, but does not
remove its original one, two, or three steps from the winding count.
Both the integral owner count and the actual responsibility-arc measure
are proved by telescoping the original order embedding.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace OuterCapGeometry

/-- Forward distance in the original finite owner cycle. -/
def cyclicStep {n : ℕ} (i j : Fin n) : ℕ :=
  if i.val≤j.val then j.val-i.val else n+j.val-i.val

theorem cyclicStep_zero {n : ℕ} (i : Fin n) : cyclicStep i i=0 := by
  simp [cyclicStep]

theorem cyclicStep_lt {n : ℕ} (i j : Fin n) : cyclicStep i j<n := by
  unfold cyclicStep
  split_ifs <;> have hi:=i.isLt <;> have hj:=j.isLt <;> omega

theorem cyclicStep_pos {n : ℕ} (i j : Fin n) (hij : i≠j) :
    0<cyclicStep i j := by
  have hval : i.val≠j.val := fun h=>hij (Fin.ext h)
  unfold cyclicStep
  split_ifs <;> have hi:=i.isLt <;> have hj:=j.isLt <;> omega

theorem cyclicStep_int {n : ℕ} (i j : Fin n) :
    (cyclicStep i j : ℤ)=(j.val : ℤ)-(i.val : ℤ)+
      (if i.val≤j.val then 0 else (n : ℤ)) := by
  unfold cyclicStep
  split_ifs with h <;> have hi:=i.isLt <;> have hj:=j.isLt <;> omega

theorem cyclicStep_small {n : ℕ} (i j : Fin n) (s : ℕ)
    (hs : s<n) (he : (i.val+s)%n=j.val) : cyclicStep i j=s := by
  by_cases hsmall : i.val+s<n
  · rw [Nat.mod_eq_of_lt hsmall] at he
    have hij : i.val≤j.val := by omega
    simp only [cyclicStep,hij,ite_true]
    omega
  · have hsub : i.val+s-n<n := by have hi:=i.isLt; omega
    have he' : i.val+s-n=j.val := by
      rw [←he,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hsub]
    have hji : ¬i.val≤j.val := by omega
    simp only [cyclicStep,hji,ite_false]
    omega

/-- The unique wrap in an increasing enumeration of a nontrivial ring. -/
theorem embedding_step_int {m n : ℕ} (e : Fin m ↪o Fin n) (hm : 2≤m)
    (i : Fin m) :
    (cyclicStep (e i) (e (finRotate m i)) : ℤ)=
      ((e (finRotate m i)).val : ℤ)-((e i).val : ℤ)+
        (if i.val+1=m then (n : ℤ) else 0) := by
  rw [cyclicStep_int]
  have horder : (e i).val≤(e (finRotate m i)).val ↔ i.val+1<m := by
    change e i≤e (finRotate m i) ↔ _
    rw [e.le_iff_le]
    change i.val≤(finRotate m i).val ↔ _
    rw [finRotate_val]
    by_cases h : i.val+1<m
    · rw [Nat.mod_eq_of_lt h]
      omega
    · have hi : i.val+1=m := by have hi:=i.isLt; omega
      rw [hi,Nat.mod_self]
      omega
  by_cases hi : i.val+1=m
  · have hnot : ¬(e i).val≤(e (finRotate m i)).val := by
      rw [horder]
      omega
    simp only [hi,ite_true,hnot,ite_false]
  · have hle : (e i).val≤(e (finRotate m i)).val := by
      rw [horder]
      have hi' := i.isLt
      omega
    simp only [hi,ite_false,hle,ite_true]

/-- Every original owner is counted once by the weighted active ring. -/
theorem embedding_step_sum {m n : ℕ} (e : Fin m ↪o Fin n) (hm : 2≤m) :
    (∑ i : Fin m,cyclicStep (e i) (e (finRotate m i)))=n := by
  have hint : (∑ i : Fin m,(cyclicStep (e i) (e (finRotate m i)) : ℤ))=(n : ℤ) := by
    simp_rw [embedding_step_int e hm]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate m) (fun i : Fin m=>((e i).val : ℤ))]
    have hlast : (∑ i : Fin m,if i.val+1=m then (n : ℤ) else 0)=(n : ℤ) := by
      let z : Fin m := ⟨m-1,by omega⟩
      have he (i : Fin m) : (i.val+1=m) ↔ i=z := by
        constructor
        · intro h
          apply Fin.ext
          dsimp [z]
          omega
        · rintro rfl
          dsimp [z]
          omega
      simp_rw [he]
      simp
    rw [hlast]
    ring
  exact_mod_cast hint

/-- The same telescoping identity with arbitrary real values at the
surviving original labels.  Only the single genuine seam contributes. -/
theorem embedding_turn_sum {m n : ℕ} (e : Fin m ↪o Fin n) (hm : 2≤m)
    (t : Fin n→ℝ) :
    (∑ i : Fin m, (t (e (finRotate m i))-t (e i)+
      (if (e i).val≤(e (finRotate m i)).val then 0 else 1)))=1 := by
  have hflag (i : Fin m) :
      (if (e i).val≤(e (finRotate m i)).val then (0 : ℝ) else 1)=
        (if i.val+1=m then 1 else 0) := by
    have hi := embedding_step_int e hm i
    rw [cyclicStep_int] at hi
    have hn : 0<n := by have hh:=(e ⟨0,by omega⟩).isLt;omega
    by_cases hleft : (e i).val≤(e (finRotate m i)).val <;>
      by_cases hright : i.val+1=m <;>
      simp only [hleft,hright,ite_true,ite_false] at hi ⊢ <;>
      norm_num at hi ⊢ <;> omega
  simp_rw [hflag]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate m) (fun i=>t (e i))]
  have hlast : (∑ i : Fin m,if i.val+1=m then (1 : ℝ) else 0)=1 := by
    let z : Fin m := ⟨m-1,by omega⟩
    have he (i : Fin m) : (i.val+1=m) ↔ i=z := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [z]
        omega
      · rintro rfl
        dsimp [z]
        omega
    simp_rw [he]
    simp
  rw [hlast]
  ring

end OuterCapGeometry

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

/-- Number of original owner intervals across one active outer edge. -/
def activeStep (i : Fin D.activeCount) : ℕ :=
  DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep (D.activeOrder i)
    (D.activeOrder (finRotate D.activeCount i))

theorem activeStep_sum (h : 2≤D.activeCount) : (∑ i,D.activeStep i)=D.B :=
  DiskCovering.N21.Lower.Classification.OuterCapGeometry.embedding_step_sum D.activeOrder h

/-- Arc measure from the left pin of i to the left pin of j, in the
forward original orientation, with its actual seam correction. -/
def rootGap (i j : Fin D.B) : ℝ := D.outerArc i j-(Energy.Analytic.RadialStrictVoronoiCover.arc D) j

theorem rootGap_telescope (i j : Fin D.B) :
    D.rootGap i j=D.boundary.turns j.castSucc-D.boundary.turns i.castSucc+
      (if i.val≤j.val then 0 else 1) := by
  rw [rootGap,D.outerArc_telescope]
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc
  ring

theorem rootGap_nonneg (i j : Fin D.B) : 0≤D.rootGap i j := by
  have hle : (Energy.Analytic.RadialStrictVoronoiCover.arc D) j≤D.outerArc i j := by
    exact Finset.single_le_sum (fun k _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) k).le)
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem i j)
  exact sub_nonneg.mpr hle

theorem activeGap_sum (h : 2≤D.activeCount) :
    (∑ i,D.rootGap (D.activeOrder i) (D.activeOrder (finRotate D.activeCount i)))=1 := by
  simp_rw [D.rootGap_telescope]
  exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.embedding_turn_sum D.activeOrder h
    (fun o=>D.boundary.turns o.castSucc)

namespace RootCap

variable {D} {i j : Fin D.B} (E : D.RootCap i j)

theorem step_eq_cyclicStep_of_lt (hstep : E.step<D.B) :
    E.step=DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep i j := by
  apply (DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_small i j E.step
    hstep ?_).symm
  have he : (D.boundary.next : Fin D.B→Fin D.B)=finRotate D.B := funext D.next_eq_rotate
  have hj := congrArg Fin.val E.last_eq
  rw [he,finRotate_iterate_val] at hj
  exact hj.symm

theorem step_eq_cyclicStep (hB : D.B=13 ∨ D.B=14) :
    E.step=DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep i j :=
  E.step_eq_cyclicStep_of_lt (by have hs:=E.step_bounds;omega)

theorem step_eq_activeStep (hB : D.B=13 ∨ D.B=14)
    {a b : Fin D.activeCount} (ha : i=D.activeOrder a)
    (hb : j=D.activeOrder b) (hab : a≠b) : E.step=D.activeStep a := by
  have he : b=finRotate D.activeCount a := by
    apply D.root_cap_active_step hB hab
    simpa only [←ha,←hb] using E
  rw [E.step_eq_cyclicStep hB,ha,hb,he]
  rfl

theorem rootGap_le (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13 ∨ D.B=14) :
    D.rootGap i j≤(E.step : ℝ)*(boundaryArcCap : ℝ) := by
  have hj : j∈D.outerBlock i j := DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem i j
  have hsum : D.rootGap i j=∑ o∈(D.outerBlock i j).erase j,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    unfold rootGap outerArc
    rw [Finset.sum_erase_eq_sub hj]
  rw [hsum]
  calc
    _ ≤ ∑ _o∈(D.outerBlock i j).erase j,(boundaryArcCap : ℝ) :=
      Finset.sum_le_sum (fun o _=>(D.arc_lt_cap hR o).le)
    _ = (E.step : ℝ)*(boundaryArcCap : ℝ) := by
      rw [Finset.sum_const,Finset.card_erase_of_mem hj,E.block_card hB]
      simp

end RootCap
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
