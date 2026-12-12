module

public import DiskCovering.N29.Lower.B16.WidePhases

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap positiveOwners)
open Residual.Bridge.Receiver.BridgeLeaf (turnLimit)
variable {m : ℕ} [NeZero m]
abbrev Matrix16 := Vector (Vector ℚ 16) 16

def initial (g : Fin m→ℕ) (i j : O) : ℚ :=
  min (if j=i+1 then arcTurnCap-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)
    (min (if i=j+1 then DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i else 2)
      (min (if allowed g false i j then turnLimit false-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)
           (if allowed g true i j then turnLimit true-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j else 2)))

def relax (B : Matrix16) (k : O) : Matrix16 := Vector.ofFn fun i => Vector.ofFn fun j =>
  min ((B.get i).get j) (((B.get i).get k)+((B.get k).get j))

def matrix (g : Fin m→ℕ) : Matrix16 :=
  (List.finRange 16).foldl relax (Vector.ofFn fun i => Vector.ofFn (initial g i))

def feasible (g : Fin m→ℕ) := decide (∀ i : O,0≤((matrix g).get i).get i)

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}

theorem initial_bound (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (i j : O) :
    phase W j-phase W i≤(initial W.g i j:ℝ) := by
  have wrap : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i≤1 := by unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap;split <;> norm_num
  have fallback : phase W j-phase W i≤2 := by
    have b := backward W i j
    exact b.trans ((show (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i:ℝ)≤1 by exact_mod_cast wrap).trans (by norm_num))
  unfold initial
  simp only [Rat.cast_min,le_min_iff]
  refine ⟨?_,?_,?_,?_⟩
  · by_cases a : j=i+1
    · subst j;simpa using forward W i
    · simpa only [ite_eq_right a,Rat.cast_ofNat] using fallback
  · by_cases a : i=j+1
    · simpa only [ite_eq_left a] using backward W i j
    · simpa only [ite_eq_right a,Rat.cast_ofNat] using fallback
  · split_ifs with a
    · exact chord W hr hu false a
    · exact_mod_cast fallback
  · split_ifs with a
    · exact chord W hr hu true a
    · exact_mod_cast fallback

theorem get_fn {α : Type*} {k : ℕ} (f : Fin k→α) (i : Fin k) : (Vector.ofFn f).get i=f i :=
  congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn f) i

theorem distances (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (i j : O) :
    phase W j-phase W i≤(((matrix W.g).get i).get j:ℝ) := by
  let Valid := fun B : Matrix16 => ∀ i j,phase W j-phase W i≤((B.get i).get j:ℝ)
  have step (B : Matrix16) (k : O) (h : Valid B) : Valid (relax B k) := by
    intro i j
    simp only [relax,get_fn,Rat.cast_min,Rat.cast_add]
    exact le_min (h i j) (by linarith only [h i k,h k j])
  have loop (xs : List O) (B : Matrix16) (h : Valid B) : Valid (xs.foldl relax B) := by
    induction xs generalizing B with
    | nil => exact h
    | cons k ks ih => exact ih _ (step _ _ h)
  have out : Valid (matrix W.g) := loop _ _ (by
    intro s t;simpa only [get_fn] using initial_bound W hr hu s t)
  exact out i j

theorem necessary (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : feasible W.g=true := by
  apply decide_eq_true
  intro i
  have h:=distances W hr hu i i
  rw [sub_self] at h
  exact_mod_cast h

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
