module

public import DiskCovering.N29.Lower.B16.Leaf.Endpoints

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap cycleNext positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

open Residual.Bridge.Receiver.BridgeLeaf (reaches physical_short_turn liftDiff lifted_step_bound turnLimit)
abbrev I := Fin 16
abbrev S := Fin 10
abbrev Site := Fin 26
abbrev Rows := Finset (Finset Site)

def inner (j : S) : Site := ⟨j.val,by omega⟩
def outer (j : I) : Site := ⟨10+j.val,by omega⟩
def next16 (j : I) : I := j+1

def edge (F : Rows) (x y : Site) : Prop := ∃ f : ↥F,x∈f.val ∧ y∈f.val
instance (F : Rows) (x y : Site) : Decidable (edge F x y) := by unfold edge; infer_instance

/-- The source guard records which physical owner supplies the first leg
of each of the two original short rods. -/
inductive Guard where
  | forward | backward
  | rod (wide : Bool) (x y : S) (a b : I)
  deriving DecidableEq, Repr

def CanSee (F : Rows) (x : S) (a t : I) := edge F (inner x) (outer a) ∧ (a=t ∨ next16 a=t)
instance (F : Rows) (x : S) (a t : I) : Decidable (CanSee F x a t) := by unfold CanSee; infer_instance

def Admissible (F : Rows) (i j : I) : Guard→Prop
  | .forward => j=next16 i
  | .backward => i=next16 j
  | .rod w x y a b =>
    CanSee F x a i ∧ CanSee F y b j ∧
    (if w then x≠y ∧ edge F (inner x) (inner y) else x=y) ∧
    (steps i j:ℚ)*arcTurnCap<1-turnLimit w

instance (F : Rows) (i j : I) (g : Guard) : Decidable (Admissible F i j g) := by
  cases g <;> unfold Admissible <;> infer_instance

def wrap (i j : I) : ℚ := if j.val< i.val then 1 else 0

def cost (i j : I) : Guard→ℚ
  | .forward => arcTurnCap-wrap i j
  | .backward => wrap j i
  | .rod w _ _ _ _ => turnLimit w-wrap i j

structure Realization {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (F : Rows) where
  l : Site ↪ Fin n
  rim : ∀ i,l (outer i)=D.owner (finCongr hb.symm i)
  faces : ∀ f∈F,f.image l∈D.labels.1

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {F : Rows}

private theorem inner_inj : Function.Injective inner := fun _ _ eq => Fin.ext (congrArg (fun z : Site => z.val) eq)
private theorem separate : ∀ x a,inner x≠outer a := by decide
theorem castStep {b : ℕ} (h : 16=b) (i j : I) : steps (finCongr h i) (finCongr h j)=steps i j := by subst b; rfl
theorem castNext {b : ℕ} (h : 16=b) (i : I) : cycleNext (finCongr h i)=finCongr h (next16 i) := by
  subst b
  exact (by decide : ∀ i : I,cycleNext i=next16 i) i
private theorem nextSteps : ∀ i : I,steps i (next16 i)=1 := by decide

theorem Realization.neighbor (Z : Realization D hb F) {a b : Site}
    (ne : a≠b) (hit : edge F a b) : Z.l b∈neighbors D.labels.1 (Z.l a) := by
  obtain ⟨f,af,bf⟩ := hit
  exact adjacent_of_face (Z.faces f f.property) (Z.l.injective.ne ne)
    (Finset.mem_image_of_mem _ af) (Finset.mem_image_of_mem _ bf)

theorem Realization.reach (Z : Realization D hb F) {x : S} {a t : I} (h : CanSee F x a t) :
    reaches D (Z.l (inner x)) (finCongr hb.symm t) := by
  have N := Z.neighbor (separate x a) h.1
  rw [Z.rim] at N
  rcases h.2 with rfl | eq
  · exact Or.inl N
  · exact Or.inr ⟨_,(castNext hb.symm a).trans (congrArg (finCongr hb.symm) eq),N⟩

def turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (i : I) : ℝ :=
  (D.turns (finCongr hb.symm i).castSucc).val

theorem delta (i j : I) :
    liftDiff D.turns (finCongr hb.symm i) (finCongr hb.symm j)=turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  by_cases lt : j.val< i.val <;> simp [liftDiff,turn,wrap,lt]

theorem nonnegative (i j : I) :
    0≤turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  let e := finCongr hb.symm
  by_cases h : j.val< i.val
  · have first := D.arcs.turns_strict.monotone (Fin.zero_le (e j).castSucc)
    have last := D.arcs.turns_strict.monotone (Fin.le_last (e i).castSucc)
    have close := D.arcs.closed_arcs.1
    change 0≤(D.turns (e j).castSucc).val-(D.turns (e i).castSucc).val+(wrap i j:ℝ)
    simp only [wrap,ite_eq_left h,Rat.cast_one]
    linarith only [first,last,close]
  · have ord := D.arcs.turns_strict.monotone (show (e i).castSucc≤(e j).castSucc by change i.val≤j.val; omega)
    change 0≤(D.turns (e j).castSucc).val-(D.turns (e i).castSucc).val+(wrap i j:ℝ)
    simp only [wrap,ite_eq_right h,Rat.cast_zero,add_zero]
    exact sub_nonneg.mpr ord

/-- Every integer source edge represents a genuine signed difference of
the same sixteen strictly ordered original handovers. -/
theorem Realization.bound (Z : Realization D hb F) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    {i j : I} {g : Guard} (ok : Admissible F i j g) :
    turn D hb j-turn D hb i ≤ (cost i j g:ℝ) := by
  cases g with
  | forward =>
    change j=next16 i at ok; subst j
    have H := lifted_step_bound D.arcs (finCongr hb.symm i) (finCongr hb.symm (next16 i))
    rw [castStep hb.symm i (next16 i),nextSteps,delta (D:=D) (hb:=hb)] at H
    change _ ≤ ((arcTurnCap-wrap i (next16 i):ℚ):ℝ)
    rw [Rat.cast_sub]
    norm_num at H
    exact le_sub_iff_add_le.mpr H
  | backward =>
    change i=next16 j at ok; subst i
    have H := nonnegative (D:=D) (hb:=hb) j (next16 j)
    change _≤(wrap j (next16 j):ℝ); linarith only [H]
  | rod w x y a b =>
    obtain ⟨A,B,adj,branch⟩ := ok
    have link : if w then Z.l (inner y)∈neighbors D.labels.1 (Z.l (inner x)) else Z.l (inner x)=Z.l (inner y) := by
      cases w
      · exact congrArg (fun z => Z.l (inner z)) adj
      · exact Z.neighbor (inner_inj.ne adj.1) adj.2
    have branch' : (steps (finCongr hb.symm i) (finCongr hb.symm j):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit w:ℝ) := by
      rw [castStep]; exact_mod_cast branch
    have H := physical_short_turn D hc hu w link (Z.reach A) (Z.reach B) branch'
    rw [delta] at H
    change _≤((turnLimit w-wrap i j:ℚ):ℝ)
    rw [Rat.cast_sub]
    exact (lt_sub_iff_add_lt.mpr H).le

def Check (m : ℕ) (F : Rows) (visit : Fin m→I) (guards : Fin m→Guard) :=
  (∀ k,Admissible F (visit k) (visit (finRotate m k)) (guards k)) ∧
    (∑ k,cost (visit k) (visit (finRotate m k)) (guards k))<0
instance (m : ℕ) (F : Rows) (visit : Fin m→I) (guards : Fin m→Guard) : Decidable (Check m F visit guards) := by
  unfold Check; infer_instance

theorem exclude_cycle (Z : Realization D hb F) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    {m : ℕ} {visit : Fin m→I} {guards : Fin m→Guard} (ok : Check m F visit guards) : False := by
  let u := fun k => turn D hb (visit k)
  have h := Finset.sum_le_sum (fun k (_ : k∈(Finset.univ:Finset (Fin m))) => Z.bound hc hu (ok.1 k))
  change (∑ k,(u (finRotate m k)-u k))≤_ at h
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate m) u,sub_self] at h
  have neg : (((∑ k,cost (visit k) (visit (finRotate m k)) (guards k)):ℚ):ℝ)<0 := by exact_mod_cast ok.2
  push_cast at neg
  exact neg.not_ge h

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window
