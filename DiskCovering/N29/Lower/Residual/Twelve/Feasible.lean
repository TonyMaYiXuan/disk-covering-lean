module

public import DiskCovering.N29.Lower.Residual.WindowLift
public import DiskCovering.N29.Lower.Residual.Twelve.Bank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census (I arc first last lift lift_arc step_count)
open Bridge.Receiver.BridgeLeaf (liftDiff lifted_step_bound physical_short_turn reaches steps turnLimit)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical Fin.NatCast
noncomputable section

abbrev S := Fin 9

/-- g(j)+2 consecutive source handovers from prefix(j)-1 to
prefix(j)+g(j). A single zero fan still touches two true handovers. -/
def sees (g : S→ℕ) (x : S) (a : I) : Prop :=
  ∃ k : Fin 7,k.val≤g x+1 ∧ a=«prefix» g x+(k.val:I)-1
instance (g : S→ℕ) (x : S) (a : I) : Decidable (sees g x a) := by unfold sees; infer_instance

inductive Guide
  | forward | backward | rod (x y : S)
  deriving DecidableEq, Repr

def legal (g : S→ℕ) (i j : I) : Guide→Prop
  | .forward => j=i+1
  | .backward => i=j+1
  | .rod x y => sees g x i ∧ sees g y j ∧ (x=y ∨ x=y+1 ∨ y=x+1) ∧ steps i j≤8

instance (g : S→ℕ) (i j : I) (c : Guide) : Decidable (legal g i j c) := by cases c <;> unfold legal <;> infer_instance

def cost (i j : I) : Guide→ℚ
  | .forward => arcTurnCap-Bridge.Receiver.BridgeLeaf.Window.wrap i j
  | .backward => Bridge.Receiver.BridgeLeaf.Window.wrap j i
  | .rod x y => turnLimit (decide (x≠y))-Bridge.Receiver.BridgeLeaf.Window.wrap i j

def Feasible (g : S→ℕ) : Prop :=
  ∃ u : I→ℝ,∀ i j c,legal g i j c → u j-u i≤(cost i j c:ℝ)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}
variable {g : S→ℕ}

private theorem near_owner (K : CanonicalDisk A hb g) (x : S) (v : ℕ)
    (cap : ∀ j,g j≤5) (small : v≤wordAt g K.symmetry x) :
    K.label (ownerSlot («prefix» (wordAt g K.symmetry) x+(v:I)))∈neighbors A.labels.1 (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)) := by
  let h := wordAt g K.symmetry
  let o := «prefix» h x+(v:I)
  have sep := (by decide : ∀ x : S,∀ i : I,DiskCovering.N29.Lower.Residual.Receiver.shell x≠ownerSlot i) x o
  have use {z : Finset (Fin 29)} (hz : z∈sourceGraph h) (a : DiskCovering.N29.Lower.Residual.Receiver.shell x∈z) (b : ownerSlot o∈z) :
      K.label (ownerSlot o)∈neighbors A.labels.1 (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)) :=
    adjacent_of_face (K.faces _ hz) (K.label.injective.ne sep) (Finset.mem_image_of_mem _ a) (Finset.mem_image_of_mem _ b)
  rcases lt_or_eq_of_le small with lt|eq
  · have cv : v<17 := by have b := cap (action K.symmetry x); change v<g (action K.symmetry x) at lt; omega
    let t : I := ⟨v,cv⟩
    have val : (v:I)=t := Fin.ext (Nat.mod_eq_of_lt cv)
    apply use (z:=centerSide x o) _ (by simp [centerSide]) (by simp [centerSide])
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,by simp only [o,val]⟩⟩
  · apply use (z:=centerEdge x o) _ (by simp [centerEdge]) (by simp [centerEdge])
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by rw [show o=«prefix» h x+(h x:I) by simp only [o,eq,h]]⟩

private theorem shell_neighbor (K : CanonicalDisk A hb g) (x : S) :
    K.label (DiskCovering.N29.Lower.Residual.Receiver.shell (x+1))∈neighbors A.labels.1 (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)) := by
  let h := wordAt g K.symmetry
  let t := «prefix» h x+(h x:I)
  have src : centerEdge x t∈sourceGraph h := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun j : S => centerEdge j («prefix» h j+(h j:I))) (Finset.mem_univ x)))
  have ne := (by decide : ∀ j : S,DiskCovering.N29.Lower.Residual.Receiver.shell j≠DiskCovering.N29.Lower.Residual.Receiver.shell (j+1)) x
  exact adjacent_of_face (K.faces _ src) (K.label.injective.ne ne)
    (Finset.mem_image_of_mem _ (by simp [centerEdge])) (Finset.mem_image_of_mem _ (by simp [centerEdge]))

private theorem reached (K : CanonicalDisk A hb g) (cap : ∀ j,g j≤5) {x : S} {a : I}
    (h : sees (wordAt g K.symmetry) x a) :
    reaches A (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint K.symmetry.1 K.shift a)) := by
  let w := wordAt g K.symmetry
  obtain ⟨k,lt,whereAt⟩ := h
  let v := k.val-1
  have le : v≤w x := by change k.val≤w x+1 at lt; dsimp [v]; omega
  let o := «prefix» w x+(v:I)
  have nb := near_owner K x v cap le
  change K.label (ownerSlot o)∈_ at nb
  rw [K.rim] at nb
  have which : o=a ∨ o=a+1 := by
    rw [whereAt]
    by_cases zero : k.val=0
    · right; simp [o,v,w,zero]
    · left
      have eq : v+1=k.val := by dsimp [v];omega
      rw [←eq,Nat.cast_succ]; dsimp only [o,w]; abel
  have physical := (by decide : ∀ f s a o, o=a ∨ o=a+1 →
      outerAt f s o=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s a ∨ Bridge.Receiver.BridgeLeaf.Window.next17 (outerAt f s o)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s a) K.symmetry.1 K.shift a o which
  rcases physical with eq|eq
  · exact Or.inl (eq ▸ nb)
  · exact Or.inr ⟨_,(Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm _).trans (congrArg (finCongr hb.symm) eq),nb⟩

/-- Every canonical source row inherits an actual signed solution to
the original marked_shell_words.retained constraints. Both six- and
eight-rod branches read the real shell and rim labels; the reflection
changes the signed lift and the wrapping integer together. -/
theorem physical (K : CanonicalDisk A hb g) (cap : ∀ j,g j≤5)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Feasible (wordAt g K.symmetry) := by
  let f := K.symmetry.1
  let s := K.shift
  let t := Bridge.Receiver.BridgeLeaf.Window.turn A hb
  let u := lift t f s
  have eq (i j : I) :
      arc u i j=liftDiff A.turns (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j)) := by
    rw [Bridge.Receiver.BridgeLeaf.Window.delta]; exact lift_arc t f s i j
  have non (i j : I) : 0≤arc u i j := by
    rw [eq,Bridge.Receiver.BridgeLeaf.Window.delta]; exact Bridge.Receiver.BridgeLeaf.Window.nonnegative (D:=A) (hb:=hb) _ _
  have upper (i j : I) : arc u i j≤(steps i j:ℝ)*(arcTurnCap:ℝ) := by
    rw [eq]
    simpa only [Bridge.Receiver.BridgeLeaf.Window.castStep,step_count] using lifted_step_bound A.arcs
      (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j))
  refine ⟨u,fun i j c ok => ?_⟩
  cases c with
  | forward =>
    change j=i+1 at ok
    subst j
    have H := upper i (i+1)
    rw [(by decide : ∀ i : I,steps i (i+1)=1) i] at H
    dsimp [arc,cost] at H ⊢; push_cast; norm_num at H; linarith only [H]
  | backward =>
    change i=j+1 at ok
    subst i
    have H := non j (j+1)
    dsimp only [arc,cost] at H ⊢; linarith only [H]
  | rod x y =>
    obtain ⟨sx,sy,close,span⟩ := ok
    let w := decide (x≠y)
    have cut : (steps (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j)):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit w:ℝ) := by
      rw [Bridge.Receiver.BridgeLeaf.Window.castStep,step_count]
      have B : (steps i j:ℝ)≤8 := by exact_mod_cast span
      cases w <;> norm_num [turnLimit,arcTurnCap] <;> linarith only [B]
    have adj (x y : S) (near : x=y ∨ x=y+1 ∨ y=x+1) :
        if decide (x≠y) then K.label (DiskCovering.N29.Lower.Residual.Receiver.shell y)∈neighbors A.labels.1 (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x))
        else K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)=K.label (DiskCovering.N29.Lower.Residual.Receiver.shell y) := by
      rcases near with rfl|rfl|rfl
      · simp
      · have ne := (by decide : ∀ j : S,j+1≠j) y
        simp [ne]
        exact mem_neighbors.mpr (by rw [Finset.pair_comm]; exact mem_neighbors.mp (shell_neighbor K y))
      · have ne := (by decide : ∀ j : S,j≠j+1) x
        simp [ne]
        exact shell_neighbor K x
    have rod : arc u i j<(turnLimit w:ℝ) := by
      rw [eq]
      have a : reaches A (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell x)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s i)) := reached K cap sx
      have b : reaches A (K.label (DiskCovering.N29.Lower.Residual.Receiver.shell y)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s j)) := reached K cap sy
      cases hf : f with
      | false =>
        simp only [first,last,hf,Bool.false_eq_true,ite_false] at cut a b ⊢
        exact physical_short_turn A hc hu w (adj x y close) a b cut
      | true =>
        have swap : decide (y≠x)=w := by simp [w,eq_comm]
        have link := adj y x (by rcases close with h|h|h; exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        rw [swap] at link
        simp only [first,last,hf,ite_true] at cut a b ⊢
        exact physical_short_turn A hc hu w link b a cut
    dsimp only [arc,cost,w] at rod ⊢
    push_cast
    linarith only [rod]

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census
