module

public import DiskCovering.N29.Lower.Residual.Nine.EarNetwork

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot liftDiff lifted_short_of_rod lifted_step_bound steps)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17 DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17 Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

def links (w : Slot→ℕ) (x y : Site) : Prop := ∃ f∈annulus w,x∈f ∧ y∈f
instance (w : Slot→ℕ) (x y : Site) : Decidable (links w x y) := by unfold links;infer_instance

def path (w : Slot→ℕ) (i j : Slot) (g : ℕ) :=
  touches i (point g 0) ∧ touches j (point g (depth g).val) ∧
  (∀ k : Fin (depth g).val,links w (point g k.val) (point g (k.val+1))) ∧
  (steps i j:ℚ)*arcTurnCap<1-bound (depth g)
instance (w : Slot→ℕ) (i j : Slot) (g : ℕ) : Decidable (path w i j g) := by unfold path;infer_instance

def lawful (w : Slot→ℕ) (i j : Slot) (c : ℕ) : Prop :=
  if c=0 then j=i+1 else if c=1 then i=j+1 else path w i j (c-2)
instance (w : Slot→ℕ) (i j : Slot) (c : ℕ) : Decidable (lawful w i j c) := by unfold lawful;infer_instance
def Possible (w : Slot→ℕ) := ∃ u : Slot→ℝ,∀ i j c,lawful w i j c → u j-u i≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j c:ℝ)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {B : Placed A Q hb P hs}

private theorem rail (K : Canonical B) (hc : covers n d r) {x y : Site} (edge : links K.w x y) :
    length (vsub (d (K.label x)) (d (K.label y)))≤2*r := by
  obtain ⟨f,hf,hx,hy⟩ := edge
  by_cases eq : K.label x=K.label y
  · simp [eq,length,vsub,sqNorm]; linarith only [hc.1]
  · exact edge_length A hc (B18.Classification.Eighteen.Chord.adjacent_of_face (K.faces hf) eq
      (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy))

private theorem capped (K : Canonical B) (hc : covers n d r) {i j : Slot} {g : ℕ}
    (H : path K.w i j g) :
    let a := K.action
    let u := fun b => arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 b))
    length (vsub (u i) (u j))≤(scale (depth g):ℝ)*r := by
  let a := K.action
  let u := fun b => arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 b))
  let x := fun k => d (K.label (point g k))
  have walk (k : ℕ) (le : k≤(depth g).val) : length (vsub (u i) (x k))≤(2*(k:ℝ)+1)*r := by
    induction k with
    | zero => simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul] using K.leg hc H.1
    | succ k ih =>
      have first := ih (by omega)
      have step := rail K hc (H.2.2.1 ⟨k,by omega⟩)
      have tri := length_vsub_triangle (u i) (x k) (x (k+1))
      change length (vsub (x k) (x (k+1)))≤2*r at step
      push_cast;linarith only [tri,step,first]
  have endp := K.leg hc H.2.1
  change length (vsub (u j) (x (depth g).val))≤r at endp
  rw [length_vsub_swap] at endp
  have tri := length_vsub_triangle (u i) (x (depth g).val) (u j)
  change length (vsub (u i) (u j))≤_
  unfold scale;push_cast;linarith only [tri,endp,walk _ le_rfl]

private theorem hops : ∀ f s i j,steps (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)=steps i j := by decide

def turns (K : Canonical B) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift (Bridge.Receiver.BridgeLeaf.Window.turn A hb) K.action.1 K.action.2

theorem Canonical.path_bounds (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∀ i j c,lawful K.w i j c → turns K j-turns K i≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j c:ℝ) := by
  let f := K.action.1
  let s := K.action.2
  let u := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift (Bridge.Receiver.BridgeLeaf.Window.turn A hb) f s
  have diff (i j : Slot) : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j=
      liftDiff A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)) := by
    rw [Bridge.Receiver.BridgeLeaf.Window.delta];exact DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _
  have pos (i j : Slot) : 0≤DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j := by
    rw [diff,Bridge.Receiver.BridgeLeaf.Window.delta]
    exact Bridge.Receiver.BridgeLeaf.Window.nonnegative (D:=A) (hb:=hb) _ _
  have upper (i j : Slot) : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j≤(steps i j:ℝ)*(arcTurnCap:ℝ) := by
    rw [diff];simpa only [Bridge.Receiver.BridgeLeaf.Window.castStep,hops] using lifted_step_bound A.arcs
      (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j))
  intro i j c H
  change u j-u i≤_
  by_cases z : c=0
  · have eq : j=i+1 := by simpa only [lawful,ite_eq_left z] using H
    subst j
    have up := upper i (i+1)
    rw [(by decide : ∀ i : Slot,steps i (i+1)=1) i] at up
    simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price,ite_eq_left z,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at up ⊢;push_cast at up ⊢;linarith only [up]
  by_cases one : c=1
  · have eq : i=j+1 := by simpa only [lawful,ite_eq_right z,ite_eq_left one] using H
    subst i
    have lo := pos j (j+1)
    simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price,ite_eq_right z,ite_eq_left one,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at lo ⊢;linarith only [lo]
  have route : path K.w i j (c-2) := by simpa only [lawful,ite_eq_right z,ite_eq_right one] using H
  let h := depth (c-2)
  have cut : (steps (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)):ℝ)*
      (arcTurnCap:ℝ)<1-(bound h:ℝ) := by rw [Bridge.Receiver.BridgeLeaf.Window.castStep,hops];exact_mod_cast route.2.2.2
  have ends := capped K hc route
  have len : length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)))
      (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j))))≤(scale h:ℝ)*r := by
    change length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s i)))
      (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s j))))≤(scale h:ℝ)*r at ends
    cases e : f
    · simpa only [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,e,Bool.false_eq_true,ite_false] using ends
    · rw [length_vsub_swap]
      simpa only [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,e,ite_true] using ends
  have range (k : Fin 4) : 0≤bound k ∧ bound k≤1/2 := by
    fin_cases k <;> norm_num [bound,Matrix.cons_val]
  have rod := lifted_short_of_rod A hu (scale h) (bound h)
    (by exact_mod_cast (range h).1)
    (by
      have b := (Rat.cast_le (K:=ℝ)).2 (range h).2
      push_cast at b
      exact b) cut len (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.margin h)
  rw [←diff] at rod
  simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price,ite_eq_right z,ite_eq_right one,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at rod ⊢
  push_cast;linarith only [rod]


theorem Canonical.windows (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Possible K.w :=
  ⟨turns K,K.path_bounds hc hu⟩


end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
