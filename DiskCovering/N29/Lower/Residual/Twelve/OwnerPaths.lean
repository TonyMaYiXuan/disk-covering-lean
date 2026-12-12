module

public import DiskCovering.N29.Lower.Residual.OrderedPathCaps
public import DiskCovering.N29.Lower.Residual.Twelve.OwnerFaces
public import DiskCovering.N29.Lower.Residual.Twelve.Feasible

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17 (bound margin scale)
open Bridge.Receiver.BridgeLeaf (Slot liftDiff lifted_short_of_rod lifted_step_bound steps)
open DiskCovering.N29.Lower.Residual.Receiver (route)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev Site := Fin 26
def O (i : Slot) : Site := ⟨i.val,by omega⟩
def V (i : S) : Site := ⟨17+i.val,by omega⟩
def os (w : Slot→ℕ) (i : Slot) : Finset Site := {V (cursor w (i.val+1):S),O i,O (i+1)}
def ss (w : Slot→ℕ) (i : Slot) (h : ℕ) : Finset Site :=
  let e : S := ((cursor w i.val+h:ℕ):S)
  {V e,V (e+1),O i}
def graph (w : Slot→ℕ) : Finset (Finset Site) :=
  Finset.univ.image (os w) ∪ Finset.univ.biUnion (fun i : Slot => (Finset.range (w i-1)).image (ss w i))
def adjacent (w : Slot→ℕ) (x y : Site) := ∃ f∈graph w,x∈f ∧ y∈f
instance (w : Slot→ℕ) (x y : Site) : Decidable (adjacent w x y) := by unfold adjacent;infer_instance

def depth (g : ℕ) : Fin 4 := ((g/26^4:ℕ):Fin 4)
def point (g k : ℕ) : Site := ((g/26^k:ℕ):Site)
def touches (i : Slot) (x : Site) := x=O i ∨ x=O (i+1)
instance (i : Slot) (x : Site) : Decidable (touches i x) := by unfold touches;infer_instance

def pathOK (w : Slot→ℕ) (i j : Slot) (g : ℕ) :=
  touches i (point g 0) ∧ touches j (point g (depth g).val) ∧
  (∀ k : Fin (depth g).val,adjacent w (point g k.val) (point g (k.val+1))) ∧
  (steps i j:ℚ)*arcTurnCap<1-bound (depth g)
instance (w : Slot→ℕ) (i j : Slot) (g : ℕ) : Decidable (pathOK w i j g) := by unfold pathOK;infer_instance

def legal (w : Slot→ℕ) (i j : Slot) (c : ℕ) : Prop :=
  if c=0 then j=i+1 else if c=1 then i=j+1 else pathOK w i j (c-2)
instance (w : Slot→ℕ) (i j : Slot) (c : ℕ) : Decidable (legal w i j c) := by unfold legal;infer_instance
def price (i j : Slot) (c : ℕ) : ℚ :=
  if c=0 then arcTurnCap-Bridge.Receiver.BridgeLeaf.Window.wrap i j else if c=1 then Bridge.Receiver.BridgeLeaf.Window.wrap j i else bound (depth (c-2))-Bridge.Receiver.BridgeLeaf.Window.wrap i j
def Feasible (w : Slot→ℕ) := ∃ u : Slot→ℝ,∀ i j c,legal w i j c → u j-u i≤(price i j c:ℝ)


variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def label (K : CanonicalAnnulus Y) (x : Site) : Fin n :=
  if h : x.val<17 then K.o ⟨x.val,h⟩ else K.s ⟨x.val-17,by omega⟩
theorem owner (K : CanonicalAnnulus Y) (i : Slot) : label K (O i)=K.o i := by simp [label,O,i.isLt]
theorem shell (K : CanonicalAnnulus Y) (i : S) : label K (V i)=K.s i := by simp [label,V]
theorem original (K : CanonicalAnnulus Y) {f : Finset Site} (hit : f∈graph K.w) :
    f.image (label K)∈A.labels.1 := by
  rcases Finset.mem_union.mp hit with o|s
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp o
    simpa only [os,Finset.image_insert,Finset.image_singleton,owner,shell] using K.faces.1 i
  · obtain ⟨i,_,inset⟩ := Finset.mem_biUnion.mp s
    obtain ⟨j,small,rfl⟩ := Finset.mem_image.mp inset
    simpa only [ss,Finset.image_insert,Finset.image_singleton,owner,shell] using K.faces.2 i j (Finset.mem_range.mp small)

private theorem rail (K : CanonicalAnnulus Y) (hc : covers n d r) {x y : Site} (edge : adjacent K.w x y) :
    length (vsub (d (label K x)) (d (label K y)))≤2*r := by
  obtain ⟨f,hf,hx,hy⟩ := edge
  by_cases eq : label K x=label K y
  · simp [eq,length,vsub,sqNorm]; linarith only [hc.1]
  · exact edge_length A hc (B18.Classification.Eighteen.Chord.adjacent_of_face (original K hf) eq
      (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy))

theorem tip (K : CanonicalAnnulus Y) (hc : covers n d r) {i : Slot} {x : Site} (h : touches i x) :
    let a := K.action
    length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i))) (d (label K x)))≤r := by
  obtain ⟨o,which,rfl⟩ : ∃ o : Slot,(o=i ∨ o=i+1) ∧ x=O o := by
    rcases h with eq|eq
    · exact ⟨i,Or.inl rfl,eq⟩
    · exact ⟨i+1,Or.inr rfl,eq⟩
  dsimp only
  rw [owner]
  have cases := (by decide : ∀ a : OwnerAction,∀ i o : Slot,o=i ∨ o=i+1 →
    own a o=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i ∨ Bridge.Receiver.BridgeLeaf.Window.next17 (own a o)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i) K.action i o which
  let z := finCongr hb.symm (own K.action o)
  have c := A.arcs.closed_arcs
  rcases cases with eq|eq
  · rw [←eq];exact length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc (c.cell_at z ⟨le_rfl,c.2.1 z⟩))
  · rw [←eq,←Bridge.Receiver.BridgeLeaf.Window.castNext,←c.switch_next]
    exact length_le_radius_of_sqDist_le hc.1 (c.switch_incidence hc z).2.2

private theorem capped (K : CanonicalAnnulus Y) (hc : covers n d r) {i j : Slot} {g : ℕ}
    (H : pathOK K.w i j g) :
    let a := K.action
    let u := fun b => arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 b))
    length (vsub (u i) (u j))≤(scale (depth g):ℝ)*r := by
  let a := K.action
  let u := fun b => arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 b))
  let x := fun k => d (label K (point g k))
  have walk (k : ℕ) (le : k≤(depth g).val) : length (vsub (u i) (x k))≤(2*(k:ℝ)+1)*r := by
    induction k with
    | zero => simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul] using tip K hc H.1
    | succ k ih =>
      have first := ih (by omega)
      have step := rail K hc (H.2.2.1 ⟨k,by omega⟩)
      have tri := length_vsub_triangle (u i) (x k) (x (k+1))
      change length (vsub (x k) (x (k+1)))≤2*r at step
      push_cast;linarith only [tri,step,first]
  have endp := tip K hc H.2.1
  change length (vsub (u j) (x (depth g).val))≤r at endp
  rw [length_vsub_swap] at endp
  have tri := length_vsub_triangle (u i) (x (depth g).val) (u j)
  change length (vsub (u i) (u j))≤_
  unfold scale;push_cast;linarith only [tri,endp,walk _ le_rfl]

private theorem hops : ∀ f s i j,steps (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)=steps i j := by decide

def originalTurn (K : CanonicalAnnulus Y) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift (Bridge.Receiver.BridgeLeaf.Window.turn A hb) K.action.1 K.action.2

theorem physical_edges (K : CanonicalAnnulus Y) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∀ i j c,legal K.w i j c → originalTurn K j-originalTurn K i≤(price i j c:ℝ) := by
  let f := K.action.1
  let s := K.action.2
  let u := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift (Bridge.Receiver.BridgeLeaf.Window.turn A hb) f s
  have diff (i j : Slot) : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j=
      liftDiff A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)) := by
    rw [Bridge.Receiver.BridgeLeaf.Window.delta];exact DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _
  have pos (i j : Slot) : 0≤DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j := by
    rw [diff,Bridge.Receiver.BridgeLeaf.Window.delta]
    exact Bridge.Receiver.BridgeLeaf.Window.nonnegative (hb:=hb) _ _
  have upper (i j : Slot) : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u i j≤(steps i j:ℝ)*(arcTurnCap:ℝ) := by
    rw [diff];simpa only [Bridge.Receiver.BridgeLeaf.Window.castStep,hops] using lifted_step_bound A.arcs
      (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j))
  intro i j c H
  change u j-u i≤_
  by_cases z : c=0
  · have eq : j=i+1 := by simpa only [legal,ite_eq_left z] using H
    subst j
    have up := upper i (i+1)
    rw [(by decide : ∀ i : Slot,steps i (i+1)=1) i] at up
    simp only [price,ite_eq_left z,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at up ⊢;push_cast at up ⊢;linarith only [up]
  by_cases one : c=1
  · have eq : i=j+1 := by simpa only [legal,ite_eq_right z,ite_eq_left one] using H
    subst i
    have lo := pos j (j+1)
    simp only [price,ite_eq_right z,ite_eq_left one,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at lo ⊢;linarith only [lo]
  have route : pathOK K.w i j (c-2) := by simpa only [legal,ite_eq_right z,ite_eq_right one] using H
  let h := depth (c-2)
  have cut : (steps (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)):ℝ)*
      (arcTurnCap:ℝ)<1-(bound h:ℝ) := by rw [Bridge.Receiver.BridgeLeaf.Window.castStep,hops];exact_mod_cast route.2.2.2
  have ends := capped K hc route
  change length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s i)))
    (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint f s j))))≤(scale h:ℝ)*r at ends
  have len : length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)))
      (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j))))≤(scale h:ℝ)*r := by
    cases e : f
    · simpa only [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,e,Bool.false_eq_true,ite_false] using ends
    · rw [length_vsub_swap];simpa only [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,e,ite_true] using ends
  have range : ∀ k : Fin 4,0≤bound k ∧ bound k≤1/2 := by decide +kernel
  have rod := lifted_short_of_rod A hu (scale h) (bound h)
    (by exact_mod_cast (range h).1)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 (range h).2)
    cut len (margin h)
  rw [←diff] at rod
  simp only [price,ite_eq_right z,ite_eq_right one,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc] at rod ⊢
  push_cast;linarith only [rod]


theorem physical (K : CanonicalAnnulus Y) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Feasible K.w :=
  ⟨originalTurn K,physical_edges K hc hu⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17
