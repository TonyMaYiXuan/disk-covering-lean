module

public import DiskCovering.N29.Lower.B16.WideFloyd
public import DiskCovering.N29.Lower.B16.RingDegree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcTurnCap positiveOwners)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide OwnerAnnulus.Sixteen.Wide.Arcs
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open Residual.Bridge.Receiver.BridgeLeaf (steps rodCount turnLimit lifted_short_of_rod trigMargin)
variable {k:ℕ} [NeZero k]

def present (g:Fin k→ℕ) (x y:Fin k) (i j:O):Prop:=
  turnLimit true<(steps i j:ℚ)*arcTurnCap ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit true ∧
    ((touches g x i ∧ touches g y j) ∨ (touches g y i ∧ touches g x j))
instance (g:Fin k→ℕ) (x y:Fin k) (i j:O):Decidable (present g x y i j):=by unfold present;infer_instance

def initialWith (g:Fin k→ℕ) (x y:Fin k) (i j:O) :=
  if present g x y i j then min (initial g i j) (turnLimit true-OwnerAnnulus.Sixteen.Window.wrap i j) else initial g i j
def matrixWith (g:Fin k→ℕ) (x y:Fin k):Matrix16:=
  (List.finRange 16).foldl relax (Vector.ofFn fun i=>Vector.ofFn (initialWith g x y i))
def feasibleWith (g:Fin k→ℕ) (x y:Fin k):Bool:=decide (∀ i:O,0≤((matrixWith g x y).get i).get i)
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}
variable {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}

theorem local_bound (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ))
    {x y:Fin k} (ed:v (W.perm y)∈neighbors D.labels.1 (v (W.perm x))) :
    ∀ i j:O,phase W j-phase W i≤(initialWith W.g x y i j:ℝ):=by
  have hr:=M.covering.1
  let B:=W.drawing
  have connect:OwnerAnnulus.Sixteen.Wide.Arcs.dist (B.inner x) (B.inner y)≤2*r:=by
    change length (vsub (W.drawing.inner x) (W.drawing.inner y))≤2*r
    rw [W.inner,W.inner];exact edge_length D M.covering ed
  have rod {x y:Fin k} {i j:O} (a:touches W.g x i) (b:touches W.g y j) (bond:OwnerAnnulus.Sixteen.Wide.Arcs.dist (B.inner x) (B.inner y)≤2*r):
      OwnerAnnulus.Sixteen.Wide.Arcs.dist (B.hand i) (B.hand j)≤(rodCount true:ℝ)*r:=by
    have one:=hand_near B hr a;have two:=hand_near B hr b
    dsimp only [OwnerAnnulus.Sixteen.Wide.Arcs.dist] at bond one two
    norm_num [OwnerAnnulus.Sixteen.Wide.Arcs.dist,rodCount]
    linarith only [one,two,bond,length_vsub_triangle (B.hand i) (B.inner x) (B.inner y),
      length_vsub_triangle (B.hand i) (B.inner y) (B.hand j),length_vsub_swap (B.hand j) (B.inner y)]
  let Valid:=fun B:Matrix16=>∀ i j,phase W j-phase W i≤((B.get i).get j:ℝ)
  have start:Valid (Vector.ofFn fun i=>Vector.ofFn (initialWith W.g x y i)):=by
    intro i j
    simp only [get_fn,initialWith]
    by_cases h:present W.g x y i j
    · simp only [ite_eq_left h,Rat.cast_min,le_min_iff]
      refine ⟨initial_bound W hr hu i j,?_⟩
      obtain ⟨_,upper,inside⟩:=h
      have rail:OwnerAnnulus.Sixteen.Wide.Arcs.dist (B.hand i) (B.hand j)≤(rodCount true:ℝ)*r:=by
        rcases inside with ⟨p,q⟩|⟨p,q⟩
        · exact rod p q connect
        · apply rod p q;simpa only [OwnerAnnulus.Sixteen.Wide.Arcs.dist,length_vsub_swap (B.inner y) (B.inner x)] using connect
      change length (vsub (W.drawing.hand i) (W.drawing.hand j))≤_ at rail
      rw [physical_hand,physical_hand] at rail
      have br:(steps (slotAt W i) (slotAt W j):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit true:ℝ):=by rw [arity];exact_mod_cast upper
      have bound:=lifted_short_of_rod D hu (rodCount true) (turnLimit true)
        (by norm_num [turnLimit]) (by norm_num [turnLimit]) br rail (trigMargin true)
      rw [delta] at bound;push_cast;linarith only [bound]
    · simpa only [ite_eq_right h] using initial_bound W hr hu i j
  intro i j;simpa only [get_fn] using start i j

theorem under_chord (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ))
    {x y:Fin k} (ed:v (W.perm y)∈neighbors D.labels.1 (v (W.perm x))) :
    feasibleWith W.g x y=true:=by
  let Valid:=fun B:Matrix16=>∀ i j,phase W j-phase W i≤((B.get i).get j:ℝ)
  have start:Valid (Vector.ofFn fun i=>Vector.ofFn (initialWith W.g x y i)):=by
    intro i j;simpa only [get_fn] using local_bound W M hu ed i j
  have loop (xs:List O) (B:Matrix16) (h:Valid B):Valid (xs.foldl relax B):=by
    induction xs generalizing B with
    | nil=>exact h
    | cons a xs ih=>
      apply ih;intro i j;simp only [relax,get_fn,Rat.cast_min,Rat.cast_add]
      exact le_min (h i j) (by linarith only [h i a,h a j])
  have all:Valid (matrixWith W.g x y):=loop _ _ start
  apply decide_eq_true;intro i;have h:=all i i;rw [sub_self] at h;exact_mod_cast h
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow
