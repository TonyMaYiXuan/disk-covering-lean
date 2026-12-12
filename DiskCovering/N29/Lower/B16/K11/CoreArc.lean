module

public import DiskCovering.N29.Lower.B16.K11.CoreCut
public import DiskCovering.N29.Lower.B16.K11.ShiftSources
public import DiskCovering.N29.Lower.Residual.Bridge.Turns

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

abbrev Shell := Fin 11
abbrev Anchor := Fin 16

def pair (w : Shell→Nat) (j : Shell) (u : Anchor) : Prop :=
  DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j ∈ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.faces w) u 1

instance (w : Shell→Nat) (j : Shell) (u : Anchor) : Decidable (pair w j u) := by
  unfold pair
  infer_instance

def apart (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.T) (u v : Anchor) : Prop :=
  u<v ∧ Residual.Bridge.Receiver.BridgeLeaf.turnLimit true ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.lower m u v ∧
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.upper m u v < 1-Residual.Bridge.Receiver.BridgeLeaf.turnLimit true

instance (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.T) (u v : Anchor) : Decidable (apart m u v) := by
  unfold apart
  infer_instance

def forbidden (w : Shell→Nat) (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.T) (j k : Shell) : Prop :=
  ∃ u v : Anchor,apart m u v ∧ ((pair w j u ∧ pair w k v) ∨ (pair w k u ∧ pair w j v))

instance (w : Shell→Nat) (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.T) (j k : Shell) : Decidable (forbidden w m j k) := by
  unfold forbidden
  infer_instance

def edge (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (back : Bool) (start j k : Shell) : Prop :=
  SignedCore.Cut.seen s (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back start j))
    (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin back start k))

instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (back : Bool) (start j k : Shell) : Decidable (edge s back start j k) := by
  unfold edge
  infer_instance

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

attribute [local irreducible] DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.faces in
set_option maxHeartbeats 450000 in
theorem sound (Z : Placed W w b a) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape}
    (T : SignedCore.Cut.Chart (Z.z∘inn) s r) (j k : Shell)
    (cut : forbidden w (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.pass (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.short w) 1) j k) : ¬edge s T.back T.start j k := by
  rintro ⟨f,first,last⟩
  obtain ⟨u,v,⟨ord,lo,hi⟩,sides⟩ := cut
  obtain ⟨C⟩ := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.circle Z.order
  let c : ℝ := Residual.Bridge.Receiver.BridgeLeaf.turnLimit true
  have windows := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.window C Z.seams Z.faceCost (fun i => ⟨Z.order.nonnegative i,Z.order.capped i⟩) hr cap 1 u v
  have bot : c≤C.turn v-C.turn u := ((Rat.cast_le (K:=ℝ)).2 lo).trans windows.1
  have high := (Rat.cast_lt (K:=ℝ)).2 hi
  push_cast at high
  have top : C.turn v-C.turn u<1-c := windows.2.trans_lt high
  have lengthEdge : length (vsub (Z.z (inn j)) (Z.z (inn k)))≤2*r := by
    apply length_le_of_sq_le (by positivity)
    have H := T.leg f _ _ first last
    rw [←T.shell j,←T.shell k] at H
    change sqDist (Z.z (inn j)) (Z.z (inn k)) ≤ _ at H
    change sqDist (Z.z (inn j)) (Z.z (inn k)) ≤ _
    nlinarith only [H]
  have chain (p q : Shell) (step : length (vsub (Z.z (inn p)) (Z.z (inn q))) ≤ 2*r)
      (left : pair w p u) (right : pair w q v) :
      length (vsub (Z.z (anchor u)) (Z.z (anchor v)))≤8*r := by
    unfold pair at left right
    have U := @DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach_rod Z.z w r Z.seams Z.faceCost hr u 1 (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite p) left
    have V := @DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach_rod Z.z w r Z.seams Z.faceCost hr v 1 (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite q) right
    rw [length_vsub_swap] at V
    have L := length_vsub_triangle (Z.z (anchor u)) (Z.z (inn p)) (Z.z (inn q))
    have R := length_vsub_triangle (Z.z (anchor u)) (Z.z (inn q)) (Z.z (anchor v))
    change length (vsub (Z.z (anchor u)) (Z.z (inn p)))≤_ at U
    change length (vsub (Z.z (inn q)) (Z.z (anchor v)))≤_ at V
    norm_num at U V
    linarith only [L,R,U,V,step]
  have actual : length (vsub (boundaryPoint (C.turn u)) (boundaryPoint (C.turn v)))≤8*r := by
    rw [←C.points,←C.points]
    rcases sides with ⟨lp,rp⟩|⟨lp,rp⟩
    · exact chain j k lengthEdge lp rp
    · exact chain k j (by rw [length_vsub_swap];exact lengthEdge) lp rp
  have forward := C.forward u v ord.le
  have H := Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 8 (Root.cap:ℝ) c r (C.turn u) (C.turn v)
    (by norm_num [c,Residual.Bridge.Receiver.BridgeLeaf.turnLimit]) (by norm_num [c,Residual.Bridge.Receiver.BridgeLeaf.turnLimit]) cap
    forward.1 forward.2 top actual (Residual.Bridge.Receiver.BridgeLeaf.trigMargin true)
  exact (not_lt_of_ge bot) H

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc
