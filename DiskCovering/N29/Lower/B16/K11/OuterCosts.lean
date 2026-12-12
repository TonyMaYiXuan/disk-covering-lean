module

public import DiskCovering.N29.Lower.B16.K11.ShiftFaces
public import DiskCovering.N29.Lower.B16.K11.Crossed
meta import DiskCovering.N29.Lower.B16.K11.ShiftFaces
meta import DiskCovering.N29.Lower.B16.K11.Crossed

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open Geometry.Basic (sqNorm vadd vsub)
open Geometry.Circle (mirror)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}
def span (w : S→Nat) (z : Node→Point) (j : O) :=sqDist (z (anchor j)) (z (apex w j))
def edgeSq (z : Node→Point) (j : O) :=sqDist (z (own j)) (z (own (j+1)))
def affine (w : S→Nat) (z : Node→Point) (j : O) :=
  DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (z (anchor j)) (z (apex w j)) (z (own j)) (z (own (j+1)))+(49/10)*sqDist (z (anchor j)) (z (own j))
structure Charges (w : S→Nat) (z : Node→Point) (r : ℝ) : Prop where
  average : (∑ j,span w z j)<16*(647/125)*r^2
  localSide : ∀ j,∀ h : ℝ,0<h → span w z j+(1+1/(2*h))*edgeSq z j≤(5+2*h+2/h)*r^2
  localAffine : ∀ j,affine w z j≤(59/10)*r^2
  central : ∀ p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Port,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.raw p (z∘inn)≤(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p:ℝ)*r^2

theorem shell_ports (Z : Placed W w b a) (ports : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Physical v rfl d r) (p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Port) :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.raw p (Z.z∘inn)≤(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.den p:ℝ)*r^2:=by
  obtain ⟨t,c,ord⟩:=W.circle
  let x:=fun j=>d (v j)
  obtain ⟨e,s,h⟩:=(by native_decide : ∀ (a t : S) (b c : Bool),∃ (e : Bool) (s : S),∀ j : S,
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t c (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin e s j) a t b c
  have eq : Z.z∘inn=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b ∘ (x∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin e s):=by
    funext j;change Z.z (center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j))=_
    rw [Z.sites,sourceLabel,label_shell,lab_shell,ord,h];rfl
  obtain ⟨e',s',comp⟩:=(by native_decide : ∀ (b e : Bool) (s : S),∃ (t : Bool) (u : S),∀ j : S,
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin e s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b 0 j)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin t u j) b e s
  have same : (x∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin e s)∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b 0=x∘DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin e' s':=by
    funext j;simp only [Function.comp_apply,comp]
  rw [eq,←DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.reindex p b 0,same]
  exact ports p e' s'

theorem charged (A : Full D Q v o) (Y : Measured A) (auto : Autonomous d m r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (stamp : Stamp w b a) (same : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) (Z : Placed W w b a) (ports : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Physical v rfl d r) :
    Charges w Z.z r:=by
  let e:=addr W w b a
  have third (j : O) : Z.z (apex w j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (A.third (e j))):=by
    rw [apex,inn,Z.sites,←actual_third A auto W none w b a stamp same]
  have first (j : O) : Z.z (own j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then cycleNext (e j) else e j))):=by
    rw [own,Z.sites,(owner_ends W w b a j).1]
  have last (j : O) : Z.z (own (j+1))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then e j else cycleNext (e j)))):=by
    rw [own,Z.sites,(owner_ends W w b a j).2]
  have cost (j : O) : span w Z.z j=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.leg A (e j):=by
    rw [span,Z.hands,third,dist_orient]
  have pay (j : O):=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.prices A Y M coarse cap hb (e j)
  have apart (j : O) : edgeSq Z.z j=sqDist (d (D.owner (e j))) (d (D.owner (cycleNext (e j)))):=by
    rw [edgeSq,first,last,dist_orient];cases b <;> first | rfl | exact sqDist_swap _ _
  refine ⟨?_,fun j h hp=>by rw [cost,apart];exact (pay j).2.1 h hp,?_,shell_ports Z ports⟩
  · simp_rw [cost];rw [e.sum_comp (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.leg A)]
    exact DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.total A Y M coarse cap hb
  · intro j
    have swap (x s u v : Point):DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine x s v u=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine x s u v:=by
      dsimp [DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm];ring
    have iso (x s u v : Point):DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b x) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b s) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b u) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b v)=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine x s u v:=by
      cases b <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm]; ring
    rw [affine,Z.hands,third,first,last,iso,dist_orient]
    have cert:=(pay j).2.2
    change DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.hand D (e j)) (d (A.third (e j)))
      (d (D.owner (if b then cycleNext (e j) else e j)))
      (d (D.owner (if b then e j else cycleNext (e j))))+
      (49/10)*sqDist (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed.hand D (e j)) (d (D.owner (if b then cycleNext (e j) else e j)))≤_
    by_cases flag : b=true
    · simp only [ite_eq_left flag]
      rw [swap,←(Y.anchor (e j)).2.1]
      exact cert
    · simpa only [ite_eq_right flag] using cert
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
