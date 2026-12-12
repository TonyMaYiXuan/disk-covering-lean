module

public import DiskCovering.N29.Lower.B15.AngularThreeExit
public import DiskCovering.N29.Lower.B15.K11.RingResidual
public import DiskCovering.N29.Lower.B16.K11.Align
meta import DiskCovering.N29.Lower.B15.AngularThreeExit
meta import DiskCovering.N29.Lower.B15.K11.RingResidual
meta import DiskCovering.N29.Lower.B16.K11.Align

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open Geometry.Basic (cross dot length)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open Residual.Twelve.Receiver.BridgeLeaf
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped BigOperators Classical
abbrev spin (b : Bool) (s i : Fin 11) := B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b s i
namespace CorePort
noncomputable section
def perm (b : Bool) (u : S) := Equiv.ofBijective (spin b u) ((by native_decide : ∀ b u,Function.Bijective (spin b u)) b u)
private theorem coeffs (h : Band) (b : Bool) (u i j : S) :
    rr h (spin b u i) (spin b u j)=rr h i j ∧
    ii h (spin b u i) (spin b u j)=(if b then -1 else 1:ℤ)*ii h i j :=
  (by native_decide : ∀ (h : Band) (b : Bool) (u i j : S),
    rr h (spin b u i) (spin b u j)=rr h i j ∧
    ii h (spin b u i) (spin b u j)=(if b then -1 else 1:ℤ)*ii h i j) h b u i j

theorem change_cost (h : Band) (s : S→Point) (b : Bool) (u : S) :
    raw h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (spin b u i)))=raw h s := by
  let e := perm b u
  let A := fun i j => (rr h i j:ℝ)*Geometry.Basic.dot (s i) (s j)-(ii h i j:ℝ)*cross (s i) (s j)
  have id (i j : S) : (rr h i j:ℝ)*Geometry.Basic.dot (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
      (ii h i j:ℝ)*cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))=A (e i) (e j) := by
    have c := coeffs h b u i j
    change _=(rr h (spin b u i) (spin b u j):ℝ)*_-(ii h (spin b u i) (spin b u j):ℝ)*_
    rw [c.1,c.2]
    cases b
    · simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Geometry.Basic.dot,cross]
    · simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Basic.dot,cross]; ring
  change (∑ i,∑ j,((rr h i j:ℝ)*Geometry.Basic.dot (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
    (ii h i j:ℝ)*cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))))=_
  simp only [id]
  calc
    (∑ i,∑ j,A (e i) (e j)) = ∑ i,∑ j,A (e i) j :=
      Finset.sum_congr rfl (fun i _=>Equiv.sum_comp e (A (e i)))
    _ = ∑ i,∑ j,A i j := Equiv.sum_comp e (fun i=>∑ j,A i j)

end
end CorePort
namespace Rings
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {size : P.size=11} {idx : Id}

/-- Record the one physical isometry and the one shell permutation used by every central row. -/
structure RingGeometry (U : Placement (gAt idx) r) (C : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size) where
  flip : Bool
  back : Bool
  start : S
  shell : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient flip (d (C.label (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (spin back start j))))

private theorem composed (b c : Bool) (a s : S) :
    ∃ (e : Bool) (w : S),∀ j,spin b a (spin c s j)=spin e w j :=
  (by native_decide : ∀ (b c : Bool) (a s : S),∃ (e : Bool) (w : S),∀ j,spin b a (spin c s j)=spin e w j) b c a s
private theorem move_core (p : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Pose) (b : Bool) (s : S) :
    ∃ (e : Bool) (w : S),∀ j,spin b s j=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellMove p (spin e w j) :=
  (by native_decide : ∀ (p : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Pose) (b : Bool) (s : S),
    ∃ (e : Bool) (w : S),∀ j,spin b s j=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellMove p (spin e w j)) p b s

theorem physical_geometry (C : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size) (aut : Autonomous d mark r D.labels Q)
    {v o : Fin m→Fin n} (A : Full D Q v o) (length : m=11) {g : S→ℕ} (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r)
    (U : Placement (gAt idx) r) (f : Bool) (a : S) (c : S→Fin m)
    (order : ∃ (b : Bool) (t : S),∀ j,c j=finCongr length.symm (if b then t-j else t+j))
    (inward : ∀ j,B.inner j=d (v (c j)))
    (placed : U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite idx f a j)))) :
    ∃ G : RingGeometry U C,G.flip=f ∧ ∀j,v (c (oldShell f a j))=C.label (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (spin G.back G.start j)) := by
  subst m
  obtain ⟨h,u,hv⟩:=B16.K11.Classification.SixteenRingCore.Eleven.Alignment.align aut P size A.labels
  obtain ⟨b,t,hc⟩:=order
  have hc' (j : S) : c j=spin b t j := by
    cases b <;> simpa [B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin,sub_eq_add_neg] using hc j
  obtain ⟨e,w,old⟩ := (by native_decide : ∀ (f : Bool) (a : S),∃ (e : Bool) (w : S),∀ j,oldShell f a j=spin e w j) f a
  obtain ⟨e₁,w₁,k₁⟩:=composed b e t w
  obtain ⟨e₂,w₂,k₂⟩:=composed h e₁ u w₁
  obtain ⟨e₃,w₃,k₃⟩:=move_core C.pose e₂ w₂
  have labels (j : S) : v (c (oldShell f a j))=C.label (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite (spin e₃ w₃ j)) := by
    rw [hc',old,k₁,(hv _).1]
    have compose : B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin h u (spin e₁ w₁ j)=spin e₂ w₂ j := k₂ j
    rw [compose,C.shell,←k₃ j]
    rfl
  refine ⟨⟨f,e₃,w₃,?_⟩,rfl,labels⟩
  intro j
  have ins : ∀ i : S,code (inside i)=.inl i := by decide
  rw [placed]
  simp only [oldSite,ins,Sum.elim_inl,coord,inward,labels]

theorem geometric_port {U : Placement (gAt idx) r} {C : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size} (G : RingGeometry U C)
    (M : CappedMinimum 29 n r d) {g : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Group} {key : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Key} (get : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g C.index=some key) :
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band key) (U.center∘inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band key):ℝ)*r^2 := by
  let τ := fun x=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient G.back (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient G.flip x)
  have base := (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.pay_port C get M (fun i=>τ (d (C.label (i.castAdd 3)))) τ
    (by intro x y;simp only [τ,dist_orient]) (fun _=>rfl)).2.2
  have id : (U.center∘inside)=(fun j=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient G.back (τ (d (C.label ((spin G.back G.start j).castAdd 3))))) := by
    funext j
    change U.center (inside j)=_
    have site (k : S) : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite k=k.castAdd 3 := Fin.ext rfl
    rw [G.shell,site]
    cases h:G.back <;> simp [τ,h,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror]
  rw [id,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.change_cost (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band key) (fun i=>τ (d (C.label (i.castAdd 3)))) G.back G.start]
  exact base
end
end Rings
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
