module

public import DiskCovering.N29.Lower.B15.Bridge.PortFirst
public import DiskCovering.N29.Lower.B15.Bridge.Original
public import DiskCovering.N29.Lower.Residual.FaceRods
public import DiskCovering.N29.Lower.Residual.EnergyOrdering
meta import DiskCovering.N29.Lower.B15.Bridge.PortFirst
meta import DiskCovering.N29.Lower.B15.Bridge.Original
meta import DiskCovering.N29.Lower.Residual.FaceRods
meta import DiskCovering.N29.Lower.Residual.EnergyOrdering

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross dot)
open Geometry.Circle (mirror)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore FifteenBridgeCore.Source
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped BigOperators Classical
noncomputable section

def spin (b : Bool) (u i : S) := u+(if b then -i else i)
def perm (b : Bool) (u : S) := Equiv.ofBijective (spin b u) ((by decide : ∀ b u,Function.Bijective (spin b u)) b u)
private theorem coeffs (h : H) (b : Bool) (u i j : S) :
    coeff h false (spin b u i) (spin b u j)=coeff h false i j ∧
    coeff h true (spin b u i) (spin b u j)=(if b then -1 else 1:ℚ)*coeff h true i j :=
  (by native_decide : ∀ (h : H) (b : Bool) (u i j : S),
    coeff h false (spin b u i) (spin b u j)=coeff h false i j ∧
    coeff h true (spin b u i) (spin b u j)=(if b then -1 else 1:ℚ)*coeff h true i j) h b u i j

theorem change_cost (h : H) (s : S→Point) (b : Bool) (u : S) :
    cost h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (spin b u i)))=cost h s := by
  let e := perm b u
  let A := fun i j => (coeff h false i j:ℝ)*Geometry.Basic.dot (s i) (s j)-(coeff h true i j:ℝ)*cross (s i) (s j)
  have id (i j : S) : (coeff h false i j:ℝ)*Geometry.Basic.dot (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
      (coeff h true i j:ℝ)*cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))=A (e i) (e j) := by
    have c := coeffs h b u i j
    change _=(coeff h false (spin b u i) (spin b u j):ℝ)*_-(coeff h true (spin b u i) (spin b u j):ℝ)*_
    rw [c.1,c.2]
    cases b <;> simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Basic.dot,cross]; ring
  change (∑ i,∑ j,((coeff h false i j:ℝ)*Geometry.Basic.dot (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
    (coeff h true i j:ℝ)*cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))))=_
  simp only [id,fun i => e.sum_comp (A (e i)),e.sum_comp (fun i => ∑ j,A i j)]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_valid : ∀ (h : H) (p : Shape),verified h p=true := by
  intro h p
  by_cases one : h=0 ∧ p=0
  · obtain ⟨rfl,rfl⟩ := one;exact first
  exact (by native_decide : ∀ (h : H) (p : Shape),¬(h=0 ∧ p=0) → verified h p=true) h p one

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1}
variable {hk : P.size=10} {C : Core D Q}

theorem motion_shell (p : Pose) (j : Shell) : motion p (sx j)=sx (spin p.2.1 p.2.2.1 j) := by
  cases hb : p.2.1 <;> simp [motion,sx,spin,hb,j.isLt,sub_eq_add_neg]

/-- Prices on exactly these ten original shell sites, also in the physically
reflected frame. The same pose furnishes all fourteen true witnesses. -/
theorem original (fr : Frame C P hk) (p : Pose)
    (faces : Finset.univ.image (namedFace p fr.point)=onBlock D.labels.1 Q)
    (cover : covers n d r) (h : H) (checked : verified h p.1=true) (reflect : Bool) :
    cost h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflect (d (boundary P hk i)))≤r^2 := by
  let v := fun j => fr.point (motion p j)
  let s := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.2.1 (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflect (d (v j)))
  have hit (j : W) : namedFace p fr.point j∈D.labels.1 :=
    (Finset.mem_filter.mp (faces ▸ Finset.mem_image_of_mem (namedFace p fr.point) (Finset.mem_univ j))).1
  choose w hw using fun j : W => face_data (A:=D) cover (hit j)
  let z := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.2.1 (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflect (w j))
  have leg (j : W) (k : Fin 3) : v (siteId p.1 j k)∈namedFace p fr.point j := by
    fin_cases k <;> simp [siteId,namedFace,v]
  have upper := charge h p.1 r s z checked (fun j k => by
    simp only [s,z,dist_orient,sqDist_swap (w j)]
    exact (hw j).2.1 _ (leg j k))
  let shift := fr.shift+p.2.2.1
  have index (i : Shell) : fr.shift+spin p.2.1 p.2.2.1 i=spin p.2.1 shift i := by
    simp [spin,shift,add_assoc]
  have base : s∘sx=fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.2.1 (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflect (d (boundary P hk (spin p.2.1 shift i)))) := by
    funext i;simp only [Function.comp_apply,s,v,motion_shell,fr.shell,index]
  rwa [base,change_cost h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient reflect (d (boundary P hk i))) p.2.1 shift] at upper

def Charges (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) :=
  ∀ h : H,∀ f : Bool,cost h (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (boundary P hk i)))≤r^2

theorem complete (fr : Frame C P hk) (p : Pose)
    (faces : Finset.univ.image (namedFace p fr.point)=onBlock D.labels.1 Q)
    (cover : covers n d r) : Charges D P hk :=
  fun h f => original fr p faces cover h (all_valid h p.1) f

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort
