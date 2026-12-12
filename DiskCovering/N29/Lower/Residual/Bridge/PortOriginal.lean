module

public import DiskCovering.N29.Lower.Residual.Bridge.CentralSites
public import DiskCovering.N29.Lower.Residual.EnergyOrdering
meta import DiskCovering.N29.Lower.Residual.Bridge.CentralSites

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open Geometry.Basic (cross dot)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open scoped BigOperators Classical
noncomputable section

def spin (b : Bool) (u i : S) := u+(if b then -i else i)
def perm (b : Bool) (u : S) := Equiv.ofBijective (spin b u) ((by decide : ∀ b u,Function.Bijective (spin b u)) b u)
def changeSite (b : Bool) (u : S) (swap : Bool) (i : C) : C :=
  if h : i.val<9 then shellNode (spin b u ⟨i.val,h⟩) else if (i=9)=(swap=true) then 10 else 9

private theorem coeffs (h : H) (b : Bool) (u i j : S) :
    coeff h false (spin b u i) (spin b u j)=coeff h false i j ∧
    coeff h true (spin b u i) (spin b u j)=(if b then -1 else 1:ℚ)*coeff h true i j :=
  (by native_decide : ∀ (h : H) (b : Bool) (u i j : S),
    coeff h false (spin b u i) (spin b u j)=coeff h false i j ∧
    coeff h true (spin b u i) (spin b u j)=(if b then -1 else 1:ℚ)*coeff h true i j) h b u i j

theorem change_cost (h : H) (s : S→Point) (b : Bool) (u : S) :
    cost h (fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (spin b u i)))=cost h s := by
  let e := perm b u
  let A := fun i j => (coeff h false i j:ℝ)*Geometry.Basic.dot (s i) (s j)-(coeff h true i j:ℝ)*cross (s i) (s j)
  have id (i j : S) : (coeff h false i j:ℝ)*Geometry.Basic.dot (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
      (coeff h true i j:ℝ)*cross (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))=A (e i) (e j) := by
    have c := coeffs h b u i j
    change _=(coeff h false (spin b u i) (spin b u j):ℝ)*_-(coeff h true (spin b u i) (spin b u j):ℝ)*_
    rw [c.1,c.2]
    cases b <;> simp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Basic.dot,cross]; ring
  change (∑ i,∑ j,((coeff h false i j:ℝ)*Geometry.Basic.dot (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))-
    (coeff h true i j:ℝ)*cross (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e i))) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (s (e j)))))=_
  simp only [id,fun i => e.sum_comp (A (e i)),e.sum_comp (fun i => ∑ j,A i j)]
  rfl

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {x : Fin n} {g : Run→ℕ} {R : Physical D x g} {f : Bool}

def trueFace (L : Central R f Q) (p : Shape) (b : Bool) (u : S) (swap : Bool) (j : W) : Finset (Fin n) :=
  Finset.univ.image (fun k : Fin 3 => L.label (changeSite b u swap (siteId p j k)))
def Fits (L : Central R f Q) (p : Shape) (b : Bool) (u : S) (swap : Bool) :=
  ∀ j,trueFace L p b u swap j∈onBlock D.labels.1 Q
instance (L : Central R f Q) (p : Shape) (b : Bool) (u : S) (swap : Bool) : Decidable (Fits L p b u swap) := by unfold Fits;infer_instance

/-- Perimeter port on the original signed source order. The same label injection
and same eleven block faces support all four rows; coordinates may first undergo
the overall bridge reflection. -/
theorem charged (L : Central R f Q) (p : Shape) (b : Bool) (u : S) (swap : Bool)
    (real : Fits L p b u swap) (hc : covers n d r) (h : H) (positive : verified h p=true) :
    cost h (fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (inside R f i)))≤r^2 := by
  let K := fun i => L.label (changeSite b u swap i)
  let s := fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (K i)))
  choose w paid using fun j => face_data (A:=D) hc (Finset.mem_filter.mp (real j)).1
  let z := fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (w j))
  have m (j : W) (k : Fin 3) : K (siteId p j k)∈trueFace L p b u swap j := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have eq (j k) : sqDist (z j) (s (siteId p j k))=sqDist (d (K (siteId p j k))) (w j) := by
    dsimp only [s,z];rw [dist_orient,dist_orient,sqDist_swap]
  have charged := charge h p r s z positive (fun j k => by
    rw [eq,eq];exact ⟨(paid j).2.2 _ (m j k) _ (m j 0),(paid j).2.1 _ (m j 0)⟩)
  have axis (j : S) : changeSite b u swap (shellNode j)=shellNode (spin b u j) := by simp [changeSite,shellNode,j.isLt]
  have same : s∘shellNode=fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (inside R f (spin b u i)))) := by
    funext i;simp only [Function.comp_apply,s,K,axis,L.same]
  rw [same,change_cost h (fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (inside R f i))) b u] at charged
  exact charged

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
