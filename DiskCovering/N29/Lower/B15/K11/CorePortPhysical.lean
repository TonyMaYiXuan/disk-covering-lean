module

public import DiskCovering.N29.Lower.B15.K11.CorePortGate
public import DiskCovering.N29.Lower.B15.K11.RingPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (original)
open Geometry.Basic (cross dot vsub)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators
noncomputable section
def raw (k : Band) (z : S→Point) : ℝ := ∑ i,∑ j,((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))

theorem shift (k : Band) (z : S→Point) (p : Point) : raw k (fun i=>vsub (z i) p)=raw k z := by
  obtain ⟨_,lr,rc,li,ic⟩:=sums k
  have R:=cancel (k:=fun i j=>(rr k i j:ℝ)) (fun i=>by exact_mod_cast lr i) (fun j=>by exact_mod_cast rc j)
    (fun i=> -dot (z i) p) (fun j=> -dot p (z j)) (dot p p)
  have I:=cancel (k:=fun i j=>(ii k i j:ℝ)) (fun i=>by exact_mod_cast li i) (fun j=>by exact_mod_cast ic j)
    (fun i=> -cross (z i) p) (fun j=> -cross p (z j)) (0:ℝ)
  have «local» (i j : S) :
      (rr k i j:ℝ)*dot (vsub (z i) p) (vsub (z j) p)-(ii k i j:ℝ)*cross (vsub (z i) p) (vsub (z j) p)=
      ((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))+
      (rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)-
      (ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0) := by dsimp [dot,cross,vsub];ring
  calc
    _=(raw k z+(∑ i,∑ j,(rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)))-
       (∑ i,∑ j,(ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0)) := by
          simp only [raw,«local»,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _=_ := by rw [R,I];ring

theorem grounded (k : Key) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt k e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    let z' := fun i=>vsub (z i) (z (shellSite 0))
    z' (shellSite 0)=(0,0) ∧ value z' (bonds k)≤(mass k:ℝ)*r^2 ∧
    value z' (shellTerms k)=raw (band k) (fun i=>z (shellSite i)) := by
  let p:=z (shellSite 0)
  let z' := fun i=>vsub (z i) p
  have pin : z' (shellSite 0)=(0,0) := by ext <;> simp [z',p,vsub]
  have lengths (i j : V) : sqDist (z' i) (z' j)=sqDist (z i) (z j) := by dsimp [z',vsub,sqDist];ring
  have star : value z' (bonds k)≤(mass k:ℝ)*r^2 := by
    simp only [bonds,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_natCast,lengths]
    simp only [mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (legs e) (Nat.cast_nonneg _))
  have term : value z' (shellTerms k)=raw (band k) (fun i=>z (shellSite i)) := by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,
      neg_mul,←sub_eq_add_neg]
    exact shift (band k) (fun i=>z (shellSite i)) p
  exact ⟨pin,star,term⟩

theorem upper (k : Key) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt k e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    raw (band k) (fun i=>z (shellSite i))≤(den (band k):ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (shellSite 0))
  obtain ⟨pin,star,term⟩:=grounded k z legs
  obtain ⟨ok,sm⟩:=Bool.and_eq_true_iff.mp (full k)
  have non:=DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.nonnegative (L:=form k) ok z'
  change z' (shellSite 0)=(0,0) at pin
  change value z' (shellTerms k)=raw (band k) (fun i=>z (shellSite i)) at term
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin,term,Rat.cast_neg,Rat.cast_natCast] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have cash:=mul_le_mul_of_nonneg_left star (Nat.cast_nonneg (den (band k)) : 0≤(den (band k):ℝ))
  have positive : 0<(mass k:ℝ) := by exact_mod_cast (of_decide_eq_true sm : 0<mass k)
  apply (mul_le_mul_iff_left₀ positive).mp
  nlinarith only [non,cash]

/-- The tariff uses the unique covering witness for each of the fifteen observed faces.
The 45 bounds are supplied by the original physical diagram. -/
theorem physical {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (k : Key) (M : CappedMinimum 29 n r d) (label : Fin 14→Fin n) (u : S→Point)
    (τ : Point → Point) (isom : ∀ x y,sqDist (τ x) (τ y)=sqDist x y)
    (agree : ∀ i,u i=τ (d (label (i.castAdd 3))))
    (inside : ∀ j : Fin 15,∃ f∈D.labels.1,∀ e : Rod,e.val/3=j.val → label (labelAt k e)∈f) :
    raw (band k) u ≤ (den (band k):ℝ)*r^2 := by
  choose face member contain using inside
  have real (j : Fin 15) := D.face_rods M.covering (member j)
  choose w _ cost using real
  let z : V→Point:=fun i=>if h : i.val<14 then τ (d (label ⟨i.val,h⟩)) else τ (w ⟨i.val-14,by omega⟩)
  have named (i : Fin 14) : z (co i)=τ (d (label i)) := by simp [z,co,i.isLt]
  have wt (i : Fin 15) : z (witnessId i)=τ (w i) := by simp [z,witnessId]
  have leg (e : Rod) : sqDist (z (co (labelAt k e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2 := by
    rw [named,wt,isom]
    exact (cost _ _ (contain _ e rfl)).1
  have shell (i : S) : z (shellSite i)=u i := (named _).trans (agree i).symm
  simpa only [shell] using upper k z leg
theorem from_address {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {g : Group} {id : Disk} {k : Key} (found : rowAt g id=some k) (M : CappedMinimum 29 n r d) (label : Fin 14→Fin n) (u : S→Point)
    (τ : Point → Point) (isom : ∀ x y,sqDist (τ x) (τ y)=sqDist x y)
    (agree : ∀ i,u i=τ (d (label (i.castAdd 3))))
    (inside : ∀ j : Fin 15,∃ f∈D.labels.1,∀ e : Rod,e.val/3=j.val → label (labelAt k e)∈f) :
    original k=id ∧ (band k).val=(groupBand g).toNat ∧ raw (band k) u ≤ (den (band k):ℝ)*r^2 := by
  obtain ⟨same,bandEq⟩ := addressed found
  exact ⟨same,bandEq,physical k M label u τ isom agree inside⟩

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
