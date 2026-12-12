module

public import DiskCovering.N26.Lower.B16.Caps.Prices
public import DiskCovering.N26.Lower.B16.K9.FullWindows

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Residual.B16Nine Ring.Residual.B16Ring B15.Macro.Residual.B15Macro Minimality.LocalStars

private theorem bracket {q : Nat → Nat} (zero : q 0=0) (n : Nat)
    (inc : ∀j<n,q (j+1)=q j+1 ∨ q (j+1)=q j+2) (r : Nat) (hr : r≤q n) :
    ∃j≤n,q j=r ∨ q j=r+1 := by
  induction n with
  | zero => exact ⟨0,le_rfl,Or.inl (by omega)⟩
  | succ n ih =>
    by_cases earlier : r≤q n
    · obtain ⟨j,hj,e⟩ := ih (fun j h => inc j (by omega)) earlier
      exact ⟨j,by omega,e⟩
    · exact ⟨n+1,le_rfl,by have h := inc n (by omega); omega⟩

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (s9 : A.rim.size=9) (cap : R≤workingUpper) (hm : D.m=26)
  (full : originalBlock A.root=interiorSites D.center)

include cap hm in
/-- A skipped ear tip is isolated. Its two switches still meet the preceding
and following active owners of this actual shell sector. -/
theorem all_pins (i : Shell) :
    starPins A s9 hb full i=ordinaryPins (position A s9 hb i)
      (Ring.Residual.B16Ring.Winding.step D A hb (Fin.cast s9.symm i)) := by
  let v := Fin.cast s9.symm i
  let ds := hops D hb A full v
  let n := A.advance v
  let q := advanceBefore ds
  let a := position A s9 hb i
  let rot := finRotate 16
  have len : ds.length=n := by simp [ds,hops,n]
  have endq : q n=Ring.Residual.B16Ring.Winding.step D A hb v := by
    rw [show q n=ds.sum by rw [←len]; exact pref_sum ds]
    exact sum_eq D hb cap hm A full v
  have inc (j : Nat) (h : j<n) : q (j+1)=q j+1 ∨ q (j+1)=q j+2 := by
    have hj : j<ds.length := len ▸ h
    have val : ds[j]=amount D hb A full ⟨v,⟨j,h⟩⟩ := by simp [ds,hops]
    rcases one_two D hb cap hm A full ⟨v,⟨j,h⟩⟩ with one|two
    · exact Or.inl (by simp [q,advanceBefore,List.getElem?_eq_getElem hj,val,one])
    · exact Or.inr (by simp [q,advanceBefore,List.getElem?_eq_getElem hj,val,two])
  have monot (j : Nat) (hj : j≤n) : q j≤q n := by
    have go (k : Nat) (hk : k≤n) : ∀j≤k,q j≤q k := by
      induction k with
      | zero =>
        intro j h
        rw [Nat.eq_zero_of_le_zero h]
      | succ k ih =>
        intro t ht
        by_cases eq : t=k+1
        · rw [eq]
        · have v₁ := ih (by omega) t (by omega)
          have v₂ := inc k (by omega)
          omega
    exact go n le_rfl j hj
  have id (j : Nat) (hj : j≤n) :
      (pinMap A s9 hb).symm (A.ownerAt full v ⟨j,by omega⟩)=rot^[q j] a := by
    apply (pinMap A s9 hb).injective
    have f : Function.Semiconj (pinMap A s9 hb) rot D.boundary.next := pinMap_forward A s9 hb
    have g : Function.Semiconj (finCongr hb.symm) rot D.boundary.next := Ring.Residual.B16Ring.Cuts.next D hb
    rw [Equiv.apply_symm_apply,f.iterate_right (q j) a]
    have h := congrArg (finCongr hb.symm) (advance_address D hb A full v j hj)
    rw [g.iterate_right (q j) _] at h
    simpa [a,position,v,Ring.Residual.B16Ring.Order.mark,rot,q,ds] using h
  have center (j : Nat) (hj : j≤n) : rot^[q j] a∈starOwners A s9 hb full i :=
    Finset.mem_image.mpr ⟨(⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)),Finset.mem_univ _,id j hj⟩
  have cover (r : Nat) (hr : r≤q n) : rot^[r] a∈starPins A s9 hb full i := by
    obtain ⟨j,hj,width|width⟩ := bracket (q:=q) rfl n inc r hr
    · exact Finset.mem_union_left _ (width ▸ center j hj)
    · apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rot^[q j] a,center j hj,?_⟩)
      rw [width,Function.iterate_succ_apply',Equiv.symm_apply_apply]
  have inside : starOwners A s9 hb full i ⊆ ordinaryOwners a (q n) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    have hj : j.val≤n := Nat.le_of_lt_succ j.isLt
    exact Finset.mem_image.mpr ⟨(⟨q j.val,Nat.lt_succ_of_le (monot j.val hj)⟩ : Fin (q n+1)),
      Finset.mem_univ _,(id j.val hj).symm⟩
  rw [←endq]
  apply Finset.Subset.antisymm
  · exact Finset.union_subset_union inside (Finset.image_subset_image inside)
  · intro x h
    rcases Finset.mem_union.mp h with hu|hu
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact cover j.val (by have := j.isLt; omega)
    · obtain ⟨b,bh,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp bh
      cases e : j.val with
      | zero =>
        apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,?_,?_⟩)
        · simpa [q,advanceBefore] using center 0 (Nat.zero_le n)
        · rfl
      | succ k =>
        change rot.symm (rot^[k+1] a)∈starPins A s9 hb full i
        rw [Function.iterate_succ_apply',Equiv.symm_apply_apply]
        have bound : j.val<q n+1 := j.isLt
        exact cover k (by omega)

include cap hm full in
theorem whole_window :
    fullWindow (fun i => ordinaryPins (position A s9 hb i)
      (Ring.Residual.B16Ring.Winding.step D A hb (Fin.cast s9.symm i))) (code (actualFaces A s9)) := by
  have pinEq := funext (all_pins D A hb s9 cap hm full)
  rw [←pinEq]
  exact actual_full_window A s9 hb full cap

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
