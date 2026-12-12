module

public import DiskCovering.N30.Lower.B15.PositiveCells.Reactions

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.GroupedWork
open DiskCovering.Geometry.Basic (cross dot sqNorm vadd vsmul)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)

include H

private theorem tangent (f : Point→ℝ) :
    ∑ i,f ((scaled M).q i)*cross ((scaled M).q i) (reaction (scaled M) w i)=0 := by
  let s:=scaled M
  let g (j : Fin (original M).val.B×Bool):=s.q j.1
  let a (j : Fin (original M).val.B×Bool):=w (.inr j)*cross (g j) (pinRay s j.1 j.2)
  let T:=Finset.univ.image g
  have E (p : Point) : (∑ j∈Finset.univ.filter (g ·=p),a j)=0 := by
    rw [Finset.sum_filter]
    convert H.switch p using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : g j=p
    · change (if g j=p then a j else 0)=(if g j=p then _ else 0)
      simp only [ite_eq_left hit]
      dsimp only [a,pinRay,g] at *
      rw [hit]
    · simp only [g,s] at hit
      simp [g,s,hit]
  have term (p : Point) : (∑ j∈Finset.univ.filter (g ·=p),f (g j)*a j)=0 := by
    rw [Finset.sum_congr rfl (fun j hj=>congrArg (fun x=>f x*a j) (Finset.mem_filter.mp hj).2),
      ←Finset.mul_sum,E,mul_zero]
  have grouped:=Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=T) (g:=g)
    (fun j _=>Finset.mem_image_of_mem g (Finset.mem_univ j)) (fun j=>f (g j)*a j)
  rw [Finset.sum_eq_zero (fun p (_:p∈T)=>term p),Fintype.sum_prod_type] at grouped
  have each (i : Fin (original M).val.B) : (∑ k : Bool,f (g (i,k))*a (i,k))=
      f (s.q i)*cross (s.q i) (reaction s w i):=by
    rw [Fintype.sum_bool]
    dsimp [g,a,reaction,pinRay,cross,vadd,vsmul]
    ring
  simpa only [each] using grouped.symm

/-- Virtual work remains radial after summing on each coincident switch
position. Distinct original labels retain their individual assigned masses. -/
theorem radial_work (V : Point→Point) :
    (∑ i,dot (V ((scaled M).q i)) (reaction (scaled M) w i))=
      ∑ i,radialWeight (scaled M) w i*dot (V ((scaled M).q i)) ((scaled M).q i) := by
  let s:=scaled M
  let f (p : Point):=cross p (V p)/sqNorm p
  have each (i : Fin (original M).val.B) :
      dot (V (s.q i)) (reaction s w i) = radialWeight s w i*dot (V (s.q i)) (s.q i)+
        f (s.q i)*cross (s.q i) (reaction s w i) := by
    let p:=s.q i
    let z:=reaction s w i
    have nz : sqNorm p≠0:=by
      rw [show sqNorm p=s.Q^2 from (admissible M).2.1 i]
      exact (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne'
    change dot (V p) z=dot p z/sqNorm p*dot (V p) p+cross p (V p)/sqNorm p*cross p z
    field_simp [nz]
    dsimp [dot,sqNorm,cross]
    ring
  rw [Finset.sum_congr rfl (fun i _=>each i),Finset.sum_add_distrib,tangent M H f,add_zero]

end
end DiskCovering.N30.Lower.B15.PositiveCells.GroupedWork
