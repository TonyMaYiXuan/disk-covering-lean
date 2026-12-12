module

public import DiskCovering.N29.Lower.B18.SharedFull
public import DiskCovering.N29.Lower.B18.Marked

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners shrink)
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length neighbors shell)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

private theorem marked_moving {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {x i : Fin n} (h : i∈neighbors D.labels.1 x) (lo : 151/100≤shellRadius r (d i))
    (ecc : length (unitCenter d r x)<7/20) :
    capMass (-51/20) (6/5) (length (unitCenter d r i)) (length (vsub (unitCenter d r i) (unitCenter d r x)))
      (sqNorm (unitCenter d r x))≤moving (shellRadius r (d i)) := by
  let P := unitCenter d r i
  let X := unitCenter d r x
  let t := length P
  let s := length (vsub P X)
  have hr := cover_radius_pos L.covering
  have q := physical_scale hr hu
  have tnorm : t=length (d i)/r := by dsimp [t,P,unitCenter]; rw [length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]
  have shrink : shellRadius r (d i)≤t := by rw [tnorm]; dsimp [shellRadius]; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q, one_div] at q ⊢; exact q.le
  have r0 := edge_length D L.covering h
  rw [length_vsub_swap (d x) (d i)] at r0
  have dif : vsub P X=vsmul (1/r) (vsub (d i) (d x)) := by ext <;> dsimp [P,X,unitCenter,vsmul,vsub] <;> ring
  have shi : s≤2 := by
    dsimp only [s]; rw [dif,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div,div_le_iff₀ hr]; exact r0
  have a := length_vsub_triangle P X (0,0)
  have b := length_vsub_triangle P (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at a
  rw [length_vsub_zero,length_zero_vsub] at b
  have dd : |t-s|≤length X := _root_.abs_le.mpr ⟨by dsimp [t,s]; linarith,by dsimp [t,s]; linarith⟩
  have maxT : t≤235/100 := by linarith [(_root_.abs_le.mp dd).2]
  have minS : 116/100≤s := by linarith [(_root_.abs_le.mp dd).2]
  have yhi : sqNorm X≤(7/20:ℝ)^2 := by rw [←length_sq]; exact pow_le_pow_left₀ (length_nonneg _) ecc.le 2
  have yd : (t-s)^2≤sqNorm X := by
    have z := pow_le_pow_left₀ (abs_nonneg _) dd 2; rwa [sq_abs,length_sq] at z
  apply le_trans _ (curve_antitone shrink)
  apply moving_domain moving_checked (t:=t) (s:=s) (y:=sqNorm X) _ _ yhi yd (dd.trans ecc.le)
  · exact ⟨by norm_num; linarith,by norm_num; linarith⟩
  · exact ⟨by norm_num; linarith,by norm_num; linarith⟩

theorem total_mass {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {x : Fin n}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n} (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    {B : Finset (Fin 10)} (img : B.image v=neighbors D.labels.1 x)
    (ecc : length (unitCenter d r x)<7/20) (rad : ∀ i,151/100≤shellRadius r (d (v i)))
    (cover : coveredMass d r (shell Q (positiveOwners d) D.labels.1 ∪ positiveOwners d) (neighbors D.labels.1 x) x)
    (j : Fin 6) : Real.pi≤(∑ i,markedMass (rows j) (i∈B) (shellRadius r (d (v i))))+
      ∑ y∈positiveOwners d,mass (rows j) (shellRadius r (d y)) := by
  let p := rows j
  let R (i : Fin n) := shellRadius r (d i)
  let S := shell Q (positiveOwners d) D.labels.1
  let O := positiveOwners d
  let N := neighbors D.labels.1 x
  let Z := unitCenter d r
  let M (i : Fin n) := capMass (-51/20) (6/5) (length (Z i)) (length (vsub (Z i) (Z x))) (sqNorm (Z x))
  obtain ⟨_,_,fixed,move⟩ := cover
  obtain ⟨_,_,_,_,lamPos,wp,total,_⟩ := valid.2.2 j
  have fixedSum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left
    (fixed (radii k) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt.mpr (valid.1 k).1 : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ)))
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le.mpr (valid.1 k).2 : (↑(_ : ℚ) : ℝ) ≤ ↑(_ : ℚ))))
    (show 0≤(p.weight k:ℝ) by exact_mod_cast wp k))
  simp only [←Finset.sum_mul,Finset.mul_sum] at fixedSum
  rw [Finset.sum_comm] at fixedSum
  change (∑ k,(p.weight k:ℝ))*Real.pi≤∑ y∈S ∪ O,mass p (R y) at fixedSum
  have dis : Disjoint S O := Finset.disjoint_left.mpr (fun i hi => Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp hi).1)
  have shellEq : Finset.univ.image v = S := P.2.1
  rw [Finset.sum_union dis,←shellEq,Finset.sum_image P.1.injOn] at fixedSum
  have mv := move (-51/20) (6/5) (by norm_num) (by norm_num [densityMinimum,minimumPoint,min_def,max_def])
  change Real.pi≤∑ i∈N,M i at mv
  have imgN : B.image v = N := img
  rw [←imgN,Finset.sum_image P.1.injOn] at mv
  have m' := mv.trans (Finset.sum_le_sum (s:=B) (fun i hi =>
    marked_moving D L hu (img ▸ Finset.mem_image_of_mem v hi) (rad i) ecc))
  have mv' := mul_le_mul_of_nonneg_left m' (show 0≤(p.lam:ℝ) by exact_mod_cast lamPos.le)
  have unity : (p.lam:ℝ)+(∑ k,(p.weight k:ℝ))=1 := by exact_mod_cast total
  have budget := add_le_add mv' fixedSum
  rw [←add_mul,unity,one_mul] at budget
  change Real.pi≤(∑ i,markedMass p (i∈B) (R (v i)))+∑ y∈O,mass p (R y)
  simp only [markedMass,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_univ_mem,←Finset.mul_sum]
  linarith only [budget]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
