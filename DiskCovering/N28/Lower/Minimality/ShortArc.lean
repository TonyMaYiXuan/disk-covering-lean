module

public import DiskCovering.N28.Lower.Minimality.ChainPath

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Classification.OwnerJensen Geometry.Wheel.PolarChordDistance
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

private theorem short_range (hn : NormalizedCover d upperRadius) (a j : Fin 16)
    (h : sqDist (pa h16 a 0) (pa h16 a j)≤36) : j.val≤6 ∨ 10≤j.val := by
  by_contra! bad
  let e := shifted h16 a
  let S := Finset.univ.filter (fun i : Fin 16 => i.val<j.val)
  let g := fun i : Fin 16 => delta C (e i)
  let x := ∑ i∈S,g i
  have stiff (i : Fin 16) : g i≤911/2000 := by
    change delta C (e i)≤_
    linarith only [turn_le hn (e i),(DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (e i)).2.1,
      (DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (C.next (e i))).2.1]
  have counts : S.card≤9 ∧ Sᶜ.card≤9 := by
    have counted : ∀ j : Fin 16,6<j.val → j.val<10 →
        (Finset.univ.filter (fun i : Fin 16 => i.val<j.val)).card≤9 ∧
        (Finset.univ.filter (fun i : Fin 16 => i.val<j.val))ᶜ.card≤9 := by decide
    exact counted j bad.1 bad.2
  have cap (T : Finset (Fin 16)) (ht : T.card≤9) : (∑ i∈T,g i)≤9*(911/2000) := by
    have bound := Finset.sum_le_sum (s:=T) (fun i _ => stiff i)
    rw [Finset.sum_const,nsmul_eq_mul] at bound
    have high : (T.card:ℝ)≤9 := by exact_mod_cast ht
    linarith only [bound,high]
  have total := Finset.sum_add_sum_compl S g
  have rot : (∑ i,g i)=2*Real.pi := by
    rw [show (∑ i,g i)=∑ i,delta C i from e.sum_comp (delta C)]
    have one : ∑ i, edgeTurn C i = 1 :=
      Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
    simp only [delta,←Finset.mul_sum,one,mul_one]
  rw [rot] at total
  have lo := cap Sᶜ counts.2
  have hi := cap S counts.1
  change x+_=2*Real.pi at total
  change x≤_ at hi
  obtain ⟨t,R,_,lower,P⟩ := phase_data (h16:=h16) hn a
  have zero : pa h16 a 0=polarPoint (R 0) t := by simpa [anglePrefix] using P 0
  have endp : pa h16 a j=polarPoint (R j) (t+x) := by simpa only [x,S,g,e,anglePrefix,Finset.sum_filter] using P j
  have far := sqDist_gt_of_radial_sum zero endp (eta:=x) (congrArg Real.cos (by ring))
    (r:=3) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [lower 0,lower j])
    (angleMin:=213/100) (by norm_num) (by linarith [Real.pi_gt_three])
    ⟨by linarith only [lo,total,Real.pi_gt_d2],by linarith only [hi,Real.pi_gt_d2]⟩ (by
      have q := DiskCovering.N28.Lower.Minimality.ThreeFan.sine_at (a:=213/200) (v:=213/100/2) (by norm_num) (by norm_num) (by norm_num)
      norm_num [DiskCovering.N28.Lower.Minimality.ThreeFan.L] at q ⊢; linarith only [q])
  norm_num at far
  exact (not_lt_of_ge h) far

private theorem orders : ∀ u v : Fin 16,u≠v → ((v-u).val≤6 ∨ 10≤(v-u).val) →
    (∃ m : Fin 6,u+endIndex m=v) ∨ (∃ m : Fin 6,v+endIndex m=u) := by decide

def CapAt (p s : Fin 27) : Prop := ∃ (h16 : C.count=16) (a : Fin 16) (m : Fin 6) (F : Finset (VoronoiFace d)),
  Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges F sides=capBoundary h16 a m p s ∧
    ((sites F) \ vertices (capBoundary h16 a m p s)).card≤1

theorem short_cap (hn : NormalizedCover d upperRadius) (h16 : C.count=16) {p s : Fin 27}
    (hp : p∉unitBoundaryCells d) (hs : s∉unitBoundaryCells d) (ne : p≠s)
    {i j : Fin C.count} (diff : i≠j) (u : VoronoiAdjacent d (C.owner i) p)
    (mid : VoronoiAdjacent d p s) (v : VoronoiAdjacent d s (C.owner j)) :
    CapAt (C:=C) p s ∨ CapAt (C:=C) s p := by
  let x := finCongr h16 i
  let y := finCongr h16 j
  have ownerAtShift (a b : Fin 16) : owner h16 a b=C.owner ((finCongr h16).symm (a+b)) := rfl
  have start : owner h16 x 0=C.owner i := by simp [ownerAtShift,x]
  have finish : owner h16 y 0=C.owner j := by simp [ownerAtShift,y]
  have last : owner h16 x (y-x)=C.owner j := by
    rw [ownerAtShift,show x+(y-x)=y by abel]; simp [y]
  have span := diameter3 (scaled_adjacent hn u) (scaled_adjacent hn mid) (scaled_adjacent hn v)
  have dist : sqDist (pa h16 x 0) (pa h16 x (y-x))≤36 := by
    simpa only [pa,start,last] using span
  have xy : x≠y := fun eq => diff ((finCongr h16).injective eq)
  rcases orders x y xy (short_range hn x (y-x) dist) with ⟨m,e⟩|⟨m,e⟩
  · have z : owner h16 x (endIndex m)=C.owner j := by rw [ownerAtShift,e]; simp [y]
    obtain ⟨F,hF,_,hsmall⟩ := every_path hn h16 x m p s hp hs ne (start.symm ▸ u) mid (z.symm ▸ v)
    exact Or.inl ⟨h16,x,m,F,hF,hsmall⟩
  · have z : owner h16 y (endIndex m)=C.owner i := by rw [ownerAtShift,e]; simp [x]
    obtain ⟨F,hF,_,hsmall⟩ := every_path hn h16 y m s p hs hp ne.symm (finish.symm ▸ v.symm) mid.symm (z.symm ▸ u.symm)
    exact Or.inr ⟨h16,y,m,F,hF,hsmall⟩

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
