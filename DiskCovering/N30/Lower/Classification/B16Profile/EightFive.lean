module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathLedger
meta import DiskCovering.N30.Lower.Classification.B16Profile.OnePathLedger

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem marginal (u : ℝ) (h : u∈Set.Icc 0 Real.pi) :
    faceSupport u-0.625*u≤0.7176 ∧ faceSupport u+0.225*u≤1.5447 ∧
    0.66*faceSupport u-0.625*u≤0.66*0.4742 ∧
    0.34*faceSupport u+0.225*u≤0.34*2.0831 := by
  have a:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.625) (C:=0.7176) (s:=-0.625) (cap:=0.7176)
    (by norm_num) (by norm_num) (by native_decide) h
  have b:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.225) (C:=1.5447) (s:=0.225) (cap:=1.5447)
    (by norm_num) (by norm_num) (by native_decide) h
  have c:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-125/132) (C:=0.4742) (s:=-125/132) (cap:=0.4742)
    (by norm_num) (by norm_num) (by native_decide) h
  have d:=B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=45/68) (C:=2.0831) (s:=45/68) (cap:=2.0831)
    (by norm_num) (by norm_num) (by native_decide) h
  exact ⟨by linarith only [a],b,by linarith only [c],by linarith only [d]⟩

/-- Split a shared face between its two angles with coefficients 33/50 and
17/50. Only the two actual faces of the common edge can use this discount. -/
theorem incompatible {ρ : ℝ} (M : StrictModel ρ) (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    {x y : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center)
    (eight : (neighbors M.diagram.center x).card=8) (five : (neighbors M.diagram.center y).card=5) : False := by
  let D:=M.diagram
  let F:=layer D (interiorSites D.center) 3
  let X:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x
  let Y:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y
  let I:=X∩Y
  have xy : x≠y:=by intro e; rw [e,five] at eight; omega
  have ix:=mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1
  have iy:=mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1
  have xs : X⊆F:=fun f h=>at_deep D dx ((mem_star _ _).mp h)
  have ys : Y⊆F:=fun f h=>at_deep D dy ((mem_star _ _).mp h)
  have isub : I⊆F:=Finset.inter_subset_left.trans xs
  have xc : X.card=8:=(star_card D.normalizedCover ix).trans eight
  have yc : Y.card=5:=(star_card D.normalizedCover iy).trans five
  have ic : I.card≤2:=by
    by_cases d : Disjoint X Y
    · dsimp only [I]; rw [Finset.disjoint_iff_inter_eq_empty.mp d, Finset.card_empty]; decide
    · exact (common_count D.normalizedCover ix xy d).le
  let A:=fun f : D.Face=>angleAt x f
  let B:=fun f : D.Face=>angleAt y f
  have localTax (f : D.Face) : (if f∈X then (0.581:ℝ) else 0)-
      (if f∈Y then 0.246 else 0)-(if f∈I then 0.058 else 0)-0.625*A f+0.225*B f≤tax D.rho f := by
    let pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
    by_cases h : x∈f.val <;> by_cases k : y∈f.val
    · have px:=marginal _ (angle_domain h)
      have py:=marginal _ (angle_domain k)
      simp only [I,X,Y,mem_star,Finset.mem_inter,h,k,and_self,ite_true,A,B,tax]
      linarith only [px.2.2.1,py.2.2.2,face_bound D.normalizedCover pr f h,face_bound D.normalizedCover pr f k,maximum_lower]
    · have px:=(marginal _ (angle_domain h)).1
      have ny : angleAt y f=0:=by simp [angleAt,k]
      simp only [I,X,Y,mem_star,Finset.mem_inter,h,k,and_false,ite_true,ite_false,A,B,ny,tax]
      linarith only [px,face_bound D.normalizedCover pr f h,maximum_lower]
    · have py:=(marginal _ (angle_domain k)).2.1
      have nx : angleAt x f=0:=by simp [angleAt,h]
      simp only [I,X,Y,mem_star,Finset.mem_inter,h,k,false_and,ite_true,ite_false,A,B,nx,tax]
      linarith only [py,face_bound D.normalizedCover pr f k,maximum_lower]
    · simpa [I,X,Y,mem_star,h,k,A,B,angleAt] using tax_nonneg D.normalizedCover pr f
  have paid:=Finset.sum_le_sum (s:=F) (fun f _=>localTax f)
  have ax : (∑ f∈F,A f)=2*Real.pi:=all_angles D.normalizedCover ix xs
  have ay : (∑ f∈F,B f)=2*Real.pi:=all_angles D.normalizedCover iy ys
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,ax,ay,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr xs,Finset.inter_eq_right.mpr ys,Finset.inter_eq_right.mpr isub,
    Finset.sum_const,xc,yc,nsmul_eq_mul,Nat.cast_ofNat] at paid
  have count : (I.card:ℝ)≤2:=by exact_mod_cast ic
  obtain ⟨_,_,_,_,_,small,_⟩:=ten_three M hn hb
  change (∑ f∈F,tax D.rho f)<0.77 at small
  linarith only [paid,count,small,Real.pi_lt_d6]

/-- Every deep site in the ten-shell diagram has degree at most seven. -/
theorem seven_max {ρ : ℝ} (M : StrictModel ρ) (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    {v : Fin M.diagram.m} (deep : v∈deepSites M.diagram.center) : (neighbors M.diagram.center v).card≤7 := by
  let D:=M.diagram
  obtain ⟨x,y,z,G⟩:=three_graph M hn hb
  let k:=fun a=> (neighbors D.center a).card
  have xmem : x∈deepSites D.center:=by rw [G.deep]; simp
  have ymem : y∈deepSites D.center:=by rw [G.deep]; simp
  have zmem : z∈deepSites D.center:=by rw [G.deep]; simp
  have floorX:=(G.degrees x xmem).1
  have floorY:=(G.degrees y ymem).1
  have floorZ:=(G.degrees z zmem).1
  have edgeCap : edgeCount D x y z≤3:=by unfold edgeCount; split_ifs <;> decide
  have census:=G.census
  have sumBound : k x+k y+k z≤19:=by
    dsimp only [k,D] at *
    by_cases e : edgeCount M.diagram x y z=3
    · simp only [e,ite_true] at census; omega
    · simp only [e,ite_false] at census; omega
  by_contra! large
  have eight : k v=8:=by have limit:=(G.degrees v deep).2; dsimp only [k,D]; omega
  have noFive (a : Fin D.m) (ha : a∈deepSites D.center) : k a≠5:=fun five=>
    incompatible M hn hb deep ha eight five
  have nonX:=noFive x xmem; have nonY:=noFive y ymem; have nonZ:=noFive z zmem
  have cover:=deep
  rw [G.deep] at cover
  simp only [Finset.mem_insert,Finset.mem_singleton] at cover
  change 5≤k x at floorX; change 5≤k y at floorY; change 5≤k z at floorZ
  rcases cover with rfl|rfl|rfl <;> omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive
