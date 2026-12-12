module

public import DiskCovering.N28.Lower.Minimality.Routes16
public import DiskCovering.N28.Lower.Minimality.ThreeFanActual
meta import DiskCovering.N28.Lower.Minimality.Routes16
meta import DiskCovering.N28.Lower.Minimality.ThreeFanActual

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeFan
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerCycleRotation (shifted next_shift)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} {h16 : C.count=16}
variable (A : Frame d σ C)

private def weight {m : Nat} (i : Fin m) (rev : Bool) (k : Fin m) : Nat :=
  (if k=(finRotate m).symm i then (if rev then 1 else 2) else 0)+
  (if k=i then (if rev then 2 else 1) else 0)

private theorem pair_weights {m : Nat} (hm : m=9 ∨ m=10) (i j : Fin m) (ne : i≠j) :
    ∃ x y : Bool,∀ s,weight i x s+weight j y s≤2 := by
  have h9 : ∀ i j : Fin 9,i≠j → ∃ x y : Bool,∀ s,weight i x s+weight j y s≤2 := by native_decide
  have h10 : ∀ i j : Fin 10,i≠j → ∃ x y : Bool,∀ s,weight i x s+weight j y s≤2 := by native_decide
  rcases hm with rfl|rfl
  · exact h9 _ _ ne
  · exact h10 _ _ ne

private theorem weighted (i : Fin A.rim.size) (rev : Bool) :
    (∑ j : Fin A.rim.size,(weight i rev j:ℝ)*loss (A.rim.outsideFace j))=
      2*payment rev (A.rim.outsideFace (incoming A i)) (A.rim.outsideFace i) := by
  let D (j : Fin A.rim.size) := loss (A.rim.outsideFace j)
  have piece (j : Fin A.rim.size) :
      (weight i rev j:ℝ)*D j=
        (if j=(finRotate A.rim.size).symm i then (if rev then (1:ℝ) else 2)*D j else 0)+
        (if j=i then (if rev then (2:ℝ) else 1)*D j else 0) := by
    cases rev <;> simp only [weight] <;> split_ifs <;> push_cast <;> ring
  change (∑ j : Fin A.rim.size,(weight i rev j:ℝ)*D j)=_
  simp_rw [piece]
  rw [Finset.sum_add_distrib]
  cases rev <;> simp [D,payment,incoming,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous] <;> ring

private theorem payments {R : Perimeter C h16} {i j : Fin A.rim.size} (F : Original A R i)
    (G : Original A R j) (ne : i≠j) (hn : NormalizedCover d upperRadius) (hm : A.rim.size=9 ∨ A.rim.size=10) :
    ∃ x y : Bool,payment x F.cap.left F.cap.right+payment y G.cap.left G.cap.right≤
      ∑ s,loss (A.rim.outsideFace s) := by
  obtain ⟨x,y,h⟩ := pair_weights hm i j ne
  refine ⟨x,y,?_⟩
  rw [F.left,F.right,G.left,G.right]
  let D (s : Fin A.rim.size) := loss (A.rim.outsideFace s)
  have step (s : Fin A.rim.size) : (weight i x s:ℝ)*D s+(weight j y s:ℝ)*D s≤2*D s := by
    have H : (weight i x s:ℝ)+(weight j y s:ℝ)≤2 := by exact_mod_cast h s
    exact (add_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr (face_max hn _)))
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => step s)
  simp only [D,Finset.sum_add_distrib,←Finset.mul_sum,weighted] at H
  linarith only [H]

private theorem exclude_pair (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) (B : DiskCovering.N28.Lower.Minimality.Central27.Routes16 A) (no : IsEmpty (OwnerFace d))
    (Q : originalBlock A.root=interiorSites d) (i j : Fin A.rim.size) (ne : i≠j)
    (hi : A.advance i=3) (hj : A.advance j=3) : False := by
  let R := perimeter A hn h16 no
  obtain ⟨F⟩ := original A R hn hs hp Q no i hi
  obtain ⟨G⟩ := original A R hn hs hp Q no j hj
  let e := finCongr h16.symm
  let θ (k : Fin 16) := delta C (e k)
  let v (k : Fin 16) := ownerCost C (e k)-value (R.face k)
  let E := chain F.a ∪ chain G.a
  have dis := Original.disjoint A F G ne
  have c6 : E.card=6 := by rw [Finset.card_union_of_disjoint dis]; simp [chain]
  have c10 : Eᶜ.card=10 := by rw [Finset.card_compl,Fintype.card_fin,c6]
  have part (f : Fin 16 → ℝ) : (∑ k∈Eᶜ,f k)+(∑ k∈chain F.a,f k)+(∑ k∈chain G.a,f k)=∑ k,f k := by
    rw [add_assoc,←Finset.sum_union dis]
    exact Finset.sum_compl_add_sum E f
  have csum (a : Fin 16) : (∑ k∈chain a,θ k)=gap3 h16 a := by
    rw [chain,Finset.sum_map,Fin.sum_univ_three]; rfl
  have vsum {s : Fin A.rim.size} (H : Original A R s) :
      (∑ k∈chain H.a,v k)=∑ j : Fin 3,
        (ownerCost C (shifted h16 H.a (Fin.ofNat 16 j.val))-value (H.cap.face j)) := by
    rw [chain,Finset.sum_map]
    simp only [H.faces]
    rfl
  have full : (∑ k,θ k)=2*Real.pi := by
    rw [show (∑ k,θ k)=∑ a,delta C a from e.sum_comp (delta C)]
    have turn : ∑ i, Classification.OwnerJensen.edgeTurn C i = 1 :=
      Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
    simp only [delta,←Finset.mul_sum,turn,mul_one]
  have sums := part θ
  rw [full,csum,csum] at sums
  have budget := cost_bound A R hn
  change (∑ k,v k)+(∑ s,loss (A.rim.outsideFace s))≤20*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.A at budget
  obtain ⟨x,y,spent⟩ := payments A F G ne hn (B.supports.imp And.left And.left)
  have fpaid := F.cap.priced hn x
  have gpaid := G.cap.priced hn y
  rw [←vsum F] at fpaid
  rw [←vsum G] at gpaid
  have per (k : Fin 16) : (slope:ℝ)*θ k-1749/1000≤v k+DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.A := by
    have H := ordinary hn (e k) (R.edge k)
    dsimp [v,θ]
    linarith only [H]
  have rest := Finset.sum_le_sum (s:=Eᶜ) (fun k _ => per k)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,c10,nsmul_eq_mul,
    Nat.cast_ofNat] at rest
  have total := part v
  have root : Real.sqrt 3≤17320509/10000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have turns := congrArg (fun r : ℝ => (slope:ℝ)*r) sums
  norm_num [slope,DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.A] at rest turns fpaid gpaid budget
  linarith only [rest,turns,total,fpaid,gpaid,budget,spent,root,Real.pi_gt_d6]

/-- There is at most one three-step shell fan in the actual saturated
twenty-seven-site disk, including when the two putative caps are adjacent. -/
theorem unique (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) (B : DiskCovering.N28.Lower.Minimality.Central27.Routes16 A) (no : IsEmpty (OwnerFace d))
    (Q : originalBlock A.root=interiorSites d) :
    (Finset.univ.filter (fun i => A.advance i=3)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra h
  exact exclude_pair A hn hs hp h16 B no Q i j h (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N28.Lower.Minimality.ThreeFan
