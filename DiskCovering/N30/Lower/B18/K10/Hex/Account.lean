module

public import DiskCovering.N30.Lower.B18.K10.Hex.Plan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexPlan Separator.B18Actual.TenSeparatorSides
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "B" => Four.B18Actual.TenFourGeometry.bond M T hb
local notation "sq" => TwoEars.Fan.Zero.sideSq D

def expense (C : Finset Tile) (t : Tile) := ∑x∈t,((shares C t x:ℝ)/100000)*B (t.erase x)

theorem coverage (C : Finset Tile) (ok : «matches» C=true) :
    (∑t∈Pairs.B18Actual.TenPairPlan.whole C,expense M T hb C t)=(43302/100000:ℝ)*∑i : Fin 6,
      sq (I (q C i)) (I (q C (finRotate _ i))):=by
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  let bill:=fun (t:Tile) (x:Site) (i:Fin 6)=>
    if t=(receiver C i).1 ∧ x=(receiver C i).2 then (43302/100000:ℝ)*B (t.erase x) else 0
  have split (t : Tile) (x : Site) : ((shares C t x:ℝ)/100000)*B (t.erase x)=∑i,bill t x i:=by
    simp only [shares,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:t=(receiver C i).1 ∧ x=(receiver C i).2 <;> simp [h,bill]
  have swap (t:Tile) : expense M T hb C t=∑i:Fin 6,∑x∈t,bill t x i:=by
    simp_rw [expense,split,Finset.sum_comm (s:=t) (t:=(Finset.univ : Finset (Fin 6)))]
  have support:= (Bool.and_eq_true_iff.mp ok).2
  have each (i:Fin 6) :
      (∑t∈F,∑x∈t,bill t x i)=(43302/100000:ℝ)*sq (I (q C i)) (I (q C (finRotate _ i))):=by
    obtain ⟨present,corner,side,ne⟩:=of_decide_eq_true (List.all_eq_true.mp support i (List.mem_finRange _))
    let a:=(receiver C i).1;let b:=(receiver C i).2
    rw [Finset.sum_eq_single a]
    · simp only [bill,a,true_and,Finset.sum_ite_eq',corner,ite_true]
      rw [side,edge,Four.B18Actual.TenFourGeometry.bond_pair M T hb ne]
      rfl
    · intro t _ diff
      apply Finset.sum_eq_zero
      intro x _
      simp only [bill]; split_ifs with h; exact (diff h.1).elim; rfl
    · exact fun np=>(np present).elim
  simp_rw [swap]
  rw [Finset.sum_comm (s:=F) (t:=Finset.univ),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>each i)

theorem local_face (C : Finset Tile) (t : Tile) (f : M.diagram.Face) (named : f.val=t.image J)
    (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T 0 0) f-(if marked t then area f upperRadius else 0)+
      expense M T hb C t+Four.B18Actual.TenFourGeometry.taxes M T hb (Pairs.B18Actual.TenPairPlan.whole C) (give C (Pairs.B18Actual.TenPairPlan.whole C)) t≤
      (DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.price (recipe C (Pairs.B18Actual.TenPairPlan.whole C) t):ℝ):=by
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,src⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have realf:f.val={J x,J y,J z}:=by simpa only [src,Finset.image_insert,Finset.image_singleton] using named
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f realf
  have turn (s:Site) : (Four.B18Actual.TenFourPlan.corner s:ℝ)/100000=Pairs.B18Actual.TenPairExit.feeAt M T 0 0 (J s):=by
    have h:=Scalar.B18Actual.TenScalarFlow.named M T hb 0 0 s
    simpa [Scalar.B18Actual.TenScalarFlow.rate] using h
  have add3 (g : Site→ℝ) : (∑v∈t,g v)=g x+g y+g z:=by
    rw [src,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz];ring
  have ex:t.erase x={y,z}:=by rw [src,Finset.erase_insert (by simp [xy,xz])]
  have ey:t.erase y={x,z}:=by rw [src,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez:t.erase z={x,y}:=by
    rw [src]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  rw [Pairs.B18Actual.TenPairGeometry.cost,realf,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,←turn x,←turn y,←turn z,
    expense,Four.B18Actual.TenFourGeometry.taxes,add3,add3,ex,ey,ez,
    Four.B18Actual.TenFourGeometry.bond_pair M T hb yz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xy,
    Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J z),Stars.B18Actual.TenStarCorners.squared_symm M (J x) (J y)]
  have h:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (recipe C F t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [realf]) (by simp [realf]) (by simp [realf]) XY XZ YZ
  have hprice : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe C F t):ℝ)≤(DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.price (recipe C F t):ℝ):=
    by exact_mod_cast DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs.sound (recipe C F t)
  conv_lhs at h => dsimp only [recipe]
  cases hmark:marked t <;> simp [weight,hmark] at h ⊢ <;> dsimp only [x,y,z,F] at h ⊢ <;> linarith only [h,hprice]

end
end DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexAccount
