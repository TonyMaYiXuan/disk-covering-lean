module

public import DiskCovering.N30.Lower.B18.K10.Zero.Plan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCover
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroPlan Stars.B18Actual.TenStarGeometry
open B16.StarFaceGeometry Pairs.B18Actual.TenPairGeometry
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

private theorem pi_fee (h : ℚ) : (h:ℝ)*Real.pi≤(((⌈1000000*h*Pairs.B18Actual.TenPairAxis.πend h⌉:Int):ℚ)/1000000:ℚ):=by
  have pi : (h:ℝ)*Real.pi≤(h:ℝ)*(Pairs.B18Actual.TenPairAxis.πend h:ℝ):=by
    by_cases sign:0≤h
    · exact mul_le_mul_of_nonneg_left (by simpa [Pairs.B18Actual.TenPairAxis.πend,sign] using Real.pi_lt_d6.le) (by exact_mod_cast sign)
    · exact mul_le_mul_of_nonpos_left (by simpa [Pairs.B18Actual.TenPairAxis.πend,sign] using Real.pi_gt_d6.le) (by exact_mod_cast le_of_not_ge sign)
  have floor : h*Pairs.B18Actual.TenPairAxis.πend h≤((⌈1000000*h*Pairs.B18Actual.TenPairAxis.πend h⌉:Int):ℚ)/1000000:=by
    linarith only [Int.le_ceil (1000000*h*Pairs.B18Actual.TenPairAxis.πend h)]
  exact pi.trans (by exact_mod_cast floor)

theorem cells_at (q v : ℚ) (J : Site→Fin D.m) (g : Fin D.m→ℝ)
    (rateEq : ∀x,g (J x)=(rate q v x:ℝ)) (F : Finset Tile) (f : Tile→D.Face)
    (source : ∀t∈F,(f t).val=t.image J) (a : Atom) (use : a.valid q v F=true)
    (present : ∀t∈a.cells,t∈F)
    (corners : ∀z r,a=.corner z r → z.valid F=true → Function.Injective (J ∘ z.link) ∧ (∀i,J z.hub≠J (z.link i))) :
    ((a.cells.map (fun t=>cost D g (f t))).sum)≤(a.fare q v:ℝ):=by
  have names (x y z : Site) (on : ({x,y,z}:Tile)∈F) : (f {x,y,z}).val={J x,J y,J z}:=by simpa using source _ on
  have upper:=D.rho_lt.trans radius_lt_upperRadius
  cases a with
  | one x y z r=>
    obtain ⟨registered,rx,rz⟩:=of_decide_eq_true use
    let t:Tile:={x,y,z}
    have ft:=(names x y z (present t (by simp [TenZeroPlan.Atom.cells,t])))
    obtain ⟨xy,xz,yz⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f t) ft
    have member : J x∈(f t).val:=by rw [ft];simp
    have one:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar rfl rfl (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.single_ok registered) (angle_domain member)
    have face:=face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) (f t) member
    have scale : area (f t) upperRadius≤area (f t) D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
      (by have p:=Classification.OwnerAreaBudget.positive_radius D;positivity) (by have p:=pow_le_pow_left₀ D.radius_nonneg upper.le 2;linarith only [p])
    have val:=rewrite_cost D g (f t) (J x) (J y) (J z) ft xy xz yz
      (h:=(rate q v y:ℝ)) (v:=(r.1:ℝ)) (by rw [rateEq,rx,Rat.cast_add]) (rateEq y) (by rw [rateEq,rz])
    simp only [TenZeroPlan.Atom.cells,TenZeroPlan.Atom.fare,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rat.cast_add]
    change cost D g (f t)≤_
    linarith only [val,scale,face,one,pi_fee (rate q v y)]
  | pair x a y z r=>
    obtain ⟨registered,rx,ra,ry,rz⟩:=of_decide_eq_true use
    let t:Tile:={x,y,z};let s:Tile:={a,y,z}
    have ft:=names x y z (present t (by simp [TenZeroPlan.Atom.cells,t]))
    have fs:=names a y z (present s (by simp [TenZeroPlan.Atom.cells,s]))
    obtain ⟨xy,xz,yz⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f t) ft
    obtain ⟨ay,az,_⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f s) fs
    have left:=apex D (f t) (J x) (J y) (J z) ft (r.1:ℝ) upper
    have right:=apex D (f s) (J a) (J y) (J z) fs (-(r.2.1:ℝ)) upper
    have L:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
      (D.witness_rods (f t) (show J y∈(f t).val by rw [ft];simp)) (D.witness_rods (f t) (show J z∈(f t).val by rw [ft];simp))
    let d:=length (vsub (D.center (J y)) (D.center (J z)))/(2*upperRadius)
    have wt:=rewrite_cost D g (f t) (J x) (J y) (J z) ft xy xz yz (h:=0) (v:=(r.1:ℝ))
      (by rw [rateEq,rx,zero_add]) (by rw [rateEq,ry,Rat.cast_zero]) (by rw [rateEq,rz,Rat.cast_zero])
    have ws:=rewrite_cost D g (f s) (J a) (J y) (J z) fs ay az yz (h:=0) (v:=-(r.2.1:ℝ))
      (by rw [rateEq,ra,Rat.cast_neg,zero_add]) (by rw [rateEq,ry,Rat.cast_zero]) (by rw [rateEq,rz,Rat.cast_zero])
    have rpos:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    have hi:d≤1:=by
      apply (div_le_one (by positivity : 0<2*upperRadius)).mpr
      change length (vsub (D.center (J y)) (D.center (J z)))≤2*D.rho at L
      linarith only [L,upper]
    have joint:=Pairs.B18Actual.TenPairAxis.pair_at (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCells.pair_ok registered) (d:=d) (by dsimp [d]; exact div_nonneg (length_nonneg _) (by positivity)) hi
    simp only [TenZeroPlan.Atom.cells,TenZeroPlan.Atom.fare,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change cost D g (f t)+cost D g (f s)≤_
    change _≤chordCapacity _ d at left right
    linarith only [wt,ws,left,right,joint]
  | corner z r=>
    obtain ⟨ok,data⟩:=Bool.and_eq_true_iff.mp use
    obtain ⟨registered,hub,deep,left,owner,right⟩:=of_decide_eq_true data
    have all:=(of_decide_eq_true ok).2.2
    have named (i : Fin 4) : (f (z.row i)).val={J z.hub,J (z.link i),J (z.link (i+1))}:=by
      simpa [TenZeroMount.Corner.row] using source _ (all i)
    obtain ⟨distinct,apart⟩:=corners z r rfl ok
    have bill:=DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCost.actual D (J z.hub) (J ∘ z.link) (f ∘ z.row) distinct
      apart named g r.1 r.2 (DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroRates.paid r registered)
      (by rw [rateEq,hub,Rat.cast_zero]) (by simp [Function.comp_apply,rateEq,deep])
      (by simp [Function.comp_apply,rateEq,left]) (by norm_num [Function.comp_apply,rateEq,owner])
      (by simp [Function.comp_apply,rateEq,right])
    simpa only [TenZeroPlan.Atom.cells,TenZeroPlan.Atom.fare,List.map_map,←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Rat.cast_add,Rat.cast_ofScientific] using bill

theorem cells (q v : ℚ) (J : Site→Fin D.m) (injective : Function.Injective J) (g : Fin D.m→ℝ)
    (rateEq : ∀x,g (J x)=(rate q v x:ℝ)) (F : Finset Tile) (f : Tile→D.Face)
    (source : ∀t∈F,(f t).val=t.image J) (a : Atom) (use : a.valid q v F=true)
    (present : ∀t∈a.cells,t∈F) :
    ((a.cells.map (fun t=>cost D g (f t))).sum)≤(a.fare q v:ℝ):=by
  apply cells_at D q v J g rateEq F f source a use present
  intro z r _ ok
  have F4:=of_decide_eq_true ok
  exact ⟨injective.comp F4.1,fun i=>injective.ne (F4.2.1 i)⟩

end
end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCover
