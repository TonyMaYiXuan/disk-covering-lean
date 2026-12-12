module

public import DiskCovering.N30.Lower.B18.K10.Caps.Chain
public import DiskCovering.N30.Lower.B18.K10.Zero.Cover

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainPhysical
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainRates Pairs.B18Actual.TenPairGeometry
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "sq" => TwoEars.Fan.Zero.sideSq D
def g (r : Row) :=Bare.B18Actual.TenBareAngle.feeAt M T ((r.p:ℝ)/100000) ((r.x:ℝ)/100000) ((r.y:ℝ)/100000)

theorem named (r : Row) (v : Site) : g M T r (J v)=(level r v:ℝ):=by
  let high : Site:=.inr (.inr true)
  have xl:=Four.B18Actual.TenFourGeometry.deep_label M T hb v
  have yr:J v=T.y ↔ v=high:=by
    let I:=interpret M T.P T.ten hb T.x T.y
    have same:I high=T.y:=rfl
    have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
    change I (Pairs.B18Actual.TenPairChart.rename _ v)=T.y ↔ v=high
    rw [←same,inj.eq_iff]
    rcases v with j|i
    · simp [Pairs.B18Actual.TenPairChart.rename,high,own]
    · rfl
  unfold g Bare.B18Actual.TenBareAngle.feeAt
  simp only [xl,yr,Four.B18Actual.TenFourGeometry.outside]
  rcases v with j|i
  · norm_num [level,high,Four.B18Actual.TenFourPlan.low,Four.B18Actual.TenFourPlan.owner,inside]; ring
  · rcases i with s|d
    · norm_num [level,high,Four.B18Actual.TenFourPlan.low,Four.B18Actual.TenFourPlan.owner,inside]
    · cases d <;> norm_num [level,high,Four.B18Actual.TenFourPlan.low,Four.B18Actual.TenFourPlan.owner,inside]

theorem pieces (r : Row) (short:sq T.x T.y≤((r.high:ℝ)/1000)^2)
    (F : Finset Tile) (f : Tile→M.diagram.Face) (source : ∀t∈F,(f t).val=t.image J)
    (m : Mark) (ok : m.paid r=true) (present : ∀t∈m.faces,t∈F) :
    (m.faces.map fun t=>cost D (g M T r) (f t)).sum≤(m.cost r:ℝ):=by
  have names (x y z : Site) (on : ({x,y,z}:Tile)∈F) : (f {x,y,z}).val={J x,J y,J z}:=by simpa using source _ on
  have upper:=M.diagram.rho_lt.trans radius_lt_upperRadius
  cases m with
  | pair x a y z deal=>
    obtain ⟨record,rx,ra,ry,rz⟩:=of_decide_eq_true ok
    let t:Tile:={x,y,z};let s:Tile:={a,y,z}
    have ft:=names x y z (present t (by simp [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,t]))
    have fs:=names a y z (present s (by simp [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,s]))
    obtain ⟨xy,xz,yz⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f t) ft
    obtain ⟨ay,az,_⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f s) fs
    have left:=apex D (f t) (J x) (J y) (J z) ft (deal.1:ℝ) upper
    have right:=apex D (f s) (J a) (J y) (J z) fs (-(deal.2.1:ℝ)) upper
    have L:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
      (M.diagram.witness_rods (f t) (show J y∈(f t).val by rw [ft];simp)) (M.diagram.witness_rods (f t) (show J z∈(f t).val by rw [ft];simp))
    let d:=length (vsub (M.diagram.center (J y)) (M.diagram.center (J z)))/(2*upperRadius)
    have wt:=rewrite_cost D (g M T r) (f t) (J x) (J y) (J z) ft xy xz yz (h:=0) (v:=(deal.1:ℝ))
      (by rw [named,rx,zero_add]) (by rw [named,ry,Rat.cast_zero]) (by rw [named,rz,Rat.cast_zero])
    have ws:=rewrite_cost D (g M T r) (f s) (J a) (J y) (J z) fs ay az yz (h:=0) (v:=-(deal.2.1:ℝ))
      (by rw [named,ra,Rat.cast_neg,zero_add]) (by rw [named,ry,Rat.cast_zero]) (by rw [named,rz,Rat.cast_zero])
    have rpos:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    have hi:d≤1:=by
      apply (div_le_one (by positivity : 0<2*upperRadius)).mpr
      change length (vsub (M.diagram.center (J y)) (M.diagram.center (J z)))≤2*M.diagram.rho at L
      linarith only [L,upper]
    have joint:=Pairs.B18Actual.TenPairAxis.pair_at (DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainRates.pair record) (d:=d) (by dsimp [d]; exact div_nonneg (length_nonneg _) (by positivity)) hi
    simp only [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change cost D (g M T r) (f t)+cost D (g M T r) (f s)≤_
    change _≤chordCapacity _ d at left right
    linarith only [wt,ws,left,right,joint]
  | outer x y z=>
    obtain ⟨amount,rx,ry,rz⟩:=of_decide_eq_true ok
    let t:Tile:={x,y,z}
    have ft:=names x y z (present t (by simp [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,t]))
    obtain ⟨xy,xz,yz⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f t) ft
    have value:=rewrite_cost D (g M T r) (f t) (J x) (J y) (J z) ft xy xz yz (h:=0) (v:=-(r.p:ℝ)/100000)
      (by rw [named,rx];norm_num) (by simp [named,ry]) (by simp [named,rz])
    have mem : J x∈(f t).val:=by rw [ft];simp
    have angle:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar rfl rfl (DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainRates.solo r amount) (angle_domain mem)
    have single:=face_bound M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) (f t) mem
    have scale : area (f t) upperRadius≤area (f t) M.diagram.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
      (by have p:=Classification.OwnerAreaBudget.positive_radius D;positivity) (by have p:=pow_le_pow_left₀ M.diagram.radius_nonneg upper.le 2;linarith only [p])
    simp only [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change cost D (g M T r) (f t)≤_
    push_cast at angle
    linarith only [value,angle,single,scale]
  | axial z=>
    obtain ⟨zero,negative⟩:=of_decide_eq_true ok
    let t:Tile:={low,high,z}
    have ft:=names low high z (present t (by simp [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,t]))
    obtain ⟨xy,xz,yz⟩:=Pairs.B18Actual.TenPairSum.distinct3 D (f t) ft
    have act:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D upper (tri r) (f t) (x:=J low) (y:=J high) (z:=J z)
      (by rw [ft];simp) (by rw [ft];simp) (by rw [ft];simp) xy xz yz
    have harea : (tri r).area=100000:=rfl
    have ha0 : (tri r).angle 0=r.x:=rfl
    have ha1 : (tri r).angle 1=r.y:=rfl
    have ha2 : (tri r).angle 2=0:=rfl
    have he0 : (tri r).edge 0=0:=rfl
    have he1 : (tri r).edge 1=0:=rfl
    have he2 : (tri r).edge 2=r.dd:=rfl
    rw [harea,ha0,ha1,ha2,he0,he1,he2] at act
    push_cast at act
    change (100000:ℝ)/100000*_+(r.x:ℝ)/100000*_+(r.y:ℝ)/100000*_+(0:ℝ)/100000*_+
      (0*sq (J z) (J high)+0*sq (J low) (J z)+(r.dd:ℝ)*sq (J high) (J low))/100000≤_ at act
    have eq : sq (J high) (J low)=sq T.x T.y:=Stars.B18Actual.TenStarCorners.squared_symm M T.y T.x
    rw [eq] at act
    have ed:=mul_le_mul_of_nonpos_left short (show (r.dd:ℝ)/100000≤0 from div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast negative) (by norm_num))
    have sz : g M T r (J z)=0:=by simp [named,zero]
    simp only [DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces,DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change cost D (g M T r) (f t)≤(dds r:ℝ)
    rw [Pairs.B18Actual.TenPairGeometry.cost,ft,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz,sz,named,named]
    simp only [dds,low,high,level];push_cast
    dsimp only [low,high] at act
    linarith only [act,ed]

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Row) (short : sq T.x T.y≤((r.high:ℝ)/1000)^2) (q : ℚ) (result : ceiling r (Pairs.B18Actual.TenPairPlan.whole C)=some q) :
    Ears.B18Actual.TenEarCenter.inside M ((r.p:ℝ)/100000)≤(q:ℝ):=by
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  let marks:=assemble r 22 F
  let all:=marks.flatMap DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces
  unfold ceiling at result
  dsimp only at result
  split at result
  next accepted=>
    obtain ⟨size,unique,complete,paid⟩:=accepted
    obtain ⟨e,source⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm C src size
    let f:=fun t : Tile=>if h:t∈F then (e ⟨t,h⟩).val else (e ⟨Pairs.B18Actual.TenPairPlan.rim 0,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩).val
    have original (t : Tile) (h:t∈F) : (f t).val=t.image J:=by simpa only [f,dite_eq_left h] using source ⟨t,h⟩
    let fee:=fun t=>cost D (g M T r) (f t)
    have piece (a : Mark) (h:a∈marks) : (a.faces.map fee).sum≤(a.cost r:ℝ):=by
      apply pieces M T hb r short F f original a (List.all_eq_true.mp paid a h)
      intro t ht
      dsimp only [F]; rw [←complete]
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h,ht⟩)
    have telescope (L : List Mark) (bound : ∀a∈L,a∈marks) :
        ((L.flatMap DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.faces).map fee).sum≤(((L.map (DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain.Mark.cost r)).sum:ℚ):ℝ):=by
      induction L with
      | nil=>simp
      | cons a t ih=>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Rat.cast_add]
        exact add_le_add (piece a (bound a (by simp))) (ih (fun z hz=>bound z (List.mem_cons_of_mem _ hz)))
    have left : (all.map fee).sum=∑t∈Pairs.B18Actual.TenPairChart.layers M, Pairs.B18Actual.TenPairGeometry.cost D (g M T r) t:=by
      calc
        _=∑t∈all.toFinset,fee t:=(List.sum_toFinset _ unique).symm
        _=∑v : ↥F,fee v.val:=by dsimp only [F]; rw [complete]; exact (Finset.sum_coe_sort (Pairs.B18Actual.TenPairPlan.whole C) fee).symm
        _=∑v : ↥F,Pairs.B18Actual.TenPairGeometry.cost D (g M T r) (e v).val:=Finset.sum_congr rfl (fun v _=>by simp only [fee,f]; split_ifs with h; rfl; exact (h v.property).elim)
        _=∑v : ↥(Pairs.B18Actual.TenPairChart.layers M),Pairs.B18Actual.TenPairGeometry.cost D (g M T r) v.val:=e.sum_comp (fun v=>Pairs.B18Actual.TenPairGeometry.cost D (g M T r) v.val)
        _=_:=Finset.sum_coe_sort (Pairs.B18Actual.TenPairChart.layers M) (fun v=>Pairs.B18Actual.TenPairGeometry.cost D (g M T r) v)
    have total:=telescope marks (fun _ h=>h)
    change (all.map fee).sum≤_ at total
    rw [left] at total
    have account:=Bare.B18Actual.TenBareAngle.account_at M T ((r.p:ℝ)/100000) ((r.x:ℝ)/100000) ((r.y:ℝ)/100000)
    change (∑t∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (g M T r) t)=Ears.B18Actual.TenEarCenter.inside M ((r.p:ℝ)/100000)+
      ((r.x:ℝ)/100000+(r.y:ℝ)/100000)*(2*Real.pi) at account
    have id:=Option.some.inj result
    rw [←id];push_cast
    dsimp only [marks] at total; push_cast at total
    linarith only [total,account,Stars.B18Actual.TenStarZero.lower_price r.x,Stars.B18Actual.TenStarZero.lower_price r.y]
  next=>contradiction

end
end DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainPhysical
