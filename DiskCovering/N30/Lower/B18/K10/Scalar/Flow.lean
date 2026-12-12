module

public import DiskCovering.N30.Lower.B18.K10.Four.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Scalar.B18Actual.TenScalarFlow
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry B17.FullStars
open scoped BigOperators Classical

def weights (F : Finset Tile) (give : Tile→Site→Int) (g : Site→Int) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  ⟨100000,fun i=>g (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i),fun i=>Four.B18Actual.TenFourPlan.edgeTotal F give t (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i)⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "H" => Pairs.B18Actual.TenPairChart.layers M

theorem face (F : Finset Tile) (give : Tile→Site→Int) (k : Site→Int) (g : Fin M.diagram.m→ℝ)
    (named : ∀v,(k v:ℝ)/100000=g (J v)) (t : Tile) (f : M.diagram.Face) (source : f.val=t.image J)
    (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D g f+Four.B18Actual.TenFourGeometry.taxes M T hb F give t≤(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (weights F give k t):ℝ):=by
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,src⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have phys:f.val={J x,J y,J z}:=by simpa only [src,Finset.image_insert,Finset.image_singleton] using source
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f phys
  have add3 (h : Site→ℝ) : (∑v∈t,h v)=h x+h y+h z:=by
    rw [src,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz];ring
  have ex : t.erase x={y,z}:=by rw [src,Finset.erase_insert (by simp [xy,xz])]
  have ey : t.erase y={x,z}:=by rw [src,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez : t.erase z={x,y}:=by
    rw [src]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  rw [Pairs.B18Actual.TenPairGeometry.cost,phys,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,
    ←named x,←named y,←named z,Four.B18Actual.TenFourGeometry.taxes,add3,ex,ey,ez,
    Four.B18Actual.TenFourGeometry.bond_pair M T hb yz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xy,
    Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J z),Stars.B18Actual.TenStarCorners.squared_symm M (J x) (J y)]
  have out:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (weights F give k t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [phys]) (by simp [phys]) (by simp [phys]) XY XZ YZ
  conv_lhs at out => dsimp only [weights]
  push_cast at out
  dsimp only [x,y,z] at *
  linarith only [out]

theorem total (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (hm : M.diagram.m=30)
    (size : (Pairs.B18Actual.TenPairPlan.whole C).card=22) (shape : (Pairs.B18Actual.TenPairPlan.whole C).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped=true)
    (give : Tile→Site→Int) (k : Site→Int) (g : Fin M.diagram.m→ℝ) (named : ∀v,(k v:ℝ)/100000=g (J v))
    (priced : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights→ℚ) (sound : ∀r,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare r≤priced r) :
    (∑f∈H,Pairs.B18Actual.TenPairGeometry.cost D g f)≤((∑t∈Pairs.B18Actual.TenPairPlan.whole C,priced (weights (Pairs.B18Actual.TenPairPlan.whole C) give k t):ℚ):ℝ):=by
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  obtain ⟨e,original⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm _ src size
  have each (i : ↥F) : Pairs.B18Actual.TenPairGeometry.cost D g (e i).val+Four.B18Actual.TenFourGeometry.taxes M T hb F give i.val≤
      (priced (weights F give k i.val):ℝ):=by
    have h:=face M T hb F give k g named i.val (e i).val (original i)
      ((Finset.checkAll_eq_true _ _).mp shape _ i.property)
    exact h.trans (by exact_mod_cast sound (weights F give k i.val))
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  have clear:(∑i:↥F,Four.B18Actual.TenFourGeometry.taxes M T hb F give i.val)=0:=
    (Finset.sum_coe_sort F (Four.B18Actual.TenFourGeometry.taxes M T hb F give)).trans (Four.B18Actual.TenFourGeometry.canceled_for M T hb F give)
  rw [Finset.sum_add_distrib,e.sum_comp (fun f=>Pairs.B18Actual.TenPairGeometry.cost D g f.val),clear,add_zero] at sum
  rw [Finset.sum_coe_sort F (fun i=>(priced (weights F give k i):ℝ)),
    Finset.sum_coe_sort H (fun f=>Pairs.B18Actual.TenPairGeometry.cost D g f)] at sum
  simpa only [F,Rat.cast_sum] using sum

theorem high_label (v : Site) : J v=T.y ↔ v=Four.B18Actual.TenFourPlan.high:=by
  let I:=interpret M T.P T.ten hb T.x T.y
  have e:I Four.B18Actual.TenFourPlan.high=T.y:=rfl
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  change I (Pairs.B18Actual.TenPairChart.rename _ v)=T.y ↔ v=Four.B18Actual.TenFourPlan.high
  rw [←e,inj.eq_iff]
  rcases v with j|i
  · simp [Pairs.B18Actual.TenPairChart.rename,Four.B18Actual.TenFourPlan.high,own]
  · rfl

def rate (u v : Int) (i : Site) : Int:=(if i=Four.B18Actual.TenFourPlan.low then u else 0)+(if i=Four.B18Actual.TenFourPlan.high then v else 0)+Four.B18Actual.TenFourPlan.corner i

theorem named (u v : Int) (i : Site) :
    (rate u v i:ℝ)/100000=Pairs.B18Actual.TenPairExit.feeAt M T ((u:ℝ)/100000) ((v:ℝ)/100000) (J i):=by
  simp only [Pairs.B18Actual.TenPairExit.feeAt,Four.B18Actual.TenFourGeometry.deep_label M T hb,high_label M T hb,Four.B18Actual.TenFourGeometry.outside M T hb]
  unfold rate Four.B18Actual.TenFourPlan.corner
  by_cases x : i = Four.B18Actual.TenFourPlan.low <;> by_cases y : i = Four.B18Actual.TenFourPlan.high <;> by_cases p : Four.B18Actual.TenFourPlan.owner i = true
  all_goals try (exfalso; rw [x] at y; cases y)
  all_goals simp only [x, y, p, ↓reduceIte]
  all_goals try simp only [Four.B18Actual.TenFourPlan.low, Four.B18Actual.TenFourPlan.high, Four.B18Actual.TenFourPlan.owner, Stars.B18Actual.TenStarGeometry.inside]
  all_goals push_cast
  all_goals norm_num

end
end DiskCovering.N30.Lower.B18.K10.Scalar.B18Actual.TenScalarFlow
