module

public import DiskCovering.N28.Lower.B17.Several.NinePoints

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length_sq sqNorm)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open B16.LowDegree.UnmarkedRing Classification.AnnularReading
open B16.LowDegree.DeepPayment (outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open DiskCovering.N28.Lower.B17.Several.NineChart (Node sh)
open K10.TenOrientation (Triple)
open K10.TenGrid (Contains)
open DiskCovering.N28.Lower.Energy.Area.Network
open OneEar.Core (Edge tagsOf score score_eq ratio floorA)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A) (F : Origin M)

private theorem from_zero (p : Point):sqDist p (0,0)=sqNorm p:=by simp [sqDist,sqNorm]
private theorem norm_ref (b : Bool) (p : Point):sqNorm (reflected b p)=sqNorm p:=by cases b <;> simp [reflected,reflect_norm]
private theorem upper (hn : NormalizedCover d upperRadius) (x : Fin 28):
    sqNorm (reflected M.reverse (d x))≤((ratio^2-1:ℚ):ℝ)*upperRadius^2:=by
  rw [norm_ref,show ((ratio^2-1:ℚ):ℝ)*upperRadius^2=1-upperRadius^2 by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]]
  exact (hn.radial_wall x).le

theorem radial_value (hn : NormalizedCover d upperRadius) (es : List Edge) (c : ℚ) (ok:radial F.near es c) :
    (es.map (score (points M))).sum≤(c:ℝ)*upperRadius^2:=by
  rcases ok with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨rfl,rfl⟩|⟨v,rfl⟩
  · have lo:=boundary_center_far hn.covering (A.rim.support_outer (M.S.edge i))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,score,at_port,at_zero,from_zero,supporter,←length_sq,reflected_length]
    have h:=pow_le_pow_left₀ (show 0≤1-upperRadius by norm_num [upperRadius,upperRadiusQ]) lo 2
    rw [show ((-((ratio-1)^2):ℚ):ℝ)*upperRadius^2= -(1-upperRadius)^2 by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]]
    norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul];linarith only [h]
  · have lo:=shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem (M.S.map i))).2
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,score,at_shell,at_zero,from_zero,←length_sq,reflected_length]
    have h:=pow_le_pow_left₀ (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ]) lo 2
    rw [show ((-((ratio-3)^2):ℚ):ℝ)*upperRadius^2= -(1-3*upperRadius)^2 by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]]
    norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul];linarith only [h]
  · simpa [score,at_node,at_zero,from_zero,pt,norm_ref] using F.close
  · rcases v with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa [score,at_node,at_zero,from_zero,pt] using upper M hn (M.T.node i)
    · simpa [score,at_port,at_zero,from_zero,supporter] using upper M hn (A.rim.support (M.S.edge i))

theorem affine_value (hn : NormalizedCover d upperRadius) (p : List (Fin 4))
    (hit:Contains (mesh p) (F.weights 1) (F.weights 2)) :
    ((affineEdges F.triangle p).map (score (points M))).sum≤(((sqRadius p)^2:ℚ):ℝ)*upperRadius^2:=by
  let u:=K10.TenGrid.center (mesh p)
  let g:=bary M F.triangle (K10.TenGrid.P u)
  have identity: ((affineEdges F.triangle p).map (score (points M))).sum=sqNorm g:=by
    simp only [affineEdges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,score,at_node,at_zero,pt]
    cases h:M.reverse <;> simp [reflected,reflect,sqDist,sqNorm,g,bary,u] <;> ring
  rw [identity]
  simpa only [g,u,Rat.cast_pow,mul_pow] using center_bound M F hn p hit

theorem reject (hn : NormalizedCover d upperRadius) (debt : ℚ) (s : Spec) (r : Row) (gram : check r=true) (checked : inspect debt s r=true)
    (sameBody : s.body=M.body) (near:s.near=F.near)
    (located:∀t,s.face=some t → t=F.triangle ∧ Contains (mesh s.path) (F.weights 1) (F.weights 2))
    (twenty:(20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(debt:ℝ))*upperRadius^2<outerArea A+∑i,area (A.rim.outsideFace i)):False:=by
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r gram (points M)
  intro q hq
  have shape:=List.all_eq_true.mp checked q hq
  cases q with
  | rod u v w l=>
    obtain ⟨rfl,leg⟩:=of_decide_eq_true shape
    rw [sameBody] at leg
    have radius : (U : ℝ) = upperRadius := rfl
    simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical, DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized, radius] using rods M hn u v leg
  | upperNorm z w c=>
    obtain ⟨rfl,rfl⟩:=of_decide_eq_true shape
    simp [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,at_zero,sqNorm]
  | upperArea arcs w cap=>
    obtain ⟨rfl,limit⟩:=of_decide_eq_true shape
    change DiskCovering.N28.Lower.Energy.Area.Network.area (chain s.body) (points M)≤(cap:ℝ)*upperRadius^2
    rw [sameBody,chain_area]
    have ideal : (floorA:ℝ)*upperRadius^2≤Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2:=mul_le_mul_of_nonneg_right B16.LowDegree.DeepPayment.lower_area (sq_nonneg _)
    have coeff:(debt:ℝ)-20*(floorA:ℝ)≤cap:=by exact_mod_cast limit
    nlinarith only [twenty,ideal,mul_le_mul_of_nonneg_right coeff (sq_nonneg upperRadius)]
  | weightedArea as w cap es=>
    obtain ⟨rfl,old|localBound⟩:=of_decide_eq_true shape
    · rw [near] at old
      change 0/2+(es.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value _)).sum≤_
      rw [zero_div,zero_add,score_eq];exact radial_value M F hn _ _ old
    · cases eq:s.face with
      | none=>simp [eq] at localBound
      | some t=>
        obtain ⟨rfl,hit⟩:=located _ eq
        obtain ⟨esEq,rfl⟩:=of_decide_eq_true (by simpa only [eq,Option.any_some] using localBound)
        change 0/2+(es.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value _)).sum≤_
        rw [zero_div,zero_add,score_eq,esEq];exact affine_value M F hn _ hit
  | _=>simp [allowed] at shape

end
end DiskCovering.N28.Lower.B17.Several.Nine
