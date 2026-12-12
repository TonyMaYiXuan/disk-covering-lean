module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.B15.ManySearch

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyAreas
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open DiskCovering.N28.Lower.B15.ManyShapes Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} {rev : Bool} {S : Reading k A.rim.size rev} (L : DiskCovering.N28.Lower.B15.ManyChart.FrameSites S)

def original (i : Site) := reflected rev (d (L.T.node (node (i.val-30))))
theorem at_node (i : Node) : original L (DiskCovering.N28.Lower.B15.ManyNodes.site i)=reflected rev (d (L.T.node i)) := by
  have h : 30+i.val<86:=by have:=i.isLt; omega
  simp [original,DiskCovering.N28.Lower.B15.ManyNodes.site,siteAt,node,Fin.ofNat,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt i.isLt]

theorem triangles (hn : NormalizedCover d upperRadius) {t : DiskCovering.N28.Lower.B15.ManyNodes.Triple} (ht : DiskCovering.N28.Lower.B15.ManyNodes.corners t∈L.T.patch) :
    area (tri t) (original L)≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 :=by
  let f : VoronoiFace d:=⟨L.T.push (DiskCovering.N28.Lower.B15.ManyNodes.corners t),(Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1⟩
  have near (v : Node) (hv : v∈DiskCovering.N28.Lower.B15.ManyNodes.corners t) :
      sqDist (reflected rev f.witness) (original L (DiskCovering.N28.Lower.B15.ManyNodes.site v))≤upperRadius^2:=by
    rw [at_node,reflected_distance]
    exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩))
  have bound:=Classification.FaceBudget.triangle_bound (near t.1 (by simp [DiskCovering.N28.Lower.B15.ManyNodes.corners])) (near t.2.1 (by simp [DiskCovering.N28.Lower.B15.ManyNodes.corners]))
    (near t.2.2 (by simp [DiskCovering.N28.Lower.B15.ManyNodes.corners]))
  have cap : 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤
      (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * upperRadius^2 :=
    mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
  change area [⟨DiskCovering.N28.Lower.B15.ManyNodes.site t.1,DiskCovering.N28.Lower.B15.ManyNodes.site t.2.1,1⟩,⟨DiskCovering.N28.Lower.B15.ManyNodes.site t.2.1,DiskCovering.N28.Lower.B15.ManyNodes.site t.2.2,1⟩,
    ⟨DiskCovering.N28.Lower.B15.ManyNodes.site t.2.2,DiskCovering.N28.Lower.B15.ManyNodes.site t.1,1⟩] (original L)≤_
  simp only [area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,add_zero]
  linarith only [bound,cap]

theorem cut (hn : NormalizedCover d upperRadius) (M : Mark) (ok : safe k M L.T.patch=true)
    (Z : Site→Point) (coord : ∀ i,legitimate k M.shape i → Z i=original L (moveSite k M i))
    (c : Cut) (hc : c∈cuts k M.shape) : area (emitted k M.shape c) Z≤c.count*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  have tests:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at tests
  obtain ⟨⟨⟨⟨mapping,domain⟩,counts⟩,faces⟩,chain⟩:=tests
  let fs:=fill L.T.patch (c.polygon.map (place k M))
  have mapped : area (emitted k M.shape c) Z=area (priced k M c) (original L):=by
    rw [←mapping]
    unfold area
    simp only [List.map_map]
    congr 2
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply,moveArc,coord e.i (domain e he).1,coord e.j (domain e he).2]
  have sum (l : List DiskCovering.N28.Lower.B15.ManyNodes.Triple) (f : ∀ t∈l,DiskCovering.N28.Lower.B15.ManyNodes.corners t∈L.T.patch) :
      area (l.flatMap tri) (original L)≤l.length*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2:=by
    induction l with
    | nil=>simp [area]
    | cons t l ih=>
      rw [List.flatMap_cons,B16.LowDegree.PortBalance.area_append]
      have hs:=ih (fun t ht=>f t (List.mem_cons_of_mem _ ht))
      have ht:=triangles L hn (f t List.mem_cons_self)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  rw [mapped,B16.LowDegree.PortBalance.sound _ _ chain (original L)]
  have remain:=sum fs faces
  have factor : 0≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2:=by norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]; positivity
  have n : (fs.length:ℝ)≤c.count:=by exact_mod_cast counts
  linarith only [remain,mul_le_mul_of_nonneg_right n factor]

end
end DiskCovering.N28.Lower.B15.ManyAreas
