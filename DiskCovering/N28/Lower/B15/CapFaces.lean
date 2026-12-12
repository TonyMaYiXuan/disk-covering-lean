module

public import DiskCovering.N28.Lower.B15.CapContour
public import DiskCovering.N28.Lower.Minimality.CapEuler

@[expose] public section

namespace DiskCovering.N28.Lower.B15.CapFaces
open Root (upperRadius)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B15.CapContour
open DiskCovering.N28.Lower.B15.CapPrices (Row)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d} {h15 : C.count=15}

def rim (h15 : C.count=15) (a j : Fin 15) := (ow h15 a j,ow h15 a (j+1))
def back {α : Type} [DecidableEq α] (r : Row) (o p s z : α) : Finset (α×α) :=
  if r.val<3 then {(z,p),(p,o)} else {(z,s),(s,p),(p,o)}
def boundary (h15 : C.count=15) (a : Fin 15) (r : Row) (p s : Fin 28) :=
  (sector (width r)).image (rim h15 a) ∪ back r (ow h15 a 0) p s (ow h15 a (endIndex (width r)))

structure Path (h15 : C.count=15) (a : Fin 15) (r : Row) where
  p : Fin 28
  s : Fin 28
  innerP : p∉unitBoundaryCells d
  innerS : s∉unitBoundaryCells d
  distinct : p≠s
  left : VoronoiAdjacent d (ow h15 a 0) p
  finish : if r.val<3 then VoronoiAdjacent d p (ow h15 a (endIndex (width r))) else
    VoronoiAdjacent d p s ∧ VoronoiAdjacent d s (ow h15 a (endIndex (width r)))

theorem two_piece (j : Fin 20) {a p z : Point} (left : sqDist a p≤4) (right : sqDist p z≤4) :
    let v : ℝ := (20-(j.val:ℝ))/20
    faceArea z p a≤2/v-((1-v^2)/(8*v))*sqDist a z := by
  let u : ℝ := (20-(j.val:ℝ))/20
  have v0 : 0<u := by
    have n : (j.val:ℝ)<20 := by exact_mod_cast j.isLt
    dsimp [u]
    linarith only [n]
  let s := vsub a p
  let t := vsub z p
  have x := sq_nonneg (s.1+t.1+u*(s.2-t.2))
  have y := sq_nonneg (s.2+t.2-u*(s.1-t.1))
  have h : 8*u*faceArea z p a+(1-u^2)*sqDist a z≤16 := by
    dsimp only [s,t,vsub] at x y
    dsimp only [faceArea,cross,sqDist] at left right ⊢
    nlinarith only [x,y,left,right]
  change faceArea z p a≤2/u-((1-u^2)/(8*u))*sqDist a z
  rw [le_sub_iff_add_le,le_div_iff₀ v0]
  have cancel : (1-u^2)/(8*u)*sqDist a z*u=(1-u^2)*sqDist a z/8 := by field_simp [v0.ne']
  rw [add_mul,cancel]
  linarith only [h]

theorem Path.count_faces {a : Fin 15} {r : Row} (P : Path h15 a r) (hn : NormalizedCover d upperRadius)
    {F : Finset (VoronoiFace d)} (eq : boundaryEdges F sides=boundary h15 a r P.p P.s) :
    F.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r := by
  let o := ow h15 a
  let z := endIndex (width r)
  let v (q : Fin 28×Fin 28) := cross (point (d q.1)) (point (d q.2))/2
  have pn (j) : o j≠P.p := fun e => P.innerP (e ▸ C.owner_boundary ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j))
  have sn (j) : o j≠P.s := fun e => P.innerS (e ▸ C.owner_boundary ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j))
  have separate : Disjoint ((sector (width r)).image (rim h15 a)) (back r (o 0) P.p P.s (o z)) := by
    apply Finset.disjoint_left.mpr
    intro e he hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    unfold back at hb
    split_ifs at hb
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,rim] at hb
      exact hb.elim (fun h => pn _ h.2) (fun h => pn _ h.1)
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,rim] at hb
      rcases hb with h|h|h
      · exact sn _ h.2
      · exact sn _ h.1
      · exact pn _ h.1
  have inj : Function.Injective (rim h15 a) := fun _ _ h => o.injective (congrArg Prod.fst h)
  have sum := sum_faces_eq_boundary F sides v (fun f _ g _ e hf hg => directed_edge_unique hn f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  have inner (f : VoronoiFace d) : (∑ e∈sides f,v e)=value f := by
    simp only [v,scale_cross,value,area2,←Finset.sum_div,←Finset.mul_sum]; ring
  have edge (i : Fin 15) : v (rim h15 a i)=ownerCost C ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map i) := by
    change cross _ (point (d (o (i+1))))/2=_
    rw [ownerCost, next_shift]; rfl
  simp_rw [inner] at sum
  rw [eq,boundary,Finset.sum_union separate,Finset.sum_image inj.injOn] at sum
  simp_rw [edge] at sum
  let x := pa h15 a 0
  let w := pa h15 a z
  let p := point (d P.p)
  let s := point (d P.s)
  have hl : sqDist x p≤4 := Minimality.ThreeChain.scaled_adjacent hn P.left
  by_cases small : r.val<3
  · have hr : sqDist p w≤4 := Minimality.ThreeChain.scaled_adjacent hn (by simpa only [ite_eq_left small] using P.finish)
    have dup : (o z,P.p)≠(P.p,o 0) := fun h => pn _ (congrArg Prod.fst h)
    apply CapContour.Cut.count_bound (a:=a) (r:=r) (F:={
      faces := F
      cutArea := faceArea w p x
      diameter := by
        have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (r:=2) (p:=x) (q:=w) (c:=p)
          (by norm_num; exact hl) (by rw [sqDist_swap]; norm_num; exact hr)
        simpa [DiskCovering.N28.Lower.B15.CapPrices.k,small] using h
      estimates := by
        intro j
        have h := two_piece j hl hr
        simpa [DiskCovering.N28.Lower.B15.CapPrices.ordinate,DiskCovering.N28.Lower.B15.CapPrices.slope,small] using h
      area := by
        rw [sum]
        simp only [back,ite_eq_left small,Finset.sum_insert,Finset.mem_singleton,dup,not_false_eq_true,Finset.sum_singleton]
        dsimp [v,faceArea,DiskCovering.N28.Lower.B15.CapContour.pa,x,p,w,z,o,cross]; ring
    }) hn
  · obtain ⟨em,er⟩ := (show VoronoiAdjacent d P.p P.s ∧ VoronoiAdjacent d P.s (o z) by
      simpa only [ite_eq_right small] using P.finish)
    have mid : sqDist p s≤4 := Minimality.ThreeChain.scaled_adjacent hn em
    have hr : sqDist s w≤4 := Minimality.ThreeChain.scaled_adjacent hn er
    have d1 : (o z,P.s)≠(P.s,P.p) := fun h => sn _ (congrArg Prod.fst h)
    have d2 : (o z,P.s)≠(P.p,o 0) := fun h => pn _ (congrArg Prod.fst h)
    have d3 : (P.s,P.p)≠(P.p,o 0) := fun h => P.distinct (congrArg Prod.fst h).symm
    apply CapContour.Cut.count_bound (a:=a) (r:=r) (F:={
      faces := F
      cutArea := faceArea w s p+faceArea w p x
      diameter := by
        change sqDist x w≤4*(DiskCovering.N28.Lower.B15.CapPrices.k r:ℝ)^2
        have h := Minimality.ThreeChain.diameter3 hl mid hr
        norm_num [DiskCovering.N28.Lower.B15.CapPrices.k,small]
        exact h
      estimates := by
        intro j
        have h := Minimality.ThreeChain.local_area (A:=w) (P:=s) (S:=p) (D:=x)
          (by rw [sqDist_swap]; exact hr) (by rw [sqDist_swap]; exact mid)
          (by rw [sqDist_swap]; exact hl) (Fin.ofNat 11 j.val)
        simpa only [DiskCovering.N28.Lower.B15.CapPrices.ordinate,DiskCovering.N28.Lower.B15.CapPrices.slope,ite_eq_right small,Rat.cast_div,Rat.cast_ofNat,sqDist_swap w x] using h
      area := by
        rw [sum]
        simp only [back,ite_eq_right small,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,d1,d2,d3,or_self,
          not_false_eq_true,Finset.sum_singleton]
        dsimp [v,faceArea,DiskCovering.N28.Lower.B15.CapContour.pa,x,p,s,w,z,o,cross]; ring
    }) hn

end
end DiskCovering.N28.Lower.B15.CapFaces
