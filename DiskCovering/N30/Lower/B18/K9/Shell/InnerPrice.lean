module

public import DiskCovering.N30.Lower.B18.K9.Shell.Dual.Faces
meta import DiskCovering.N30.Lower.B18.K9.Shell.Dual.Faces

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual
open Dual.B18Actual.NineDual (hub hubLabel hub_injective hub_vertices inside junction junctionLabel junction_injective junction_vertices original_pair outside support)
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry
open scoped BigOperators Classical

def shapeB (back : Bool) : Nat:=if back then 4 else 3

def coefficients (back : Bool) (r : Fin 4) : Fin 3→ℚ:=
  if back then
    ![![(624/1000),(-81/1000),(300/1000)],![(434/1000),(-223/1000),(220/1000)],![(646/1000),(-35/1000),(434/1000)],![(724/1000),(117/1000),(369/1000)]] r
  else
    ![![(624/1000),(300/1000),(-81/1000)],![(434/1000),(220/1000),(-223/1000)],![(646/1000),(434/1000),(-35/1000)],![(724/1000),(369/1000),(117/1000)]] r

def sideFee (back : Bool) (r : Fin 4) : Fin 3→ℚ:=
  if back then
    ![![(2729816/1000000),(2021962/1000000),(2392860/1000000)],![(2529780/1000000),(1890599/1000000),(2312734/1000000)],![(2753430/1000000),(2065312/1000000),(2529780/1000000)],![(2837920/1000000),(2211339/1000000),(2462937/1000000)]] r
  else
    ![![(2729816/1000000),(2392860/1000000),(2021962/1000000)],![(2529780/1000000),(2312734/1000000),(1890599/1000000)],![(2753430/1000000),(2529780/1000000),(2065312/1000000)],![(2837920/1000000),(2462937/1000000),(2211339/1000000)]] r

def triangleFee (back : Bool) (r : Fin 4) : Fin 4→ℚ:=
  if back then
    ![![(1960856/1000000),(1552784/1000000),(2324400/1000000),(2255155/1000000)],![(1587651/1000000),(1324928/1000000),(2011772/1000000),(1815169/1000000)],![(2030946/1000000),(1758555/1000000),(2492610/1000000),(2463285/1000000)],![(2275016/1000000),(1829417/1000000),(2521255/1000000),(2621771/1000000)]] r
  else
    ![![(2324400/1000000),(1552784/1000000),(1960856/1000000),(2255155/1000000)],![(2011772/1000000),(1324928/1000000),(1587651/1000000),(1815169/1000000)],![(2492610/1000000),(1758555/1000000),(2030946/1000000),(2463285/1000000)],![(2521255/1000000),(1829417/1000000),(2275016/1000000),(2621771/1000000)]] r

def weightsAt (back : Bool) (r : Fin 4) (j : Fin 4) : Fin 3→ℚ:=
  let p:=coefficients back r
  if h:j.val<3 then ![p ⟨j.val,h⟩,p ((⟨j.val,h⟩:Fin 3)+1),0] else p

theorem priced_side (back : Bool) (r : Fin 4) (j : Fin 3) :
    ∃n,Pairs.B18Actual.NinePairPartition.acceptable Pairs.B18Actual.NinePair.cells (coefficients back r j) (-1/2) (sideFee back r j) n true 1 1=true := by
  cases back <;> fin_cases r <;> fin_cases j
  · exact ⟨_,Pairs.B18Actual.NinePair.p624⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p300⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n81⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p434⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p220⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n223⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p646⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p434⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n35⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p724⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p369⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p117⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p624⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n81⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p300⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p434⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n223⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p220⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p646⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.n35⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p434⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p724⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p117⟩
  · exact ⟨_,Pairs.B18Actual.NinePair.p369⟩

noncomputable section
theorem triangle_at {n : Nat} {V : RadialStrictVoronoiCover n radius} (back : Bool) (r j : Fin 4)
    (f : V.Face) (label : Fin 3→Fin V.m) (mem : ∀k,label k∈f.val) (inj : Function.Injective label) :
    area f upperRadius+(∑k,(weightsAt back r j k:ℝ)*angleAt (label k) f)≤(triangleFee back r j:ℝ) := by
  have apart (u v : Fin 3) (h : u≠v) : label u≠label v:=fun e=>h (inj e)
  cases back <;> fin_cases r <;> fin_cases j
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_300_624 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_0_300 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_0_624 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_300_624 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_220_434 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_0_220 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_0_434 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_220_434 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_434_646 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_0_434 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_0_646 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_434_646 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_369_724 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_117_369 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_117_724 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_117_369_724 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_0_624 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_0_300 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_300_624 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n81_300_624 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_0_434 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_0_220 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_220_434 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n223_220_434 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_0_646 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_0_434 f (mem 1) (mem 2) (mem 0) (apart 1 2 (by decide)) (apart 1 0 (by decide)) (apart 2 0 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_434_646 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_n35_434_646 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_117_724 f (mem 0) (mem 1) (mem 2) (apart 0 1 (by decide)) (apart 0 2 (by decide)) (apart 1 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_117_369 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_0_369_724 f (mem 1) (mem 0) (mem 2) (apart 1 0 (by decide)) (apart 1 2 (by decide)) (apart 0 2 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]
  · have paid:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineTriple.bound_117_369_724 f (mem 0) (mem 2) (mem 1) (apart 0 2 (by decide)) (apart 0 1 (by decide)) (apart 2 1 (by decide))
    norm_num [weightsAt,coefficients,triangleFee,Fin.sum_univ_succ] at paid ⊢; linarith only [paid]

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} (back : Bool) (T : Marking M P hk 2 (shapeB back))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def sideBill (r : Fin 4) (i : Fin 9) :=
  let j:=paint 2 (shapeB back) i
  area (inside T whole i) upperRadius+(coefficients back r j:ℝ)*angleAt (T.site j) (inside T whole i)+
    (area (outside T whole i) upperRadius-(1/2)*angleAt (support T whole i) (outside T whole i))

def originalJunction (j : Fin 4) :=
  if h:j.val<3 then junction T whole ⟨j.val,h⟩ else hub T whole
def originalCorner (j : Fin 4) :=
  if h:j.val<3 then junctionLabel T ⟨j.val,h⟩ else hubLabel T

def coreBill (r j : Fin 4) :=
  let f:=originalJunction back T whole j
  area f upperRadius+∑k,(weightsAt back r j k:ℝ)*angleAt (originalCorner back T j k) f

theorem each_side (r : Fin 4) (few : ears D≤1) (i : Fin 9) : sideBill back T whole r i ≤ (sideFee back r (paint 2 (shapeB back) i):ℝ):=by
    obtain ⟨_,paid⟩:=priced_side back r (paint 2 (shapeB back) i)
    exact original_pair T whole few i _ _ paid

theorem each_core (r j : Fin 4) : coreBill back T whole r j ≤ (triangleFee back r j:ℝ):=by
    have shape : (2,shapeB back)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat)):=by cases back <;> decide
    have touch(k : Fin 3):originalCorner back T j k∈(originalJunction back T whole j).val:=by
      by_cases h:j.val<3
      · simpa [originalCorner,originalJunction,h] using junction_vertices T whole ⟨j.val,h⟩ k
      · simpa [originalCorner,originalJunction,h] using hub_vertices T whole k
    have unique : Function.Injective (originalCorner back T j):=by
      by_cases h:j.val<3
      · simpa [originalCorner,h] using junction_injective T shape ⟨j.val,h⟩
      · simpa [originalCorner,h] using hub_injective T
    exact triangle_at back r j _ _ touch unique

theorem physical_inner (r : Fin 4) (few : ears D≤1) :
    (∑i,sideBill back T whole r i)+(∑j,coreBill back T whole r j) ≤
    (↑((∑i : Fin 9,sideFee back r (paint 2 (shapeB back) i))+(∑j,triangleFee back r j)):ℝ) := by
  push_cast
  exact add_le_add (Finset.sum_le_sum (fun i _=>each_side back T whole r few i)) (Finset.sum_le_sum (fun j _=>each_core back T whole r j))

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual
