module

public import DiskCovering.N30.Lower.B18.K10.Necessary
public import DiskCovering.N30.Lower.B18.Caps.Mother

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators

structure Code where
  active : Finset (Fin 10)
  left : Fin 10
  right : Fin 10
  diagonal : Bool
  deriving DecidableEq

def leftFan (c : Code) := Caps.Single.B18Actual.OneCap.Physical.fan c.active c.left c.right
def rightFan (c : Code) := Caps.Single.B18Actual.OneCap.Physical.fan c.active c.right c.left
def signs (c : Code) := if c.diagonal then Caps.B18Actual.CapCombinatorics.doubleStarts c.active else ∅
def center (c : Code) := Caps.B18Actual.CapMother.central c.active (leftFan c) (rightFan c) (signs c)
def accepts (c : Code) (a b : Nat) := decide (Caps.B18Actual.CapCombinatorics.eligible c.active ∧
  c.left≠c.right ∧ c.left∈c.active ∧ c.right∈c.active ∧
  (Caps.B18Actual.CapCombinatorics.doubleStarts c.active).card≤1 ∧
  (c.diagonal=true → (Caps.B18Actual.CapCombinatorics.doubleStarts c.active).Nonempty) ∧
  (leftFan c).card=a+2 ∧ (rightFan c).card=b+2)
def eligibleSets : Finset (Finset (Fin 10)) :=
  Finset.univ.powerset.filter fun A : Finset (Fin 10) =>
    Caps.B18Actual.CapCombinatorics.eligible A ∧
    (Caps.B18Actual.CapCombinatorics.doubleStarts A).card ≤ 1

def choices (a b : Nat) : Finset Code :=
  (eligibleSets.filter fun A => A.card = a + b + 2).biUnion fun A =>
    let hasDouble := (Caps.B18Actual.CapCombinatorics.doubleStarts A).Nonempty
    A.biUnion fun l =>
      (A.filter fun r =>
        l ≠ r ∧
        (Caps.Single.B18Actual.OneCap.Physical.fan A l r).card = a + 2 ∧
        (Caps.Single.B18Actual.OneCap.Physical.fan A r l).card = b + 2).biUnion fun r =>
      ((Finset.univ : Finset Bool).filter fun s => s = true → hasDouble).image fun s => (⟨A, l, r, s⟩ : Code)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=18) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) :
    ∃c∈choices T.a T.b,center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
  let A:=Planar.B18Actual.ActiveCycle.labels M T.P T.ten T.x T.y
  let X:=Planar.Deep.B18Actual.DeepArcs.near M T.P T.ten T.x
  let Y:=Planar.Deep.B18Actual.DeepArcs.near M T.P T.ten T.y
  let B:=Caps.B18Actual.CapPhysical.diagonal M T.P T.ten T.x T.y
  let span:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  have cover : X∪Y=A:=Planar.Deep.B18Actual.DeepArcs.cover M T.P T.ten T.x T.y
  obtain ⟨l,r,lr,ports,first,last⟩:=Planar.Deep.B18Actual.DeepArcs.original_fans M T.P T.ten (Or.inl rfl) hm (Or.inr hb) span T.whole T.pair T.edge
  have x:=Caps.Single.B18Actual.OneCap.Physical.fan_complete A X Y l r lr cover ports first last
  have y:=Caps.Single.B18Actual.OneCap.Physical.fan_complete A Y X r l lr.symm ((Finset.union_comm Y X).trans cover)
    ((Finset.inter_comm Y X).trans (ports.trans (Finset.pair_comm l r))) last first
  have la : l∈A:=cover ▸ Finset.mem_union_left _ (Finset.mem_inter.mp (ports.symm ▸ Finset.mem_insert_self _ _)).1
  have ra : r∈A:=cover ▸ Finset.mem_union_left _ (Finset.mem_inter.mp (ports.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have small : (Caps.B18Actual.CapCombinatorics.doubleStarts A).card≤1:=T.one_quad
  have sub : B⊆Caps.B18Actual.CapCombinatorics.doubleStarts A:=Finset.filter_subset _ _
  let rev:=decide B.Nonempty
  have diags : (if rev then Caps.B18Actual.CapCombinatorics.doubleStarts A else ∅)=B:=by
    by_cases h:B.Nonempty
    · have pos:=Finset.card_pos.mpr h
      simp only [rev,h,decide_true,ite_true]
      exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    · simp [rev,Finset.not_nonempty_iff_eq_empty.mp h]
  let c : Code:=⟨A,l,r,rev⟩
  have actual : center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    change Caps.B18Actual.CapMother.central A _ _ _=Caps.B18Actual.CapMother.central A X Y B
    rw [x,y,←diags];rfl
  have xc:=Planar.Deep.B18Actual.DeepArcs.source_count M T.P T.ten T.whole T.pair T.edge
  have yc:=Planar.Deep.B18Actual.DeepArcs.source_count M T.P T.ten T.whole (T.pair.trans (Finset.pair_comm T.x T.y)) T.edge.symm
  change X.card+1=_ at xc
  change Y.card+1=_ at yc
  rw [T.low_degree] at xc
  rw [T.high_degree] at yc
  have elig := Caps.B18Actual.CapPhysical.eligible M T.P T.ten (Or.inl rfl) hm (Or.inr hb) span T.whole T.pair T.edge
  have hx : (Caps.Single.B18Actual.OneCap.Physical.fan A l r).card = T.a + 2 := by
    rw [← x]; omega
  have hy : (Caps.Single.B18Actual.OneCap.Physical.fan A r l).card = T.b + 2 := by
    rw [← y]; omega
  have hcard : A.card = T.a + T.b + 2 := by
    have hu := Finset.card_union_add_card_inter X Y
    rw [cover, ports, Finset.card_pair lr] at hu
    omega
  refine ⟨c, ?_, actual⟩
  simp only [choices, eligibleSets, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter,
    Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨A, ⟨⟨Finset.subset_univ _, elig, small⟩, hcard⟩, l, la, r, ⟨ra, lr, hx, hy⟩,
    rev, fun h => (of_decide_eq_true h).mono sub, rfl⟩

end
attribute [irreducible] choices
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical
