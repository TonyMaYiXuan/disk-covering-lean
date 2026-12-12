module

public import DiskCovering.N30.Lower.B18.Planar.Deep.Arcs
meta import DiskCovering.N30.Lower.B18.Planar.Deep.Arcs

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.BondMask
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
section Finite

private theorem arith10 : ∀i j v : Fin 10,
    ((j-i=1 → (j-i).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v) ∧
     (j-i= -1 → (i-j).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v)) ∧
    ((j-i=2 ∨ j-i=3) → 0<(j-i).val ∧ (j-i).val≤3) ∧
    ((j-i= -2 ∨ j-i= -3) → 0<(i-j).val ∧ (i-j).val≤3) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by native_decide

private theorem arith11 : ∀i j v : Fin 11,
    ((j-i=1 → (j-i).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v) ∧
     (j-i= -1 → (i-j).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v)) ∧
    ((j-i=2 ∨ j-i=3) → 0<(j-i).val ∧ (j-i).val≤3) ∧
    ((j-i= -2 ∨ j-i= -3) → 0<(i-j).val ∧ (i-j).val≤3) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by native_decide

variable {n : ℕ} [NeZero n]
def short (A : Finset (Fin n)) (i j : Fin n) :=
  0<(j-i).val ∧ (j-i).val≤3 ∧ DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.clear A i j
instance (A : Finset (Fin n)) (i j : Fin n) : Decidable (short A i j) := by unfold short; infer_instance

def allowed (A : Finset (Fin n)) (i j : Fin n) := short A i j ∨ short A j i
instance (A : Finset (Fin n)) (i j : Fin n) : Decidable (allowed A i j) := by unfold allowed; infer_instance

private theorem arith (size : n=10 ∨ n=11) : ∀i j v : Fin n,
    ((j-i=1 → (j-i).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v) ∧
     (j-i= -1 → (i-j).val=1 ∧ ¬DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v)) ∧
    ((j-i=2 ∨ j-i=3) → 0<(j-i).val ∧ (j-i).val≤3) ∧
    ((j-i= -2 ∨ j-i= -3) → 0<(i-j).val ∧ (i-j).val≤3) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by
  rcases size with rfl|rfl
  · exact arith10
  · exact arith11

end Finite
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : ℕ} [NeZero n] (hk : P.size=n)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center

/-- Every shell bond, including a bond with one or two inactive endpoints, is a
positive rim step of length at most three in one direction with no internal active shell. -/
theorem physical (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) {i j : Fin n}
    (bond : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.site M P hk i) (K10.B18Actual.TenCuts.site M P hk j)) :
    allowed (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y) i j := by
  let k := j-i
  have ne : i≠j := fun eq=>bond.1 (congrArg (K10.B18Actual.TenCuts.site M P hk) eq)
  by_cases one : k=1
  · have e := ((arith size i j i).1.1 one).1
    exact Or.inl ⟨by omega,by omega,fun v _=>( (arith size i j v).1.1 one).2⟩
  by_cases rev : k= -1
  · have e := ((arith size i j i).1.2 rev).1
    exact Or.inr ⟨by omega,by omega,fun v _=>((arith size i j v).1.2 rev).2⟩
  have proper : K10.B18Actual.TenCuts.ProperChord k := ⟨fun e=>ne (sub_eq_zero.mp e).symm,one,rev⟩
  have recover (v : Fin n) : K10.B18Actual.TenCuts.vertex M P hk i (v-i)=K10.B18Actual.TenCuts.site M P hk v :=
    congrArg (K10.B18Actual.TenCuts.site M P hk) (by abel)
  have e : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.vertex M P hk i 0) (K10.B18Actual.TenCuts.vertex M P hk i k) := by
    change VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.site M P hk (i+0)) (K10.B18Actual.TenCuts.vertex M P hk i (j-i))
    rw [add_zero,recover j];exact bond
  obtain ⟨W,_,which,inactive⟩ := K10.B18Actual.TenCuts.actual_chord M P hk i size hm hb span whole k proper e
  let S := Finset.univ.filter (fun v=>K10.B18Actual.TenCuts.vertex M P hk i v∈Classification.ThreeEdge.insideSites D W.C)
  have off (v : Fin n) (av : v∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.labels M P hk x y) (sm : v-i∈S) : False := by
    have out := inactive (v-i) (Finset.mem_filter.mp sm).2
    rw [recover] at out
    have near := (Finset.mem_sdiff.mp (Finset.mem_filter.mp av).2).1
    rcases Finset.mem_union.mp near with l|r
    · exact out x (by rw [pair];simp) (mem_neighbors.mp l).symm
    · exact out y (by rw [pair];simp) (mem_neighbors.mp r).symm
  rcases which with ⟨len,forward⟩|⟨len,backward⟩
  · have b := (arith size i j i).2.1 len
    exact Or.inl ⟨b.1,b.2,fun v av inArc=>off v av
      (by have hm := (arith size i j v).2.2.2.1 inArc; dsimp only [k] at forward; rw [← forward] at hm; simpa [S] using hm)⟩
  · have b := (arith size i j i).2.2.1 len
    exact Or.inr ⟨b.1,b.2,fun v av inArc=>off v av
      (by have hm := (arith size i j v).2.2.2.2 inArc; dsimp only [k] at backward; rw [← backward] at hm; simpa [S] using hm)⟩

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.BondMask
