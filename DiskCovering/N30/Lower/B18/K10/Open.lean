module

public import DiskCovering.N30.Lower.B18.K10.Bare.Exit
public import DiskCovering.N30.Lower.B18.K10.Joined.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenOpen
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators Classical

theorem one_credit (W : Word) (t : Fin 10) (h : Fin (W.width t)) (one : Caps.B18Actual.CapRead.marked W t h.val) :
    5636≤Degrees.B18Actual.TenDegreeScore.score W:=by
  have member : h∈Degrees.B18Actual.TenDegreeScore.skipped W t:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simp [one t h]⟩
  have positive:=Finset.card_pos.mpr ⟨h, member⟩
  have localGain : 5636≤Degrees.B18Actual.TenDegreeScore.earned W t:=by
    unfold Degrees.B18Actual.TenDegreeScore.earned
    dsimp only
    split
    · decide
    · split <;> omega
  exact localGain.trans (Finset.single_le_sum (fun i _=>Nat.zero_le (Degrees.B18Actual.TenDegreeScore.earned W i)) (Finset.mem_univ t))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem unbalanced (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (hb : M.diagram.B=18) (zero : ears D=0)
    (shape : T.a=3 ∧ T.b=4 ∨ T.a=3 ∧ T.b=5 ∨ T.a=4 ∧ T.b=4) :
    ∃i,3≤steps (originalWord M T.P T.ten T.whole) i:=by
  let W:=originalWord M T.P T.ten T.whole
  by_contra! small
  have short (i : Fin 10) : steps W i≤2:=by have k:=small i;dsimp only [W];omega
  rcases shape with h|h
  · have min (i : Fin T.P.size) : B15.PositiveCells.ShellFan.width M T.P T.whole i≤2:=by
      obtain ⟨j,rfl⟩:=(finCongr T.ten.symm).surjective i
      have tag:=T.tag_ear.mpr zero
      have read:=T.read
      rw [tag] at read
      have width:=congrArg (fun r : Word=>r.width j) read
      change B15.PositiveCells.ShellFan.width M T.P T.whole (finCongr T.ten.symm j) = (List.ofFn (steps W)).getD j.val 0 - 0 at width
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn,Nat.sub_zero] at width
      rw [width]
      exact short j
    exact Caps.Single.B18Actual.OneCap.Physical.excluded M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
      (by rw [T.low_degree,h.1]) (by rw [T.high_degree,h.2]) zero min
  · exact Bare.B18Actual.TenBare.excluded M hm hb T h zero short

theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    ∃T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M,
      ¬(T.a=2 ∧ T.b=6) ∧
      (ears D=1 → ¬(T.a=1 ∧ (T.b=2 ∨ T.b=5))) ∧
      (ears D=0 → (T.a=3 ∧ T.b=4 ∨ T.a=3 ∧ T.b=5 ∨ T.a=4 ∧ T.b=4) →
        ∃i,3≤steps (originalWord M T.P T.ten T.whole) i):=by
  obtain ⟨T⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.original M hm hb
  let W:=originalWord M T.P T.ten T.whole
  refine ⟨T,fun h=>Joined.B18Actual.TenJoined.excluded M hm hb T h.1 h.2,?_,?_⟩
  · intro one h
    obtain ⟨s,j,unique⟩:=Caps.B18Actual.CapRead.original M T.P T.ten T.whole one
    have lower:=one_credit W s j unique
    have score:=T.score_ok
    dsimp only [W] at lower
    obtain ⟨a,b|b⟩:=h <;> rw [a,b] at score <;> norm_num [Degrees.B18Actual.TenDegreeData.limit] at score <;> omega
  · exact unbalanced M T hm hb

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenOpen
