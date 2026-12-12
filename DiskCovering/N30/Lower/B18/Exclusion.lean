module

public import DiskCovering.N30.Lower.Classification.StrictCases

import DiskCovering.N30.Lower.B18.K10.RemainingShapes
import DiskCovering.N30.Lower.B18.K10.Bare.Equal.Close
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Three

@[expose] public section
namespace DiskCovering.N30.Lower.B18.B18Actual
open Root (radius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount K10.B18Actual.TenOuter K10.Bare.Fixed.B18Actual.TenBareFixedPlan
open scoped Classical

/-- Charge the two actual opposite receivers on the last bare ten-shell disk. -/
private theorem equal_zero_excluded {ρ : ℝ} (M : StrictModel ρ) (T : K10.B18Actual.TenNecessary.Remaining M)
    (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (a : T.a=4) (b : T.b=4) (zero : ears M.diagram=0) : False:=by
  let W:=originalWord M T.P T.ten T.whole
  have alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4):=Or.inr ⟨a,b⟩
  obtain ⟨c,on,src⟩:=K10.B18Actual.TenCanonical.original M hm hb T
  have layout:=K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have center : base 5 c.left=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    simpa [base,a] using ((congrArg K10.B18Actual.TenCanonical.center layout).symm.trans src)
  have right:c.right=c.left+5:=by simpa [K10.Bare.B18Actual.TenBare.bare,a] using congrArg K10.B18Actual.TenCanonical.Code.right layout
  apply K10.Bare.Equal.B18Actual.TenBareEqualClose.original M T hb hm a b zero c on src
  · intro hit
    by_contra! many
    rcases hit with left|other
    · exact K10.Bare.Ports.B18Actual.TenBarePortThree.single M T hb hm zero c.left center c.left (Or.inl rfl) left many
    · exact K10.Bare.Ports.B18Actual.TenBarePortThree.single M T hb hm zero c.left center c.right (Or.inr right) other many
  · by_cases left:W.width c.left=3
    · exact Or.inr (fun other=>K10.Bare.Ports.B18Actual.TenBarePortThree.both M T hb hm zero c.left center left (right ▸ other))
    · exact Or.inl left
  · intro z empty l r unique p atPort n m
    by_contra! two
    have pair:K10.Bare.Ports.B18Actual.TenBarePortThree.ports c.left p:=atPort.imp_right (·.trans right)
    have far:K10.Bare.Ports.B18Actual.TenBarePortThree.remote c.left p z:=by
      refine ⟨fun h=>h.elim l (fun eq=>r (eq.trans right.symm)),?_,?_⟩
      · intro h
        apply n
        rw [h];abel
      · intro h
        apply m
        rw [h];abel
    obtain ⟨small,_,_⟩:=K10.Bare.B18Actual.TenBareZeroWords.facts M T hb hm alt zero
    have cap : W.width p≤3:=by
      rw [K10.Bare.B18Actual.TenBareZeroWords.width M T zero p]
      apply small
      change (List.ofFn (steps W)).getD p.val 0∈List.ofFn (steps W)
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
      exact List.mem_ofFn.mpr ⟨p,rfl⟩
    exact K10.Bare.Ports.B18Actual.TenBarePortThree.apart M T hb hm zero c.left center p z pair far empty (by dsimp only [W] at *; omega) (by dsimp only [W] at *; omega)

theorem excluded (ρ : ℝ) (M : StrictModel ρ) (_hr : ρ < radius)
    (hm : M.diagram.m = 30) (hb : M.diagram.B = 18) : False:=by
  obtain ⟨T⟩:=K10.B18Actual.TenNecessary.original M hm hb
  obtain ⟨a,b,zero⟩:=K10.B18Actual.TenRemainingShapes.equal_zero M T hb hm
  exact equal_zero_excluded M T hm hb a b zero

end DiskCovering.N30.Lower.B18.B18Actual
