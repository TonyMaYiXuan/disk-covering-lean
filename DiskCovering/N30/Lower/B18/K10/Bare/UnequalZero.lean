module

public import DiskCovering.N30.Lower.B18.K10.Bare.ZeroWords
public import DiskCovering.N30.Lower.B18.K10.Marked.ZeroSlots
meta import DiskCovering.N30.Lower.B18.K10.Bare.ZeroWords
meta import DiskCovering.N30.Lower.B18.K10.Marked.ZeroSlots

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareUnequalZero

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords
open scoped BigOperators

def form (s : Fin 10) (w : List Nat) := decide
  (nThree w=1 ∧ ∃back : Bool, w.getD (frame s 4 back).val 0=0 ∧
    ∀i : Fin 10,i≠frame s 4 back → 0<w.getD i.val 0)
def covered (s : Fin 10) (w : List Nat) := !form s w || Ports.B18Actual.TenBarePorts.detects s 4 ⟨w,none⟩

set_option maxRecDepth 300000 in
private theorem roots (s : Fin 10) : Equal.B18Actual.TenBareEqualWords.explore (covered s) 10 18 []=true:=by
  revert s; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18) (hm : M.diagram.m=30)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb hm in
theorem excluded (a : T.a=3) (b : T.b=5) (zero : ears D=0) : False:=by
  let alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4):=Or.inl ⟨a,b⟩
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  obtain ⟨small,triple,gain⟩:=facts M T hb hm alt zero
  have layout:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have center : base 4 c.left=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    simpa [base,a] using ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center layout).symm.trans src)
  have port:c.right=frame c.left 4 true:=by
    simpa [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare,a,frame] using congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code.right layout
  have sides (i : Fin 10) (l : i≠c.left) (r : i≠c.right) : 0<((originalWord M T.P T.ten T.whole).width) i:=by
    by_contra! empty
    exact (Marked.B18Actual.TenMarkedZeroSlots.short_long M T hb hm a b c on src i (by omega) gain).elim l r
  have single (back : Bool) (empty : ((originalWord M T.P T.ten T.whole).width) (frame c.left 4 back)=0)
      (all : ∀i∈active (some (frame c.left 4 back)),0<((originalWord M T.P T.ten T.whole).width) i) : False:=by
    have low : tripleCount W=1:=by
      by_contra h
      exact DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts.unequal_port M T hb hm c.left center zero back empty all (by omega)
    have selected:form c.left ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=true:=by
      refine decide_eq_true ⟨(count M T zero).trans low,back,(width M T zero _).symm.trans empty,?_⟩
      intro i h
      rw [←width M T zero i]
      exact all i (by simpa [active] using h)
    obtain ⟨len,sum,_⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
    have result:=Equal.B18Actual.TenBareEqualWords.covers (covered c.left) [] ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps) small (by rw [len,sum];exact roots c.left)
    have trueRing:R=⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),none⟩:=by
      dsimp only [Planar.B18Actual.MeasuredRing.measured]
      rw [T.tag_ear.mpr zero]
    have old:=Ports.B18Actual.TenBarePorts.original M T hm hb alt c on src
    rw [a,trueRing] at old
    simp [covered,selected,old] at result
  by_cases z:((originalWord M T.P T.ten T.whole).width) c.left=0
  · by_cases k:((originalWord M T.P T.ten T.whole).width) c.right=0
    · exact Ports.B18Actual.TenBareTwoPorts.original M T hb hm alt c on src z k sides
    · apply single false (by simpa [frame] using z)
      intro i mem
      have diff:i≠c.left:=by simpa [active,frame] using mem
      by_cases right:i=c.right
      · subst i;omega
      · exact sides i diff right
  · by_cases k:((originalWord M T.P T.ten T.whole).width) c.right=0
    · apply single true (by simpa only [←port] using k)
      intro i mem
      have diff:i≠c.right:=by simpa [active,←port] using mem
      by_cases left:i=c.left
      · subst i;omega
      · exact sides i left diff
    · apply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts.unequal_positive M T hb hm c.left center zero _ triple
      intro i
      by_cases left:i=c.left
      · subst i;omega
      by_cases right:i=c.right
      · subst i;omega
      exact sides i left right

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareUnequalZero
