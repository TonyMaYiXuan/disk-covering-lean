module

public import DiskCovering.N30.Lower.B18.K10.Marked.Center
public import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Exit
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Ears.B18Actual.TenEarCenterGate Bare.B18Actual.TenBareSupply
open scoped BigOperators Classical

def zeros (W : Word) := Finset.univ.filter (fun v : Fin 10=>W.width v=0)
def lower : ℚ:=plainBase+197/10000
def required (C : Finset Tile) (W : Word) (b : Nat) :=
  decide ((zeros W).card=1) && Ears.B18Actual.TenEarDeepGate.separated C W b (Ears.B18Actual.TenEarWordGain.lower W) &&
    hit C W b 1 45000 lower

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem original (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true) : required C W T.b=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨pre,stop⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨single,dist⟩:=Bool.and_eq_true_iff.mp pre
  obtain ⟨s,id⟩:=Finset.card_eq_one.mp (of_decide_eq_true single)
  have active (j : Fin 10) (on:j∈Bare.B18Actual.TenBareSupply.active (some s)) : 0<((originalWord M T.P T.ten T.whole).width) j:=by
    by_contra! bad
    have free : j∈zeros W:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have ne : j≠s:=(Finset.mem_erase.mp on).1
    exact ne (Finset.mem_singleton.mp (id ▸ free))
  have mass:=ShellGeometry.B18Actual.TenShellMass.original M T hb one plain cut ShellGeometry.B18Actual.TenShellBook.all (Bare.B18Actual.TenBareSupply.active (some s)) active
  have circle:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedCenter.five_circles M T hb hm C src one plain cut dist s
  change (Ears.B18Actual.TenEarCircleSupply.target:ℝ)<ShellGeometry.B18Actual.TenShellMass.supply M T _ at circle
  have hard : (Bare.B18Actual.TenBareSupply.active (some s)).card=9:=by simp [Bare.B18Actual.TenBareSupply.active]
  rw [hard] at mass
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  have enough : (lower:ℝ)≤Ears.B18Actual.TenEarCenter.inside M (9/20):=by
    unfold lower plainBase;push_cast
    norm_num [Ears.B18Actual.TenEarCircleSupply.target] at turn circle
    linarith only [circle,mass,turn]
  have notFound:=no_hit M T hb hm C src T.b 1 45000 lower (by convert enough using 1; norm_num)
  rw [notFound] at stop
  exact Bool.noConfusion stop

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund
