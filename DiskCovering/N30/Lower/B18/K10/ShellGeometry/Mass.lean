module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Ledger
public import DiskCovering.N30.Lower.B18.K10.Ears.CircleSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellMass
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.OneDeep B17.OneDeep.Eleven
open Bare.Circles.B18Actual.TenBareCircleBounds Bare.B18Actual.TenBareCircles DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellEarnings
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole

def supply (S : Finset (Fin 10)) :=
  (Bare.Circles.B18Actual.TenBareCircleData.single.map fun (q,w)=>(w:ℝ)/1000000*∑i∈S,arc (unit q) (Bare.B18Actual.TenBareSupply.shell M T i)).sum

theorem exchange (S : Finset (Fin 10)) :
    supply M T S=∑i∈S,mass (Bare.B18Actual.TenBareSupply.shell M T i):=by
  unfold supply TenShellBands.mass Bare.Circles.B18Actual.TenBareCircleData.single
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Finset.sum_add_distrib,
    Finset.mul_sum,add_zero]

theorem actual (S : Finset (Fin 10)) (receives : ∀i∈S,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) :
    supply M T S≤(∑f∈layer D (Q D) 1,rebate D f)+S.card/5000:=by
  let idx:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.shellIdx M T.P T.ten
  let port (v : ↑S) : Port M T.P T.whole:=⟨idx v.val,⟨0,receives v.val v.property⟩⟩
  let pick (v : ↑S) : M.diagram.Face:=((entries M T.P T.whole) (port v)).val
  have inside (v : ↑S) : pick v∈layer D (Q D) 1:=((entries M T.P T.whole) (port v)).property
  have inject : Function.Injective pick:=by
    intro i j eq
    have casted : entries M T.P T.whole (port i)=entries M T.P T.whole (port j):=Subtype.ext eq
    have keys:=congrArg Sigma.fst ((entries M T.P T.whole).injective casted)
    have eqn:=congrArg Fin.val keys
    exact Subtype.ext (Fin.ext eqn)
  have common (v : ↑S) : subscriber D (pick v) (inside v)=T.P.vertex (idx v.val):=by
    have inc:=atom_incidence M T.P T.whole (idx v.val) (port v).2
    have memberV : T.P.vertex (idx v.val)∈(pick v).val:=by
      change _∈(atom M T.P T.whole (idx v.val) (port v).2).val
      rw [inc.1];simp
    have core : T.P.vertex (idx v.val)∈Q D:=T.whole ▸ (Finset.mem_inter.mp (T.P.vertex_mem _)).1
    have small : ((pick v).val∩Q D).card=1:=(Finset.mem_filter.mp (inside v)).2
    exact Finset.card_le_one.mp small.le _ (member D (pick v) (inside v)) _ (Finset.mem_inter.mpr ⟨memberV,core⟩)
  have cost (v : ↑S) : mass (Bare.B18Actual.TenBareSupply.shell M T v.val)≤rebate D (pick v)+1/5000:=by
    have equal : DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellOriginal.shellLength D (T.P.vertex (idx v.val))=Bare.B18Actual.TenBareSupply.shell M T v.val:=by
      dsimp only [Bare.B18Actual.TenBareSupply.shell,DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site]
      rw [scaled_length];rfl
    rw [rebate,dite_eq_left (inside v),common v,equal,discount]
    linarith only [le_max_right 0 (mass (Bare.B18Actual.TenBareSupply.shell M T v.val)-1/5000)]
  have sub : Finset.univ.image pick⊆layer D (Q D) 1:=by
    intro f hf
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hf
    exact inside v
  have allocated:=Finset.sum_le_sum_of_subset_of_nonneg (f:=rebate D) sub (fun f _ _=>DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellLedger.nonnegative D f)
  rw [Finset.sum_image inject.injOn] at allocated
  have gains:=Finset.sum_le_sum (s:=Finset.univ) (fun (v : ↑S) _=>cost v)
  rw [Finset.sum_add_distrib] at gains
  have count : (∑_v : ↑S,(1:ℝ)/5000)=S.card/5000:=by simp;ring
  rw [count] at gains
  rw [exchange,←Finset.sum_coe_sort S (fun v=>mass (Bare.B18Actual.TenBareSupply.shell M T v))]
  exact gains.trans (add_le_add allocated le_rfl)

theorem original (hb : M.diagram.B=18) (one : ears D=1) (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true)
    (shelf : ∀c j,Book c j) (S : Finset (Fin 10)) (receives : ∀i∈S,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) :
    8.30*(2*Real.pi)-16*1.65146-2.3345+supply M T S-S.card/5000≤Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  linarith only [actual M T S receives,DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellLedger.physical M T.P T.whole hb one plain cut shelf]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellMass
