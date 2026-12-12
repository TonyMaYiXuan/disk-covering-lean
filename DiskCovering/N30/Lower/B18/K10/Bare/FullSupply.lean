module

public import DiskCovering.N30.Lower.B18.K10.Bare.ShellTotal
public import DiskCovering.N30.Lower.B18.K10.Ears.CircleSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.OneDeep B17.OneDeep.Eleven
open Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open scoped BigOperators Classical

def tripleCount (w : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) := (Finset.univ.filter (fun s=>w.width s=3)).card

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "idx" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.shellIdx M T.P T.ten

def supply (S : Finset (Fin 10)) :=
  (Circles.B18Actual.TenBareCircleData.plain.map fun (q,w)=>(w:ℝ)/1000000*∑i∈S,arc (unit q) (shell M T i)).sum

theorem exchange (S : Finset (Fin 10)) :
    supply M T S=∑i∈S,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay.mass (shell M T i):=by
  unfold supply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay.mass Circles.B18Actual.TenBareCircleData.plain
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Finset.sum_add_distrib,
    Finset.mul_sum,add_zero]

theorem received (hb : M.diagram.B=18) (zero : ears D=0) (S : Finset (Fin 10)) (receives : ∀i∈S,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) :
    7.65*(2*Real.pi)-18*1.415+supply M T S+(0.198:ℝ)*tripleCount W≤Ears.B18Actual.TenEarCenter.inside M 0.45:=by
  let E : Fin 10 ≃ Fin T.P.size:=finCongr T.ten.symm
  let R:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M T.P T.whole
  have per (i : Fin 10) :
      (if i∈S then DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay.mass (shell M T i) else 0)+(if ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i=3 then 0.198 else 0)≤R (E i):=by
    have hr : ShellGeometry.B18Actual.TenShellBoundGeometry.shellLength D (T.P.vertex (idx i))=shell M T i:=by
      change _=length (scaledSite D (T.P.vertex (idx i)))
      rw [scaled_length];rfl
    by_cases yes:i∈S
    · rw [ite_eq_left yes,←hr]
      exact DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellTotal.paid M T.P T.whole zero (idx i) (receives i yes)
    · rw [ite_eq_right yes,zero_add]
      by_cases three:((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i=3
      · rw [ite_eq_left three]
        exact DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareThree.received M T.P T.whole zero (idx i)
          ((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellTotal.width_steps M T.P T.whole zero (idx i)).trans three)
      · rw [ite_eq_right three]
        exact Finset.sum_nonneg (fun k _=>DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.nonnegative D _)
  have collect:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  rw [Finset.sum_add_distrib,E.sum_comp R] at collect
  have ms:(∑i : Fin 10,if i∈S then DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay.mass (shell M T i) else 0)=supply M T S:=by
    rw [exchange,←Finset.sum_filter];simp
  have ts:(∑i : Fin 10,if ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i=3 then (0.198:ℝ) else 0)=0.198*tripleCount W:=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm];rfl
  rw [ms,ts] at collect
  have full:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.inner M T.P T.whole hb zero
  change _≤(∑f∈layer D (Q D) 3,B16.StarFaceGeometry.area f upperRadius)+
    ∑f∈layer D (Q D) 2,(B16.StarFaceGeometry.area f upperRadius-0.45*sector D (Finset.univ\Q D) f)
  dsimp only [R] at collect
  linarith only [collect,full]

theorem original (hb : M.diagram.B=18) (hm : M.diagram.m=30) (zero : ears D=0) (r : Fin 23)
    (plain : (Circles.B18Actual.TenBareCircleData.rows r).1=false) (j : Option (Fin 10))
    (receives : ∀i∈active j,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i)
    (distance : (unit (Circles.B18Actual.TenBareCircleData.rows r).2.1:ℝ)^2≤TwoEars.Fan.Zero.sideSq D T.x T.y)
    (slot : ((Circles.B18Actual.TenBareCircleData.rows r).2.2.1=0 ∧ j=none) ∨ ∃i,(Circles.B18Actual.TenBareCircleData.rows r).2.2.1≠0 ∧ j=some i ∧
      (unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.1:ℝ)≤shell M T i ∧ shell M T i≤5) :
    7.65*(2*Real.pi)-18*1.415+(unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.2:ℝ)+0.198*tripleCount W<Ears.B18Actual.TenEarCenter.inside M 0.45:=by
  have h:=actual M T hb r j hm (Ears.B18Actual.TenEarCircleSupply.distance M T (by dsimp [unit];positivity) distance) slot
  have eq:supplied M T r j=supply M T (active j):=by
    simp only [supplied,supply,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand.profile,plain,Bool.false_eq_true,ite_false]
  rw [eq] at h
  linarith only [h,received M T hb zero (active j) receives]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply
