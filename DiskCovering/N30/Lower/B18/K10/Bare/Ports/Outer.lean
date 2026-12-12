module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.ThreeTable
public import DiskCovering.N30.Lower.B18.K10.Bare.ShellTotal
public import DiskCovering.N30.Lower.B18.K10.Marked.Bill
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.ThreeTable
meta import DiskCovering.N30.Lower.B18.K10.Bare.ShellTotal
meta import DiskCovering.N30.Lower.B18.K10.Marked.Bill

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry K9.Shell.B18Actual.NineAnnulus Fans.Four.B18Actual.FourFanWalk Fans.Four.B18Actual.FourFanLedger Fans.Four.B18Actual.FourFanGain
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators

def unpriced : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.59,1.213,0⟩
theorem book : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=unpriced) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

def gain (selected : Bool) (w : Nat) : Nat:=
  if selected then if w=3 then 12904 else if w=2 then 7676 else 0
  else if w=3 then 2374 else 0

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => B15.PositiveCells.ShellFan.width M P whole s
local notation "θ" => totalAngle M P whole s w
local notation "R" => Fans.Four.B18Actual.FourFanGain.received M P whole s

theorem step_paid (i : Fin M.diagram.B) (genuine : face D i∈layer D (Q D) 1) :
    7.59*edgeTurn D i-1.213 ≤ edgeCross D i/(2*upperRadius^2)-area (face D i) upperRadius:=by
  have h:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true unpriced (by norm_num [unpriced]) (by norm_num [unpriced]) book
    (Classification.B17Profile.Switch.SeventeenProfile.physical D i (M.diagram.rho_lt.trans radius_lt_upperRadius)).some
  obtain ⟨left,right,distinct⟩:=boundary_labels D i
  have charge:=one_face D 0 (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius)
    (M.diagram.rho_lt.trans radius_lt_upperRadius).le genuine
  rw [chord_of_pair D (Finset.mem_filter.mp genuine).2 distinct left right
    (out D _) (out D _) upperRadius] at charge
  norm_num [unpriced] at h charge
  dsimp only [edgeCross,edgeTurn,O,N] at *
  linarith only [h,charge]

theorem unit_gain (zero : ears D=0) (few : ears D≤1) (j : Fin w) :
    0.3838≤award M P whole s few j.val+theta M P whole s j.val/2:=by
  let f:=entry M P whole ⟨s,j⟩
  let i:=left M P whole s j
  obtain ⟨one,same⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s j
  have realFace : face D i=f.val:=same
  have inc:=atom_incidence M P whole s j
  have member : P.vertex s∈f.val.val:=by rw [show f.val.val=_ from inc.1];simp
  have inside : P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have inter : f.val.val∩Q D={P.vertex s}:=by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨member,inside⟩))
    rw [show (f.val.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
  have ang : sector D (Q D) f.val=angleAt (P.vertex s) f.val:=by rw [sector_on,inter,Finset.sum_singleton]
  have actual:=step_paid M i (realFace.symm ▸ f.property)
  rw [realFace] at actual
  rw [award,dite_eq_left j.isLt,one,ite_eq_right (by decide : ¬(1:Nat)=2),add_zero]
  rw [ordinary_credit D _ f realFace]
  simp only [ordinaryBill,balance,ang,theta,dite_eq_left j.isLt]
  linarith only [actual]

theorem two (zero : ears D=0) (few : ears D≤1) (w2 : w=2) : 0.7676≤R few+θ/2:=by
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>unit_gain M P whole s zero few j)
  simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,w2,Nat.cast_ofNat] at all
  simp only [Fans.Four.B18Actual.FourFanGain.received,cumulative,totalAngle,w2]
  linarith only [all]

theorem per (hb : M.diagram.B=18) (zero : ears D=0) (few : ears D≤1) (selected : Bool) :
    (gain selected w:ℝ)/10000≤R few+(if selected then θ/2 else 0):=by
  have words:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellTotal.width_steps M P whole zero s
  have plain:=fun j=>(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s j).1
  have pos:=Fans.Four.B18Actual.FourFanGain.positive M P whole s few
  have theta0:=(angle_cap M P whole s).1
  cases selected with
  | false=>
    by_cases t:w=3
    · have h:=Fans.Three.B18Actual.ThreeFanGain.strong M P whole s hb few (words.trans t) plain
      norm_num [gain,t] at h ⊢; linarith only [h]
    · simp [gain,t,pos]
  | true=>
    by_cases t:w=3
    · have h:=Fans.Three.B18Actual.ThreeFanGain.originalAt M P whole s (⟨7.59,3.50,0⟩:Classification.B17Profile.Switch.SeventeenProfile.Tariff) (by norm_num) (by norm_num)
        DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortThreeTable.certificate few (words.trans t) plain
      rw [Fans.Four.B18Actual.FourFanGain.received,accum M P whole s hb few _ le_rfl]
      change _≤_ - θ/2 +walkValue M P s (Planar.B18Actual.RunGeometry.steps M P whole s)+_
      rw [words.trans t,walkValue]
      norm_num [gain,t] at h ⊢
      linarith only [h]
    · by_cases d:w=2
      · have h:=two M P whole s zero few d
        norm_num [gain,t,d] at h ⊢; linarith only [h]
      · simp [gain,t,d];linarith only [pos,theta0]

theorem angle_room :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,angleAt (P.vertex s) f)+θ≤2*Real.pi:=by
  let f:=atom M P whole s
  let a:=angleAt (c:=M.diagram.center) (P.vertex s)
  have sum : θ=∑j : Fin w,a (f j):=by
    unfold totalAngle
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact dite_eq_left j.isLt
  have inj : Function.Injective f:=by
    intro i j same
    have hit:=congrArg Fin.val ((B15.PositiveCells.ShellFan.star M P whole s).face.injective same)
    apply Fin.ext
    change i.val+1=j.val+1 at hit
    omega
  have apart : Disjoint (Pairs.B18Actual.TenPairChart.layers M) (Finset.univ.image f):=by
    apply Finset.disjoint_left.mpr
    intro g inside outside
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp outside
    have one:=(Finset.mem_filter.mp (atom_incidence M P whole s j).2.1).2
    rcases Finset.mem_union.mp inside with h|h <;> have two:=(Finset.mem_filter.mp h).2 <;> (dsimp only [f] at two; omega)
  rw [sum,←Finset.sum_image inj.injOn,←Finset.sum_union apart]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _=>TwoEars.Fan.lower_angle D _ t)).trans (TwoEars.Fan.sum_angle_cap D _)

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter
