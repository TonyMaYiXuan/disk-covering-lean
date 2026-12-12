module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Two
public import DiskCovering.N30.Lower.B18.K10.Bare.ZeroCounts
public import DiskCovering.N30.Lower.B18.K10.Open
public import DiskCovering.N30.Lower.B18.K10.ReceiverScan
meta import DiskCovering.N30.Lower.B18.K10.ReceiverScan
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Two

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped Classical BigOperators

def nThree (w : List Nat) := (Finset.univ.filter fun i : Fin 10=>w.getD i.val 0=3).card

private theorem triple_unit (i : Fin 10) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.localGain none i 3=2374:=by
  fin_cases i <;> decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

theorem width (zero : ears D=0) (i : Fin 10) : ((originalWord M T.P T.ten T.whole).width) i=((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps.getD) i.val 0:=by
  have e:=congrArg (fun w : Word=>w.width i) T.read
  simpa only [Fans.B18Actual.FanChart.word,Planar.B18Actual.MeasuredRing.measured,T.tag_ear.mpr zero,Option.map_none,
    reduceCtorEq,ite_false,Nat.sub_zero] using e

theorem count (zero : ears D=0) : nThree ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W:=by
  unfold nThree DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount
  simp_rw [←width M T zero]

theorem total_gain (zero : ears D=0) :
    2374*DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W≤Degrees.B18Actual.TenDegreeScore.score W:=by
  have each (i : Fin 10) : (if ((originalWord M T.P T.ten T.whole).width) i=3 then 2374 else 0)≤Degrees.B18Actual.TenDegreeScore.earned W i:=by
    by_cases eq:((originalWord M T.P T.ten T.whole).width) i=3
    · rw [ite_eq_left eq]
      have h:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.exact_gain R i
      rw [←T.read] at h
      have none:((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).ear)=none:=T.tag_ear.mpr zero
      rw [none,←width M T zero,eq,triple_unit] at h
      exact h.le
    · simp [eq]
  have total':(∑i : Fin 10,if ((originalWord M T.P T.ten T.whole).width) i=3 then 2374 else 0)≤Degrees.B18Actual.TenDegreeScore.score W:=
    Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  simpa only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount,mul_comm] using total'

include hb in
theorem facts (hm : M.diagram.m=30) (alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) (zero : ears D=0) :
    (∀v∈((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),v≤3) ∧ 0<DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W ∧ 2374≤Degrees.B18Actual.TenDegreeScore.score W:=by
  have limited:=Ports.B18Actual.TenBareTwoPorts.score M T hb hm alt
  obtain ⟨_,_,caps⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have small (v : Nat) (mem : v∈((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)) : v≤3:=by
    have b:=caps v mem
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp (show v∈List.ofFn (steps W) from mem)
    by_contra! high
    have four:steps W i=4:=by omega
    have earned:Degrees.B18Actual.TenDegreeScore.earned W i=12462:=by simp [Degrees.B18Actual.TenDegreeScore.earned,four]
    have z:=Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    change Degrees.B18Actual.TenDegreeScore.earned W i≤Degrees.B18Actual.TenDegreeScore.score W at z
    rw [earned] at z
    unfold Ports.B18Actual.TenBareTwoPorts.bound at limited
    split at limited <;> omega
  obtain ⟨i,atLeast⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOpen.unbalanced M T hm hb zero (Or.inr alt)
  have capped:=small (steps W i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have three:steps W i=3:=by omega
  have read:=Ports.B18Actual.TenBareTwoPorts.read M T i
  have digit:=width M T zero i
  have yes:((originalWord M T.P T.ten T.whole).width) i=3:=digit.trans (read.trans three)
  have occupied:i∈Finset.univ.filter (fun z=>((originalWord M T.P T.ten T.whole).width) z=3):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
  have gain:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.exact_gain R i
  rw [←T.read] at gain
  have unmarked:((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).ear)=none:=T.tag_ear.mpr zero
  rw [unmarked,read,three,triple_unit] at gain
  have total:=Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨small,Finset.card_pos.mpr ⟨i,occupied⟩,gain.trans_le total⟩

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords
