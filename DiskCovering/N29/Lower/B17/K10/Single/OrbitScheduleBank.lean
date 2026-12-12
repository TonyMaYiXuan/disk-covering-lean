module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group00
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group01
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group02
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group03
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group04
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group05
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group06
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group07
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group08
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group09
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group10
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group11
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group00
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group01
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group02
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group03
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group04
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group05
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group06
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group07
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group08
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group09
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group10
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBlocks.Group11

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
def sheets : Array (Sheet scalar vault):=OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group00.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group01.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group02.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group03.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group04.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group05.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group06.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group07.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group08.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group09.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group10.sheets ++ OrbitScheduleBlocks.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.Group11.sheets
theorem exhaustive : ∀ k:Fin 471,k∈shapes → ∀ e:Fin 10,
    sheets.any (fun s=>s.key==k && s.ear==e)=true:=by native_decide
theorem entry (k:Fin 471) (m:k∈shapes) (e:Fin 10):∃ s:Sheet scalar vault,s.key=k ∧ s.ear=e:=by
  obtain ⟨i,hi,row⟩:=Array.any_eq_true.mp (exhaustive k m e)
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp row
  exact ⟨sheets[i],beq_iff_eq.mp a,beq_iff_eq.mp b⟩
noncomputable section
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
theorem original (S:Supply D Q hb cv) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)):False:=
  excludes S M cap scalar scalar_sound vault entry
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule
