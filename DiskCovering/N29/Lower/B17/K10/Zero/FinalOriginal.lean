module

public import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnuli
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalGates
public import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnulusExit
meta import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnuli
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalGates
meta import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnulusExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FourPorts
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear

def keys0 : List (Fin 471) := [0,1,2,3,4,5,7,8,9,10,11,12,14,15,16,17,18,19,20,22,23,24,25,26,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,47,48,49,50]
attribute [irreducible] keys0
def keys1 : List (Fin 471) := [51,53,54,55,56,57,58,59,60,62,63,64,65,66,67,69,70,71,73,74,76,79,80,81,82,83,84,86,87,88,89,90,91,93,94,95,96,97,99,102,103,104,105,106,108]
attribute [irreducible] keys1
def keys2 : List (Fin 471) := [109,110,111,112,113,114,115,117,118,119,120,121,122,124,125,129,130,131,132,133,134,135,137,138,139,141,142,144,146,149,151,154,155,156,158,159,160,161,162,164,167,168,170,173,174]
attribute [irreducible] keys2
def keys3 : List (Fin 471) := [175,176,178,179,181,182,183,185,186,187,188,189,191,194,196,199,200,202,203,204,205,207,208,209,210,211,212,214,215,216,218,219,221,224,225,226,228,230,233,235,237,240,242,243,249]
attribute [irreducible] keys3
def keys4 : List (Fin 471) := [250,251,252,253,255,257,258,263,264,265,267,268,274,276,277,278,282,288,291,292,293,295,296,297,298,299,301,302,306,307,308,309,310,311,312,314,315,319,320,321,324,325,329,330,332]
attribute [irreducible] keys4
def keys5 : List (Fin 471) := [333,340,341,342,343,344,345,346,350,352,353,354,356,357,358,362,364,366,367,368,372,373,374,376,378,381,382,384,385,386,388,390,398,399,402,405,406,408,411,412,413,415,417,419,422]
attribute [irreducible] keys5
def keys6 : List (Fin 471) := [424,429,430,432,435,436,438,440,443,454,455,467]
attribute [irreducible] keys6

def pages : List (List (Fin 471)) := [keys0, keys1, keys2, keys3, keys4, keys5, keys6]
def grade (k : Fin 471) := pages.any (fun keys => keys.contains k)
theorem pages_good : pages.all (fun ks => ks.all (fun k => (List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.checked k))) = true := by native_decide
theorem all_paid {k : Fin 471} (hit : grade k = true) : (List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.checked k) = true := by
  obtain ⟨keys, member, contains⟩ := List.any_eq_true.mp hit
  have pos : k ∈ keys := List.contains_iff_mem.mp contains
  have hks := List.all_eq_true.mp pages_good keys member
  exact List.all_eq_true.mp hks k pos

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FourPorts

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked high no_four word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

abbrev actual (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) :=
  S.toCoordinates

/-- This record retains the original exterior in every consumer. All direct and
unmarked high rows are eliminated, as are the extra five-degree rows at their physical grade. -/
structure Live (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) where
  word : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id
  pose : Central.Classification.SeventeenCentral.Catalog.Pose
  shift : Central.Classification.SeventeenCentral.Annular.ShellSlot
  reverse : Bool
  named : width C.cumulative pose=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g word
  chart : ∀j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g word (perm shift reverse j)
  route : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C word
  early : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate word≤1 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed word=false
  common : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate word=2 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.signedTest word=false
  no_direct : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate word≠3
  no_high : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded word=false
  no_five : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5 → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.recorded word=false
  no_four : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤5 → FourPorts.grade C.key=true → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.recorded word=false
  upper : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤8
  exterior : ∀ row∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.bank,row.id≠word
  tight : ∀ row∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet.bank,row.row.wallet.id≠word

theorem original (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (zero : (origins D hb).card=0) : Nonempty (Live (actual S)) := by
  let C:=actual S
  have grades:=S.toGraded.no_nine zero
  obtain ⟨i,p,s,b,word,chart,src,early,common,joint,high,low,_,U,loc,cost,whole,_,tight⟩:=S.five_word zero
  have ps (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key k=true := by
    rw [←DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.port_eq];exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range universal ⟨Nat.zero_le _,(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.portIndex C.key k).isLt⟩
  have port_all : (List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key)=true :=
    List.all_eq_true.mpr (fun k _=>ps k)
  refine ⟨⟨i,p,s,b,word,chart,src,early,?_,?_,?_,?_,?_,grades.1,whole,tight⟩⟩
  · intro h
    have bad:=common h
    change ((List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key) && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.signedTest i)=false at bad
    rw [port_all, Bool.true_and] at bad
    exact bad
  · intro h
    have equal:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.accepts_word direct_complete C.key i h
    exact Bool.false_ne_true ((joint h).symm.trans equal)
  · cases flag:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i with
    | false=>rfl
    | true=>
      have ok:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.paid high_complete C.key (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.position i)
      exact False.elim (Bool.false_ne_true ((high flag).symm.trans ok))
  · intro five
    cases flag:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.recorded i with
    | false=>rfl
    | true=>
      have ok:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.paid five_complete C.key five grades.1 (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.position i)
      exact False.elim (Bool.false_ne_true ((low five.le flag).symm.trans ok))
  · intro small supported
    cases flag:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.recorded i with
    | false=>rfl
    | true=>
      let j:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.position i
      have rowOk:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.one_of_range five (j:=j) ⟨Nat.zero_le _,j.isLt⟩
      have costs : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.ticket C.key j=true := Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨port_all,FourPorts.all_paid supported⟩,rowOk⟩
      exact False.elim (Bool.false_ne_true ((low small flag).symm.trans costs))

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
