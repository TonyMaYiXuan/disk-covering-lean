module

public import DiskCovering.N29.Lower.B17.Fan.RoleBudget
meta import DiskCovering.N29.Lower.B17.Fan.RoleBudget
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.Fan.RoleRow
meta import DiskCovering.N29.Lower.B17.Fan.RoleRow

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open DiskCovering.Exact.Certificate
def sampleWord : List Int := [0,2,3,4,4,6,7,9,11,14,17]
def sampleIndex : Nat := 6511
def sampleEdge : Nat := 12
def sampleShell : Nat := 8
def sampleOwner : Exact.Interval.Bounds := ⟨(198189/50000),(7955843/2000000)⟩
def originalRates : Array Int := #[-23297242, -22870692, -22870692, -22274217]
def sampleFeesPayload : CompactStream.Payload := ⟨528, String.intercalate "" [
    "0^8S*1OWt)5fBd!M-Q^m0A&;YKL7x9!]B_#gZF)Laa^gdcYDdU*,n$@6vX^pFFtd2yVJFVK2%qt$qj*TDL0F^uiv+BC3fArjq)nrS4nHBT+*(7apk#9!It7r",
    ";8^)JtF6A)F_4j]Hq;b][$C1KtjQL1vI5$3!.l00:eG?z,9Hk~Gx(JGe1OkM/N~.M&a*KIZ?!ijKb=dKmvRN5,2cs,KP+bt+0phDwtMIe9*4tfgz)lbLp2!3",
    "j.kW/o(?/h*%?WZXAKzR::oGfu1&UK6J17Z(&,wgSw=Ax(U?!iZxqa,4,*wIRKS!QG%+Tdt~qj4/42Pl73Y%[.(R*bR5KkV3pP1z]8Cs+7nMPxrKG5*I+!de",
    "/gOR6QiuRjnobkd&E&Sk(KoClNsP$0LDD;x1cojV?n$zy:,Y1oRxA3PxY@.n=IhO;zRlq@RiF=873+@7,6iXU;Ebdxg!IA+j9H1TXJiGkSJ*ku-B_%9Ni*DB",
    ",F?hm9gE?MjgRXye;/?VfFuy!ASd(r-@/3lDsVp!A1h.*uBhA+?gRIQ4+,I_v)*=R1$rSP&RL)Vg=AFiXPfN9KnN;]Q!-m,g@/^oXDPhUlhZQ.fDPMe?I-xh",
    "(:NFlUS,]g*@C25Vxx;I/yJOR$h;0SGAKpO1.@@)?j_X)6x/eVfTXlzB@~BiN:j-Gc+ODfr4v80r2UwdE[TGYV=PNjQYQvSfU/Oc+PpQS?ANAyli!rgLI3iB",
    "s1pDHcR?nrnu,Aj1uch]WVL)/#=@]YQxJQ)Xfd_k2tCeUK,g*NPW=VN&zSRv[tv/,5PQbV$U~&;X9x7[Kb,@Yl5z!Eg#V_.KO-vDm9f3^](G~_9)NRcgP8I=",
    ";//j?&au(iom@OCCY+?%/LwACx?g$omQAx?lU#&s:D8K.jV6MeX~ktTW28)*Qxj?uIMu2cF3rZ6r_3Iy99iv*m?^^p-$XiIBrahE3ont7v=_:0td~&IrJrD;",
    "Ile3Lc8Za;(uQbKnaY#1Z:1in0UX36Nj8aVGC~Mg4236/;k2ohOZP]w/z#w702"
  ]⟩
def sampleFees : Array (Array Int) :=
  (CompactStream.parse sampleFeesPayload (CompactStream.readArray (CompactStream.readArray CompactStream.readInt))).getD #[]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs Exact.Interval

def subbin (b : Fin 2) : Fin 128 := ⟨64+b.val,by omega⟩
def originalRate := originalRates[3]?.getD 0
theorem observed : words[sampleIndex]?=some sampleWord ∧ DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.remaining sampleWord sampleIndex=true ∧
    sampleEdge∈DiskCovering.N29.Lower.B17.B17Unit22.TipChain.ordinary ∧ (slots (starts sampleWord sampleShell))=[11,sampleEdge,13] ∧
    stepOK sampleWord (starts sampleWord sampleShell)=true ∧
    fs sampleWord sampleEdge=[25,12,13] ∧ originalRate= -22274217 ∧
    ∀ a b : Fin 2,cellCheck (subbin a) (subbin b) (sampleFees[2*a.val+b.val]?.getD #[]) originalRate=true := by
  native_decide
theorem boundaries : (window (subbin 0)).lo=sampleOwner.lo ∧ (window (subbin 0)).hi=(window (subbin 1)).lo ∧
    (window (subbin 1)).hi=sampleOwner.hi := by native_decide
private theorem finer {x : ℝ} (h : Contains sampleOwner x) : ∃ i : Fin 2,Contains (window (subbin i)) x := by
  by_cases cut : x≤((window (subbin 0)).hi:ℝ)
  · exact ⟨0,by rw [boundaries.1];exact h.1,cut⟩
  · refine ⟨1,?_,?_⟩
    · rw [←boundaries.2.1];exact le_of_lt (lt_of_not_ge cut)
    · rw [boundaries.2.2];exact h.2

theorem original_row {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (word : T.word=sampleWord) (left : Contains sampleOwner (length (scaled d T.label 12)))
    (right : Contains sampleOwner (length (scaled d T.label 13))) :
    let p := scaled d T.label
    let s := starts T.word sampleShell
    (originalRate:ℝ)≤(unit:ℝ)*entry T.word p sampleEdge 1 1 ∧
    bill T.word p (17+s.shell) (1/5) (slots s) false=charge T.word p s := by
  obtain ⟨hit,rem,jm,_,step,_,_,rows⟩ := observed
  rw [←word] at hit rem step
  have init := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1).1
  have live : needsFan T.word sampleIndex=true := by simp [needsFan,init]
  have outer := outer_rows_of_original hit live
  obtain ⟨a,ax⟩ := finer left
  obtain ⟨b,bx⟩ := finer right
  refine ⟨?_,original_bill hit live L D.incidences.recurs hu T.order T.arcs T.faces_mem _ step⟩
  exact full_roles outer L D.incidences.recurs hu T.order T.arcs T.faces_mem jm (subbin a) (subbin b)
    _ originalRate (rows a b) ax bx

noncomputable def remaining (w : List Int) (p : Nat→Point) : Prop := budget w p ∧
  (w=sampleWord → Contains sampleOwner (length (p 12)) → Contains sampleOwner (length (p 13)) →
    (originalRate:ℝ)≤(unit:ℝ)*entry w p sampleEdge 1 1)

theorem actual_remaining {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i : Nat}
    (hit : words[i]?=some T.word) (live : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanTight.remaining T.word i=true) :
    remaining T.word (scaled d T.label) :=
  ⟨original_budget T L hu hit live,fun eq l r => (original_row T L hu eq l r).1⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
