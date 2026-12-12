module

public import DiskCovering.N29.Lower.B17.K10.Twin.Witnesses
public import DiskCovering.N29.Lower.B16.OwnerMoment
meta import DiskCovering.N29.Lower.B17.K10.Twin.Witnesses

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B16.Classification.SixteenMoment DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical

def alpha : ℚ:=(223524747157/1000000000000)
def p (m : Nat) : ℚ:=if m=8 then (9/200) else if m=9 then (39/1000) else (7/200)
def c (m : Nat) : ℚ:=if m=8 then (-472438946233/1000000000000) else if m=9 then (-194994037801/500000000000) else (-334104919607/1000000000000)

def box (i : Fin 1024) :=
  let V:=B16.Classification.SixteenMoment.cell i
  let a:=angleRow V B18.Classification.Eighteen.Chord.q
  a.check V B18.Classification.Eighteen.Chord.q && decide (a.upper≤alpha ∧ ∀ u : Fin 3,a.upper≤c (u.val+8)+p (u.val+8)*V.lo^2)
theorem mesh : ∀ i : Fin 1024,box i=true := by native_decide

def accepted (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) := decide (s.groupCount≤10 ∧
    (∀ j∈Finset.range s.groupCount,(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j).val=22+j ∧ s.groups.getD (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.representative s j).val 10=j) ∧
    (s.radialFloor≤s.groupCount*(B18.Classification.Eighteen.Chord.q-1)^2 ∨ (s.copies=1 ∧ 8≤s.groupCount ∧
      s.radialFloor*p s.groupCount+s.groupCount*c s.groupCount+(17-(s.groupCount:ℚ))*alpha≤3141592/1000000)))
theorem all_rows : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank.all accepted=true := by native_decide
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment
