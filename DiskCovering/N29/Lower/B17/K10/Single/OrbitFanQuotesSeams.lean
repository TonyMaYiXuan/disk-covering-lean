module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesSeamBank
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesSeamBank

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams
open DiskCovering.Geometry.Basic (length)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans

theorem attested : charges.length=11534 ∧ charges.all (valid (run true instructions))=true:=⟨shape,verified⟩
def raw:Std.HashMap Nat (RawWord true):=cache true charges attested.2
def priced:=chargeWith raw
set_option maxRecDepth 1000000 in
theorem complete : raw.size=179256 ∧ DiskCovering.N29.Lower.B17.B17Unit22.words.all (fun w=>
    match raw[packed w]? with | none=>false | some e=>e.cuts==w)=true:=by native_decide
attribute [irreducible] raw
theorem cached_word {w:List Int} (member:w∈DiskCovering.N29.Lower.B17.B17Unit22.words):
    ∃ e,raw[packed w]?=some e ∧ e.cuts=w ∧ e.bill=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.lap w:=by
  have found:=List.all_eq_true.mp complete.2 w member
  cases hit:raw[packed w]? with
  | none=>simp [hit] at found
  | some e=>
    have eq:e.cuts=w:=beq_iff_eq.mp (by simpa only [hit] using found)
    exact ⟨e,rfl,eq,eq ▸ e.exactBill⟩

theorem sound (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List Int) (yes:priced k w=true):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k w=true:=
  soundFor raw k w yes
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams
