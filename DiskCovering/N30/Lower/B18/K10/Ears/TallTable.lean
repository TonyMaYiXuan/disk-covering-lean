module

public import DiskCovering.N30.Lower.B18.Fans.Three.Decision
meta import DiskCovering.N30.Lower.B18.Fans.Three.Decision
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable
open Fans.Three.B18Actual.ThreeFanDecision

def rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.85,4.5527,0.45⟩
def box : Fans.Three.B18Actual.ThreeFanCell.Box:=⟨3.75,Classification.B17Profile.Switch.SeventeenProfile.q,0,1.32⟩
def verified (tokens : List Nat) := (whole tokens).any (fun t=>accepted rate t box)

def code0 : Exact.Certificate.CompactStream.Payload := ⟨547, r"0^8S*009J_1OoyAL.9r[000Fv/KxSKG=di-35=)nkOd4tASj/780CO8).7uWfH4pS07L//0Eh/#APLyO9EX;--y[s?g#m?Es3VX90g^X89B;ownZS@%01+&J1!n*v4v+vyFae5)ASOU4lz-;F&.WMR0P%o]Ex.ifBo7/1056yyw*Yhk0XL543Zek"⟩
attribute [irreducible] code0
def block0 : Exact.Certificate.IndexedBlocks.DecodedBlock decode :=
  ⟨code0,(decode code0).getD [],rfl,by unfold code0;native_decide⟩

def blocks := [block0]
def tokens := blocks.flatMap (fun b=>b.rows)
theorem certificate : verified tokens=true:=by
  unfold tokens blocks block0 code0
  native_decide

theorem book : ∃t,accepted rate t box=true:=by
  have h:=certificate
  change (whole tokens).any (fun t=>accepted rate t box)=true at h
  cases test:whole tokens with
  | none=>simp [test] at h
  | some t=>exact ⟨t,by simpa only [test,Option.any_some] using h⟩

end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTallTable
