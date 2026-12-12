module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggneBcoXBwUCBQMGAwUEAwUIAAAAAAoABwAKAAAAAAAACQAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAACgAAAAAAAAAACQoAAAAAAAAACgAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAABwAAAAAAAAAACQAKCQAACAgIBwoACgAJBgAAAAAAAAAAAAAAAAoAAAAJCgAACgAAAAAJAAgAAAAAAAAGAAAAAAAAAAAJAAAJAAAAAAAJAAAAAAkAAAAAAAgAAAAACQAJAAAAAAAAAAAAAAAHAAAAAAAAAAgJCAAAAAAHAAAJCQkAAAAJAAAICAkAAP1_o_TcIaysRMzIKpv3ZnSUTeqTm_dU85km8yp-xl4_hULHoVDx6FRWPOUTgUpwKU4Kk50iro6ZxsU5xsU5xsU5xsVU42KqcbFV0cbGSfyZWPtYyTwsZJ4WMk4GScDJPKxlTysZU8rLKc6dynWGXOsMudYZc6wzU9JmseloK07xoM6d40JzeKujfuzp3mn_Xkx7b6e8kx7b6fe082Nr6fG0mNr6f7aebHuvp-8k4CJw3Kf4hKepCU9SEp-LiU_FxKc7ic53E5zuJzncTnO4nOdxOfO4nPncTnwuJza4nNriqbXFU2uKptcVTa4qm1xVNriqey4qnsuKp67iro9dzJO0Mk7QyTtDJO0MqeFjKnhYy5_9jLx8kMncDJ3AydwmLHY0xY7GmLHYxk8WMnixk8WmPH50GTqwMnVgZOrCZWP70GTXAya4GTXAya4GprgamuBqa4GprgamuBqfVjU-rGp9GNT6ManJjU5ManJjc5MbnJjc5MbnJ02ZAA"⟩,
  ⟨4054, "!tST6CtFDBAUDBgQFBQUFBwYGBgYGBgYGBgYGBwcJBwkHCQcJBggICQAKCgAICQcIBgkHCgkJAAoACQAJAAAKCQAKCQAACQAAAAoAAAAACQAACQAKAAoKCgkAAAAACgAAAAAKCQAAAAAACgAACgoJCgoKAAAJCQkKCgAKAAAKCQAJCQAAAAAGAAcJCAoICQkJCQkKAAkJCQAIAAkJCQkJAAkACQoJCQkAAAkACQoACQoACQkJCgAACgkJCAoICQkACAkJCgkJCQoJCQkACQoJCQkJCgoJCQkACgAICgcJCQAJCgkJCQoICQkKCQAJCgkACQoJAAoJCQoICgkJCQoJCQkJCQAJCqEUA1PkCOw-M7DXIEdmuNkGchqg-8i0ZlKCB5GoOIFSkCVYnlHyqoNVozKonGnVGHJjSYnG5a2DdmAJU9mYdxqGYgSpbMw2YVQfPT7kGXsMqERKsT1BrkKoNlo2FVToVVhQ1TmKou9Q_UPOWjVUC3rKvEKDUd6d4anZSAOeoMJElpAlmT-6K0w6oVaOg7wzVVXl7FUXrTdUgSn56o36FUH8NrRXEmCIXyAOxCM6vZC576DKMESsjZjG1CoU6No4Rn18AC-GiuMp9zT8YIKyNmXJaHRXBTelm9ujEaI4PwCoZiJf-nHswrstUHaNUHnEnealfqkCOeqPEilqj2iLtRsrBPQTPWG4adrECVDPWHSQqg_oRay9zS3TV1UlG1BxkCUyxGM0qgzxfLa2yJl_i1jtBk9-te8YasjZTvWFGnpJOMfIvWsK_pbJOSuAqFO5UUaeY1S4TIuY09NJwFlC5zGi2DnSX96Lsgn9Wl6JQOet7t2ZOknTLN8OxdltfCpKs1BhPbBMl3BiNh2om7OqLb3dME-vNHCH5ME092keIhUlxBguE-5mC8MHxxZiC9cJ9PcQLNaLDTFs3SbT_TUM8Y3iGUG2nuNBuuv_27quOW0_XIEqOzXHmQqg_sxfUdJieo6x2eUax7lHB1XQ3KndrOUX9LNsthTcafKFSjeIkzhRuch4uC9_LhuzClrWetpXk6REnPTBpXg3UTfsOoMCl2EK8QU25_bpX9PSIKVz83y6b2sTi5yCdi-udQOzNBP4EclpemaKxJpmvb5MC9049yYPa1UEWJATrmzch6KFUG7aNS-6lU9UW6duAqjluAvPBwhBvYqhwkCVdWIR7LE37Z6wMk4L8VyChXqVuxmdoyhX877cZ3woNPQh-L1COK8RF14wrjp-l7K-QRcRBRucOKHhBnYaoO-Hq-QScWMN1V4cbKo36GJ7cUNieqenRaNjl5Go6DYvnPhlZfne9PAeylzcYDxXWUwHteiaTAep6DJ_Ukji3CIvrlT2wL8Z78gFMc57w1aJOgBDWT1nTrDYvb17153Ou-VV7ftg7Em-biog9-Ypshlor7FQfMTE_9AfRBxahEWuXKztNUHbFo1MT9rirEovqeoBRuagFgwagZmeMydIEr0bp2nx30-NwsLbo_x7J58mSalEWHioP2Yqg-eiTpsK0502fBlZKBJw8YOI0v-KxKx-1BOuc5-n2IXuUIuxDBdkxe5dFsSdlAfrr7tRlceZDqetBDPZrnzUWjdc8sBnxGnNO3ldXXyF4hzwPvdqKnbRFfuwXdLdoLxZ7do9jkV8hqURcV643aaeG9S07uZm9DxnrxhPZPdIk3q5MJ5mG1Qf6ZK9Mn3PLGXhXp0jmoxW-VJ48YT7mDVTxscT7l7jnVYbVB81C9vc4_jHFra-jR70m0pE-5iOK8iGbVOmRiu-1j7nbDlvgA"⟩)

/-- Supply a `CompactData.Reader (List Row)` for the original row order.
`PackedData.parse` checks complete consumption. The same gate checks the
row count and runs the original predicate on each row. -/
abbrev decodeRows := DiskCovering.N25.Lower.B16.Wheel.Circuit.parse

def check (data : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code) : Bool :=
  match decodeRows data with
  | none => false
  | some decoded => (decoded.length == blockSize) && decoded.all accept

theorem checked : check code = true := by
  native_decide

def rows : List Row := (decodeRows code).getD []

private theorem block_sound_of (data : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code) (ok : check data = true) :
    decodeRows data = some ((decodeRows data).getD []) ∧
    ((decodeRows data).getD []).length = blockSize ∧ ((decodeRows data).getD []).all accept = true := by
  cases h : decodeRows data with
  | none => simp [check, h] at ok
  | some decoded =>
    simp only [check, h, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨by simp only [Option.getD_some], by simpa only [h, Option.getD_some] using ok⟩

theorem block_sound : decodeRows code = some rows ∧
    rows.length = blockSize ∧ rows.all accept = true :=
  block_sound_of code checked

def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, block_sound.2.2⟩

theorem format_checked : (decodeRows code).isSome=true := by
  rw [block_sound.1]; rfl

theorem rows_eq : rows=(decodeRows code).getD [] := rfl

attribute [irreducible] code rows

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block003
