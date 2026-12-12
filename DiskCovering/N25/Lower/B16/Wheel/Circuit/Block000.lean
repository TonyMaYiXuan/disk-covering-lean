module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnlBbYVCQYCBgIIBAcEAwUHAAAAAAoACgAKAAAAAAAACAAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAACQAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAABgAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAABwAKAAAKAAAAAAAAAAAAAAcABwAAAAAAAAAAAAAAAAAHAAgAAAAAAAAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAABwAAAAAAAAAACAAAAAAAAAkAAAAAAAAABgAABgAAAAAACQAACAAAAAcAAAAAAAAAAAAAAAAABQAIAAAAAAAAAP4_4_b6ADjHKFXzhi-XqXU9S75_uYrl9TDPqYqf0Yvn6mH02Emws2Fmw1NhqbDU2G5sNzYbmw3z2ME2MM_0xU_sxfP-fpjl-tCib6FE30KZvoUzfQpm-hVTfQqpvoVU30Kqb6FXOhVzoVc6FXOhV8-hgn3MM-xip_hi-X_6lk8hZPIWTyFs8hbPIWzyFs8hdTqF1OoXU6hdTqF1OoXc7aF3O2hdztoXfPtoYJ0MM-xiuX4TBPnUwT51ME-dTBPnUwzvqYZ31MM76mGd9TDO-pip7Bip7Bip7Bip7Bi520MXO2hi-fbQwT7mH0_PoJMokyiTKJMokyiTKJMokyiTKJMokyiTKJMokyiTKLMosyizKLMosyizKLPhFnwiz4RZwizhFnCLOEWcIs4RqcI1OEanCNThGpwjU4RqcI1OEanCNT3Rqe6NT3RqeEanhGp4RqeEbnhtsqw"⟩,
  ⟨3759, "!tCHEB_AsBAUDBgQFBAUFCAYGBgkGBgYGBgcGBwYIBgcHCAcIBggJCQAAAAAHCQcHBgAGAAgKCgAAAAAJAAoACggKCQAAAAAAAAAAAAAKCgAAAAoKCgAAAAoAAAAACgAACQAKCgAAAAAAAAAKAAoKAAoAAAAACggKCgAJAAAJCQoACQAAAAAGCgcACAoICAoKAAAKBwgICgkICAoKCgkJCAAKCgAKCQkKAAoKCgkACgAKCAoJCAoKAAgACQoJAAoKAAkJAAAKCgoKCgAAAAoAAAgKAAAACgkJCgoIAAkACggKAAoKCQkJCgAACgAKCAAJAAAKCQoKCAkKCgoKCgoIAAgKCgAAAODWDKUEDyZh8oSUgEpqmHDSs0wH3OOUy8q7OOuGzEQSmqceopKzbxO64bbYIkpqtj3HH7ZAkiqtj71JWfoKwGZSAgmTNKOWDkIEjaZB4CVmeJQ0kyapOUqiHUBNXqBr9Uw9LfdpTKCps0WeaF7Q3_NHh8FG2wPB1QV7gao0lUWOY40JeplxqCq1FUFRv-EiE-S-KcAfj3V71-UgDqmGwpMB1nmYt-HsLD8y75zjqPX7HzJKb5AjvPjvWr_Y27CkKBmWcQgj-BCge7sv8hy475Tr2UdtityCdemo7Y3IcvSPpOIZzBf2LOYfmvZRpI_TMzNxC7zoKyLW64gO9B9a91wkh_kWMw4H5iBHTND7DO0q_lGk4IkvUzjNcdnIEkFM4-JSVn4-DjZG-0DKLgbL3HVR3HFsee31VUQ7L1nbUaHAvAw4h39jSaUD2gcPYdwi-QXpmz2lGDpsYX_hVfKdnGO2MzE6z5Ux9Z_vr_mOZ8gbIv3mnINHec9UefJpqoxdqZpI7TLDtTR_Q6GyLzzKXF9NXEoZhkx-F7KsMkf7xx8rEX6Lpfx7as-SPanZ-mI2mQeU1fyWm84G7cZoHduDXcguECSSq4P_UlZ6q_qnxuQ4V6xyHIfytR47PCTqBHXvdcGsqx4sklwgR1XB0Wf6p3MM36Avp2rtA_VyKggSS1UD1wlZ9JfTtYuvbZuvw69uHQlJ17q7ybnqbWbuA9wI6vo2UpmHOs5yilezlF-D2crGpIL0VMpQHVRDT_avpcuiAgSXb0AyW1mMB_0ptjksj3oKJn4zRSIMB7aiiZ_z8sh6IrM808w_IyiOPzlFE99rkHrBvzuVnt-X0DM36GczE8TjmTY-XPZ9819ezBepmPxsBo9yZnU3BWaLwgkZtWm0zDYVYwKEtC9ZZ0Dq7zWWEnZ90fbfHH5ORa7LjQl29FD2XLPmvARMwmcQ7dmExog"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block000
