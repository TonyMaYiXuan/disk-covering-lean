module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnnBf0WBgYCBAQFBAYEAwMHAAAAAAoACAAKAAAAAAAACAAAAAAAAAAABwAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAACQAAAAAAAAAACQAAAAAAAAAACAAAAAAAAAAACAAAAAAAAAAABQAKAAAIAAcAAAAAAAAAAAAACgAAAAAACAkAAAAJCQAJAAAAAAAAAAAFAAAAAAAAAAAGAAAAAAAAAAAAAAAAAAkAAAAAAAAAAAAAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJAAAABwAAAAAACAAACQAAAP7_4_rYLmRpE2vIql5lyuuzX-FC6lSupVLqVa-ZYvkXK-RdL0GL5jnjJQslCyULJQslCyVKyVKyVKyVKyVSyVS9SrXqVfT1GcfzcsXfcsXfcsXfcsXfcuV33Lld9y5Xfcul33Lpd9y7X0GLsDF2Bi7A5XYHPHYphOPaKYVj2imF49opg8e0DFqBi1AxagYtQMWoGLUDFqBi1AxagYtQMWoGLUDFqBi1A5WoHK1A5WoHK1A5WoHK1A5WoHK1A5WoHK1EuaWdpXMDlcwOVzA5XMDpcwOlzA6XMDpcwOlzA6XMDpcwOlzA6XMDtagdrUDtagdrUDvpqBi-wMx-sOQG-ETfRDvjzKpeZV9PIdcf7teP3G04_GF5Y_cbTj8zx9Nnj342nH_i8se_G04--6649-KkkWSRZJlZJlZJlZJpZJpehNr0JtehNr6k30-uzx8cVJLx8cVJLx8cVJLx8cVJQvG5QvG5QvG5UrxuVK8b1U3Q"⟩,
  ⟨3898, "!8iLSCJk0BAUDBgQFBQUGBwYHBQgGBgcHBgYGCAYIBgcHBwYIBgcICQoKCQAIAAYHBgoGAAgKCgAAAAAJAAoACAAACgoKAAAAAAAAAAAACQkACgAAAAoAAAkKAAAAAAAJCgAKCQAAAAAAAAAAAAoACQoACgoKAAAKCgoKCgAKCgAACQoAAAAGAAcACAAJCAAAAAAJCgAJCQkICQkICQcKCAgKAAAJAAkKCgkACQkACgkKCgkACQAACQkKCAkJCQgACAAKCQkJCAoJAAoACQoACQkJCgoICgoKCQAJCggKCAAKCAoAAAgIAAgACgAAAAAKCgoKAAAJCAoKAAkKCQgICgoICgAAAPUpBlCCB4kQzwHCAPDYJ26TF08xBk-CCsSiEckBhAjw2Chdsu7jotlLc3pqKJOWg4xq18tETkRAlTTxDpoXzEN4xqKNP1IVZFLT3LRE7EQI54h4UMT9yGaCMY9kHX8TDkIEqeiQf-hvsNUnoIunYwmwqeiWDCv_VevIKNd5BxjNvryIPTKNPBQ5GNlDd3bb7ybeEyyREqaeyPzQr42qT8uWp1GtvFCOSDfIiVhzPjdqpOvKn8WuUiVfdawfd878GibTkpcViURDPgz0KD5BPcQw9vdMPhd86rMFJg-B7OK4YrEAnmA_IrSrvG5KOQFaye-PP_xrcbr29FrAyDbCpp5HsgyU91lgQryxNCOwHISBHNCMxCrp0njaibijOIJurbiH6htOfUhZNEOOhVJ7m7sItwc1sBieMsnbGrVbJWJQ_8yLeL70G0z4kW3tplrZRX2mWOOBooX87tTkVAHU9FZujEX1aheDdWylueZa-y-XxGiYnUY3WnjGlX1GX2_suxEAc8Y8KFawXyWbjBe3hWV7y1ps8eWDon7402c0dBopvG6DRVqvDrD4Anh1i10_7WxbdjpNW-HW82XBzmX3XVBnMJlXOYXeezmctNwgn4WL_oKBzRd8XCiX9qG4xrBieLUVNGNHe3IOLYwm4SAUyiIcZCqTbu7aUp7-V7pRhuJfXwCjX_Du_8o27ITz41WR8jVTqOFQnIwFUnwUWO46G306qzfGRfdNFftu5SJXvptSKhIEpyeEe0qk1WO8462-QBzw4GSj3JV9W1g-gpRMJPKdN0Mr6DS9ZJUQayYLj2vaX1jKi_yTJ1e7OsHYP3CeWs_7QqC29myLynSoTlO1fXr7l7qSB2NOWg7I2fF4CSUnZjcmnfHsNp0g3mA3JF8I1SDttL7UhPp7UilUnz08I7V5opoLzT2ng18Ffoq0Qpyr8rQ6KIPSffkIEdEg-hewhmMZslBL51gfy0vNsFCvNsHSf3pyU3_CUnsyVP-hT3FPZsqdKUjq_lKxy6eyFOJ4lRU8QzL_HQUNXHQX6VcdFqdfSlXOoHRK9PsI-tpPOgVM6PWX2Wj8CG4Ly3rYKsvrJrPqVdPXQVZeVXcfPIFJ1P2k32KA"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block002
