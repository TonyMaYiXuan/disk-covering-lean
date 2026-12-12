module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 72
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨649, "!igWtA7MOBQQCBgQEAwQEBAYJAAAAAAcABwAIAAAAAAAABwAAAAAAAAAABgAAAAAAAAAACQAAAAAAAAAAAAkAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAkABwAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAAAAAJAAAAAAAAAAAAAAAAAAAABwkACQAAAAkACAAAAAAJAAcACAAAAAAIAAkAAAkAAAAJAAAACQAAAAAIAAAACAAAAAAAAAkJAAAAAAAAAAAACAkJAAAAAAAACAAAAAkAAAkAAAAAAAAAAAAACQAAAAAAAAgABwAAAAAAAAAABgAAAAAAAAAABgAAAOztbcDiM3m3czne6Kng9CnQzJ0KL0eh50ehTo9FXph74lK-JVXxMy-T5jzyfMV8MPPvTgo5snCo5tH2aeGKnuaPZHrwr7WHq-TvmT4skDx5skCjzZIK9XCdWEXqwi9WEXqwnvqwlfiwqvkUXsxRezFF7MUXsxRezFPerFK-5jMvqxm8_hhF_9kgUf4EX1Z0PPk2FHzyvfHk2FHMnSfDLCj4R7b6GFHZe-Pvk6FPfk6FPfkIv8joqfpkJ76AnvoYUforcCV6thR8Wz3BQ8_J8VH1yfcPP9ebjwyw8fto336Ee5xbp_jhQA"⟩,
  ⟨2298, "!0RT-BtIpBAQDBgQFBQUFBwYHBwYGBwYGBgYHBwYHBgAHCAkIBggIAAoKCAAHCgYJBgAHCgcKCgAAAAAIAAAACAkACQAACgAAAAAAAAAACgoKAAAAAAAACQAAAAAAAAAKAAAAAAAKAAAACgAKAAAKAAAAAAAKCgoKCgoKCgAACgoAAAAACgoGCAYKCAkJAAoACgoICgoKCAoIAAgACAAICgoACQoJAAcJCgkJCgkACgkJCQoKAAAKAAgKCAoJAAgAAAAKAAkACQkJCQAAAAgJAAAKCggJCgoACAkKCggACAoJCgAKCgAKAAAKAAoKAAAACgAJCQgACQAJAAkACQAICQkJCAAJCaTzjRsBAkngGccG8IEl_eDhhfScpSpEK0CCYJBzg20QJc9FoaBrpRtSIUipnZR_YbIyZJBo1pkaUqt_4V0UuOykRLnolGqbZWeTBKnvnUjZRWftUo1OEmYiNusj8u6PqcsXSBLgoujqmulM06kQogQXgktDCGxK5ppEM97QNkxX-Kc3GPbORbYCASeIZxx9w8eC6QJKLo-YLqSlMytmuIvBK98LgSePNcZMV_z5rPKch8wmq_1x3aCE-SuoEgD8e6FaRp2TXHjWfkS0_IQCX5R2zt882a6FYVzjgotD9TXSli5-SCxIrdNJBsvYtn8UFiVXyhJRtPb6zx1ZC4iBLvTxD1W0oupNQR_Solq6Km3p7Q9dmMNkR7pk6r2ZZ5BzDbSjtSbgjy178PkCXkXnxgbSgqTtG0ogRLwX4hhjxwUDNMQRLFSdgygZoKdiTPFKK_5Xpb4kh944dNjreg5SnYVhXk_cZLh-9kOwZP1-0B2zZ_JpmIuHnsjor5bhbj1GVyBle65HyWvtkIiXenVrNV1GxXp5E9CpFyBjzq9wUotnKbH1mAQM4jiQDx2cRwZ49zHh5YxPNGiLeEWfbKCvxVDSFnCMnyvUyxZ_x1XeUEvPd1Ratv-FeHND1VQOkCTIdFDP3UWpc5CPTQ8xhWFVLd-s8xNkeJ4qumtFv0VvzXjclMX2LnTW9oHb11l9vka6-BledwQzaMp7e0dvlrs1Cv_7wGrD-y4ea9D9gr9J4tPFoZ_SvgOjjHsHDpPQ-Byv9DxamLQrjvZNHA-dWV0a3jayinxNZXtfG258VYrCuE4lgX2dxwti3wXcSYbJ-tw34fA9A-QJLz49FnfeubdezNc69cl4nQVDvbfWrq3tv9H1fhaXegHps23xogA"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block012
