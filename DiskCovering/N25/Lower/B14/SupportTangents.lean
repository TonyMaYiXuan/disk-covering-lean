module

public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.Classification.B14SupportPrice
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.N25.Lower.Classification.B14SupportPrice

@[expose] public section

namespace DiskCovering.N25.Lower.B14.SupportTangents.Block000

abbrev Row := Classification.B14SupportPrice.ThreeLines
abbrev accept : Row → Bool := Classification.B14SupportPrice.check
abbrev blockSize : Nat := 1

/-- Decoding and any source-table lookup must return none on a malformed row.
The gate also checks the original block size and the original row predicate. -/
def decoded : Option (Array Row) := some #[{
  single := {
    kind := .F,
    anchor := (166092247/2500000000),
    value := (63050361/500000000),
    intercept := (9647613/50000000),
    price := (50297/50000),
    sinAnchor := ⟨(207205573542312399/1000000000000000000), (103602786771156201/500000000000000000)⟩,
    cosAnchor := ⟨(195659484849879063/200000000000000000), (489148712124697659/500000000000000000)⟩,
    sinValue := ⟨(19293796599649043/50000000000000000), (385875931992980863/1000000000000000000)⟩,
    root := ⟨(23880375801852579/200000000000000000), (119401879009262903/1000000000000000000)⟩,
    radialProfileRoot := ⟨(2390796144290774861/1000000000000000000), (1195398072145387457/500000000000000000)⟩
  },
  double := {
    kind := .G,
    anchor := (63309133/1000000000),
    value := (191376213/1000000000),
    intercept := (25508141/100000000),
    price := (50297/50000),
    sinAnchor := ⟨(39516562430714019/200000000000000000), (98791406076785049/500000000000000000)⟩,
    cosAnchor := ⟨(980286199199747497/1000000000000000000), (392114479679899/400000000000000)⟩,
    sinValue := ⟨(282826998352338749/500000000000000000), (565653996704677501/1000000000000000000)⟩,
    root := ⟨(67364662025850617/500000000000000000), (67364662025850621/500000000000000000)⟩,
    radialProfileRoot := ⟨(116628567245759659/40000000000000000), (2915714181143991533/1000000000000000000)⟩
  },
  distinct := {
    kind := .F,
    anchor := (686113719/10000000000),
    value := (61892857/500000000),
    intercept := (10066211/50000000),
    price := (56491/50000),
    sinAnchor := ⟨(53470934623746007/250000000000000000), (213883738494984031/1000000000000000000)⟩,
    cosAnchor := ⟨(976859123112134979/1000000000000000000), (488429561556067491/500000000000000000)⟩,
    sinValue := ⟨(379156248161704147/1000000000000000000), (7583124963234083/20000000000000000)⟩,
    root := ⟨(106979927207633557/1000000000000000000), (53489963603816783/500000000000000000)⟩,
    radialProfileRoot := ⟨(244050488081950533/100000000000000000), (610126220204876347/250000000000000000)⟩
  }
}]

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

end DiskCovering.N25.Lower.B14.SupportTangents.Block000
