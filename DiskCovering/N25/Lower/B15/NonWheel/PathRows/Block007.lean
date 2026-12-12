module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket
meta import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block007

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,15), (1,15), (2,4), (6,18), (6,19), (11,21), (11,22), (15,18), (15,22), (19,21)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .reduce 0 ⟨14,6,0,6,[15, 18, 6],3⟩, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .add 7 0, .rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .add 0 26, .reduce 0 ⟨10,1,11,1,[22, 15, 1],3⟩, .add 27 25, .add 0 24, .reduce 0 ⟨1,4,2,4,[4],1⟩, .add 3 0, .add 0 25, .add 24 21, .add 0 21, .add 0 20, .add 0 19, .add 0 17, .reduce 0 ⟨5,11,6,11,[19, 21, 11],3⟩, .add 6 0, .add 21 0, .add 20 18, .add 0 17, .add 2 0]⟩
private def row001 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,15), (1,15), (5,18), (5,19), (7,9), (11,21), (11,22), (15,18), (15,22), (19,21)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .reduce 0 ⟨14,5,0,5,[15, 18, 5],3⟩, .rise 5, .add 1 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨6,9,7,9,[9],1⟩, .add 6 0, .rise 9, .add 1 0, .rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .add 0 27, .reduce 0 ⟨10,1,11,1,[22, 15, 1],3⟩, .add 28 26, .add 0 25, .add 2 0, .add 25 22, .add 0 21, .add 0 21, .add 0 20, .add 0 17, .add 0 16, .reduce 0 ⟨4,11,5,11,[19, 21, 11],3⟩, .add 7 0, .add 20 0, .add 19 17, .add 0 16, .add 2 0]⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := [row000, row001]

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row => xs.all (PathProgram.Row.valid))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block007
