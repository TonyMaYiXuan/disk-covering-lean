module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket
meta import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block002

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (6,19), (12,21), (19,21)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .add 5 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨5,12,6,12,[19, 21, 12],3⟩, .add 14 0, .rise 12, .add 1 0]⟩
private def row001 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (7,20), (13,22), (20,22)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .add 7 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .reduce 0 ⟨6,13,7,13,[20, 22, 13],3⟩, .add 14 0]⟩
private def row002 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (2,17), (5,17), (9,21), (12,21)],[.rise 12, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨12,0,13,0,[0],1⟩, .rise 0, .add 1 0, .rise 1, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .reduce 0 ⟨1,5,2,5,[17, 5],2⟩, .add 8 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .add 5 0, .rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨8,12,9,12,[21, 12],2⟩, .add 8 0]⟩
private def row003 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (4,19), (7,19), (9,21), (12,21)],[.rise 12, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨12,0,13,0,[0],1⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .add 5 0, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .reduce 0 ⟨3,7,4,7,[19, 7],2⟩, .add 8 0, .rise 7, .add 1 0, .rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨8,12,9,12,[21, 12],2⟩, .add 8 0]⟩
private def row004 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (5,19), (8,19), (9,21), (12,21)],[.rise 12, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨12,0,13,0,[0],1⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .add 7 0, .rise 4, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .reduce 0 ⟨4,8,5,8,[19, 8],2⟩, .add 8 0, .rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨8,12,9,12,[21, 12],2⟩, .add 8 0]⟩
private def row005 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,16), (3,16), (5,19), (8,19), (10,12)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨14,3,0,3,[16, 3],2⟩, .rise 3, .add 1 0, .rise 4, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .reduce 0 ⟨4,8,5,8,[19, 8],2⟩, .add 8 0, .rise 8, .add 1 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨9,12,10,12,[12],1⟩, .add 6 0, .rise 12, .rise 13, .add 1 0, .add 3 0]⟩
private def row006 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,16), (3,16), (6,20), (9,20), (10,12)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨14,3,0,3,[16, 3],2⟩, .rise 3, .rise 4, .add 1 0, .add 3 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨5,9,6,9,[20, 9],2⟩, .add 8 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨9,12,10,12,[12],1⟩, .add 6 0, .rise 12, .rise 13, .add 1 0, .add 3 0]⟩
private def row007 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,16), (3,16), (8,21), (11,21), (12,14)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨14,3,0,3,[16, 3],2⟩, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .add 7 0, .rise 7, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .reduce 0 ⟨7,11,8,11,[21, 11],2⟩, .add 8 0, .rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .reduce 0 ⟨11,14,12,14,[14],1⟩, .add 6 0]⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := [row000, row001, row002, row003, row004, row005, row006, row007]

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row => xs.all (PathProgram.Row.valid))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block002
