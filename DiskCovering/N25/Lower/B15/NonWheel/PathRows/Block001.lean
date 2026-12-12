module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket
meta import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block001

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (5,19), (9,19), (12,13)],[.rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨11,0,12,0,[13, 0],2⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .add 7 0, .rise 4, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨4,9,5,9,[19, 9],2⟩, .add 10 0, .rise 9, .rise 10, .add 1 0, .add 3 0]⟩
private def row001 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (6,19), (12,21), (19,21)],[.rise 12, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨12,0,13,0,[0],1⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .add 9 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨5,12,6,12,[19, 21, 12],3⟩, .add 14 0]⟩
private def row002 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,15), (2,4), (9,21), (15,21)],[.rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨8,0,9,0,[21, 15, 0],3⟩, .rise 0, .add 1 0, .rise 1, .rise 2, .add 1 0, .rise 3, .add 1 0, .reduce 0 ⟨1,4,2,4,[4],1⟩, .add 6 0, .rise 4, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .add 7 0]⟩
private def row003 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,15), (3,5), (9,21), (15,21)],[.rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨8,0,9,0,[21, 15, 0],3⟩, .rise 0, .rise 1, .add 1 0, .add 3 0, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .reduce 0 ⟨2,5,3,5,[5],1⟩, .add 6 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .add 5 0]⟩
private def row004 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,23), (7,9), (9,10), (11,23)],[.rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨10,0,11,0,[23, 0],2⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .add 11 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .reduce 0 ⟨6,10,7,10,[9, 10],2⟩, .add 8 0]⟩
private def row005 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (3,18), (9,19), (18,19)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨2,9,3,9,[18, 19, 9],3⟩, .add 14 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .add 7 0]⟩
private def row006 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (4,18), (10,20), (18,20)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .add 1 0, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .reduce 0 ⟨3,10,4,10,[18, 20, 10],3⟩, .add 14 0, .rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .add 5 0]⟩
private def row007 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (5,19), (11,21), (19,21)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .add 3 0, .rise 4, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .reduce 0 ⟨4,11,5,11,[19, 21, 11],3⟩, .add 14 0, .rise 11, .rise 12, .add 1 0, .add 3 0]⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := [row000, row001, row002, row003, row004, row005, row006, row007]

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row => xs.all (PathProgram.Row.valid))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block001
