module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket
meta import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block005

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,16), (3,16), (6,20), (9,20), (11,12), (12,14)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨14,3,0,3,[16, 3],2⟩, .rise 3, .rise 4, .add 1 0, .add 3 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨5,9,6,9,[20, 9],2⟩, .add 8 0, .rise 9, .add 1 0, .rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .reduce 0 ⟨10,14,11,14,[12, 14],2⟩, .add 8 0]⟩
private def row001 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,16), (5,18), (7,9), (11,22), (14,22), (16,18)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .reduce 0 ⟨14,5,0,5,[16, 18, 5],3⟩, .rise 5, .add 1 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨6,9,7,9,[9],1⟩, .add 6 0, .rise 9, .add 1 0, .rise 10, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .reduce 0 ⟨10,14,11,14,[22, 14],2⟩, .add 8 0]⟩
private def row002 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,23), (1,3), (6,19), (12,22), (12,23), (19,22)],[.rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨11,0,12,0,[23, 0],2⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨0,3,1,3,[3],1⟩, .add 6 0, .rise 3, .rise 4, .add 1 0, .add 3 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .reduce 0 ⟨5,11,6,12,[19, 22, 12],3⟩, .add 12 0]⟩
private def row003 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,23), (2,4), (6,19), (12,22), (12,23), (19,22)],[.rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨11,0,12,0,[23, 0],2⟩, .rise 0, .add 1 0, .rise 1, .rise 2, .add 1 0, .rise 3, .add 1 0, .reduce 0 ⟨1,4,2,4,[4],1⟩, .add 6 0, .rise 4, .add 1 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .reduce 0 ⟨5,11,6,12,[19, 22, 12],3⟩, .add 12 0]⟩
private def row004 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,23), (3,5), (6,19), (12,22), (12,23), (19,22)],[.rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨11,0,12,0,[23, 0],2⟩, .rise 0, .rise 1, .add 1 0, .add 3 0, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .reduce 0 ⟨2,5,3,5,[5],1⟩, .add 6 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .reduce 0 ⟨5,11,6,12,[19, 22, 12],3⟩, .add 12 0]⟩
private def row005 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (3,18), (6,18), (7,20), (12,21), (20,21)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .reduce 0 ⟨2,6,3,6,[18, 6],2⟩, .add 8 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨6,12,7,12,[20, 21, 12],3⟩, .add 12 0, .rise 12, .add 1 0]⟩
private def row006 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (3,18), (6,18), (8,20), (13,22), (20,22)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .reduce 0 ⟨2,6,3,6,[18, 6],2⟩, .add 8 0, .rise 6, .add 1 0, .rise 7, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .reduce 0 ⟨7,13,8,13,[20, 22, 13],3⟩, .add 12 0]⟩
private def row007 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (3,18), (8,19), (9,21), (12,21), (18,19)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .reduce 0 ⟨2,8,3,8,[18, 19, 8],3⟩, .add 12 0, .rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨8,12,9,12,[21, 12],2⟩, .add 8 0, .rise 12, .add 1 0]⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := [row000, row001, row002, row003, row004, row005, row006, row007]

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row => xs.all (PathProgram.Row.valid))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block005
