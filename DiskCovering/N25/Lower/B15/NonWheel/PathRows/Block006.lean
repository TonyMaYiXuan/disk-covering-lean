module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket
meta import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block006

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (3,18), (8,20), (10,22), (13,22), (18,20)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .reduce 0 ⟨2,8,3,8,[18, 20, 8],3⟩, .add 12 0, .rise 8, .add 1 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .reduce 0 ⟨9,13,10,13,[22, 13],2⟩, .add 8 0]⟩
private def row001 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (4,18), (9,20), (10,22), (13,22), (18,20)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .add 1 0, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨3,9,4,9,[18, 20, 9],3⟩, .add 12 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .reduce 0 ⟨9,13,10,13,[22, 13],2⟩, .add 8 0]⟩
private def row002 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (0,14), (4,18), (10,21), (10,22), (13,22), (18,21)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .reduce 0 ⟨13,2,14,2,[0, 2],2⟩, .rise 2, .add 1 0, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨3,9,4,10,[18, 21, 10],3⟩, .add 12 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .reduce 0 ⟨9,13,10,13,[22, 13],2⟩, .add 8 0]⟩
private def row003 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,13), (1,16), (6,18), (7,20), (12,22), (16,18), (20,22)],[.rise 12, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨12,0,13,0,[0],1⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .reduce 0 ⟨0,6,1,6,[16, 18, 6],3⟩, .add 12 0, .rise 6, .rise 7, .add 1 0, .rise 8, .add 1 0, .rise 9, .add 1 0, .rise 10, .add 1 0, .rise 11, .add 1 0, .reduce 0 ⟨6,12,7,12,[20, 22, 12],3⟩, .add 12 0]⟩
private def row004 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,15), (1,17), (4,17), (6,8), (8,9), (10,21), (15,21)],[.rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨9,0,10,0,[21, 15, 0],3⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .rise 3, .add 1 0, .reduce 0 ⟨0,4,1,4,[17, 4],2⟩, .add 8 0, .rise 4, .add 1 0, .rise 5, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨5,9,6,9,[8, 9],2⟩, .add 8 0]⟩
private def row005 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,23), (1,3), (4,18), (10,21), (10,22), (18,21), (22,23)],[.rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .rise 12, .add 1 0, .rise 13, .add 1 0, .rise 14, .add 1 0, .reduce 0 ⟨9,0,10,0,[22, 23, 0],3⟩, .rise 0, .rise 1, .add 1 0, .rise 2, .add 1 0, .reduce 0 ⟨0,3,1,3,[3],1⟩, .add 6 0, .rise 3, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨3,9,4,10,[18, 21, 10],3⟩, .add 12 0]⟩
private def row006 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(0,2), (3,17), (3,18), (7,20), (8,20), (12,22), (12,23), (17,23), (18,20), (20,22)],[.rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .reduce 0 ⟨14,2,0,2,[2],1⟩, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .reduce 0 ⟨2,8,3,8,[18, 20, 8],3⟩, .add 12 0, .rise 8, .rise 9, .add 1 0, .rise 10, .add 1 0, .add 5 0, .rise 11, .rise 12, .add 1 0, .rise 13, .add 1 0, .add 25 23, .add 1 0, .reduce 0 ⟨11,3,12,3,[23, 17, 3],3⟩, .add 25 23, .add 0 22, .add 2 0, .add 22 20, .add 0 17, .add 0 17, .add 0 16, .add 0 14, .reduce 0 ⟨6,12,7,12,[20, 22, 12],3⟩, .add 6 0, .add 18 0, .add 17 15, .add 1 0]⟩
private def row007 : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := ⟨[(3,16), (3,17), (4,6), (8,20), (9,20), (13,22), (13,23), (16,23), (17,20), (20,22)],[.rise 13, .rise 14, .rise 0, .add 1 0, .rise 1, .add 1 0, .add 5 0, .rise 2, .rise 3, .add 1 0, .rise 4, .add 1 0, .rise 5, .add 1 0, .rise 6, .add 1 0, .rise 7, .add 1 0, .rise 8, .add 1 0, .reduce 0 ⟨2,9,3,9,[17, 20, 9],3⟩, .add 14 0, .rise 9, .rise 10, .add 1 0, .rise 11, .add 1 0, .add 5 0, .rise 12, .add 0 28, .add 24 22, .add 1 0, .reduce 0 ⟨12,3,13,3,[23, 16, 3],3⟩, .add 24 22, .add 0 21, .reduce 0 ⟨3,6,4,6,[6],1⟩, .add 3 0, .add 0 22, .add 21 19, .add 0 16, .add 0 16, .add 0 15, .add 0 13, .reduce 0 ⟨7,13,8,13,[20, 22, 13],3⟩, .add 6 0, .add 17 0]⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row := [row000, row001, row002, row003, row004, row005, row006, row007]

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row => xs.all (PathProgram.Row.valid))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block006
