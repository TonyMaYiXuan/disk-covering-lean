module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block000

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 84

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block000.signatures,
  .extra PhaseExtra.Block000.signatures,
  .extra PhaseExtra.Block001.signatures,
  .extra PhaseExtra.Wide.Block001.signatures]

private def payload : CompactData.Payload := ⟨2035,
    "2c 7 7 0 7 8 0 7 9 2 3 4 2 4 9 4 5 9 5 6 9 6 7 9 0 0 0 g 4 3 @h,c 1 0 h 7 0 1 2 0 2 9 @1d,6 @q,b 1 h 6 0 1 @n,i 2 h 5 0 3 9 @1x,d 0 1 i @1x,d 2 3 \
      @1a,9 3 i @1a,h 1 4 i @4e,n 1 5 @20,4 9 1 2 3 1 @2q,g 2 i 5 0 8 @e,7 7 8 9 3 9 @k,3 3 i 5 1 2 3 3 4 5 3 @14,a 4 i 4 @b,7 9 9 2 @11,4 5 j 3 0 1 \
      @25,7 0 1 6 j 2 @b,7 0 6 l @5p,4 0 2 3 0 3 9 0 8 @33,d 7 8 @r,3 7 @w,4 @t,7 @2v,5 @w,f 8 l 5 @7w,h 9 @k,3 8 @14,e 0 7 m 1 3 4 @s,3 a o 7 0 6 \
      @3,3 @84,4 2 @67,b 0 1 b o @22,h 0 8 p @1a,o c p @ci,e 0 9 q @5l,6 9 @1d,n d @w,4 @t,a 1 2 @bk,4 @w,b e q @b3,o f @q,3 8 @n,g @5x,5 a r @8t,u g \
      @w,7 @44,o h r 6 @w,4 @8w,g i r 5 @hf,6 1 2 @17,9 j r @di,6 @14,c k r @49,o b t 0 0 1 l u 4 @eu,e c v @h,f d w @h,f e 11 @jm,g @fn,8 m @q,9 \
      @36,4 @n,7 @30,5 f 12 5 @q,3 @4a,e n 13 2 @11,6 0 1 o 14 4 0 7 8 @6t,b p 15 @i3,4 @ao,6 0 1 q 15 @pa,4 16 @ct,f h 17 @49,e 1 r @h,4 @y,c i 1a \
      @aj,f @1a,a @aj,5 s @w,7 @5m,9 @85,6 6 4 @29,7 t @w,g @1v,d 0 1 u 1a @p0,4 @t,6 @4s,6 @q,8 v @q,e @2c,a 2 0 1a @c8,4 @qg,9 @k,5 1 1a @pq,h 2 2 \
      @3g,9 @ce,a @1x,7 @9e,5 j @w,d @64,h 0 k @3m,4 @w,4 @yg,h l @1m,4 @q3,6 @2i,l m @w,d @2i,i n @64,5 @1p,b @2i,9 o @64,3 @we,g p 1a 3 @di,6 @e,5 q \
      1b @2k,5 @8i,a @1u,e 2 3 1b 7 @bw,m 2 4 @q,3 @bq,l 2 5 @q,3 @8a,e @4q,8 r 1b @mz,k 0 s @3p,4 @es,5 @3s,7 @mr,e 0 t @29,4 @t,a 1 @d3,9 0 u @5b,6 \
      @yu,5 @cg,5 @7v,f v @1m,6 @9n,b @q,7 3 0 1c @11q,8 2 6 1d @ie,b @2t,5 @3j,c a 0 2 0 0 2 1 0 3 0 0 3 1 0 6 0 0 6 @6,3 2 0 8 0 0 8 1 0 8 2 3 1 \
      @1q,t @gx,4 @1q,a 5 0 0 5 1 @1n,a 2 @1n,1d @3j,8 3 3 @1n,c @xx,i 3 4 1d 7 @9f,6 @99,g 3 5 1e @99,n 2 7 1e @1f9,a 1 2 @n,9 8 @n,3 @e8,i 3 6 1e 5 \
      @2h,d 9 @k,3 7 1e @1c2,e 3 8 1g @31,g @o3,8 9 1g @vh,8 3 9"⟩

@[no_expose] def decoded : Option (Array Row) := Codec.decodeBlock banks payload

theorem checked : IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : IndexedBlocks.CheckedArrayBlock accept blockSize :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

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

def tickets : List PhaseDirect.Ticket := PhaseDirect.bindAll rows rows_checked

def word007 : List PhaseDirect.Ticket := (tickets.drop 0).take 1
def word016 : List PhaseDirect.Ticket := (tickets.drop 1).take 1
def word017 : List PhaseDirect.Ticket := (tickets.drop 2).take 3
def word018 : List PhaseDirect.Ticket := (tickets.drop 5).take 7
def word019 : List PhaseDirect.Ticket := (tickets.drop 12).take 2
def word021 : List PhaseDirect.Ticket := (tickets.drop 14).take 4
def word022 : List PhaseDirect.Ticket := (tickets.drop 18).take 1
def word024 : List PhaseDirect.Ticket := (tickets.drop 19).take 2
def word025 : List PhaseDirect.Ticket := (tickets.drop 21).take 2
def word026 : List PhaseDirect.Ticket := (tickets.drop 23).take 4
def word027 : List PhaseDirect.Ticket := (tickets.drop 27).take 6
def word029 : List PhaseDirect.Ticket := (tickets.drop 33).take 1
def word030 : List PhaseDirect.Ticket := (tickets.drop 34).take 1
def word031 : List PhaseDirect.Ticket := (tickets.drop 35).take 1
def word032 : List PhaseDirect.Ticket := (tickets.drop 36).take 1
def word037 : List PhaseDirect.Ticket := (tickets.drop 37).take 2
def word038 : List PhaseDirect.Ticket := (tickets.drop 39).take 1
def word039 : List PhaseDirect.Ticket := (tickets.drop 40).take 1
def word040 : List PhaseDirect.Ticket := (tickets.drop 41).take 1
def word041 : List PhaseDirect.Ticket := (tickets.drop 42).take 2
def word042 : List PhaseDirect.Ticket := (tickets.drop 44).take 1
def word043 : List PhaseDirect.Ticket := (tickets.drop 45).take 2
def word046 : List PhaseDirect.Ticket := (tickets.drop 47).take 15
def word047 : List PhaseDirect.Ticket := (tickets.drop 62).take 9
def word048 : List PhaseDirect.Ticket := (tickets.drop 71).take 1
def word049 : List PhaseDirect.Ticket := (tickets.drop 72).take 5
def word050 : List PhaseDirect.Ticket := (tickets.drop 77).take 5
def word052 : List PhaseDirect.Ticket := (tickets.drop 82).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block000
