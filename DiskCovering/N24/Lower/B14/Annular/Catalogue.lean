module

public import DiskCovering.N24.Lower.B14.AnnularPacket
meta import DiskCovering.N24.Lower.B14.AnnularPacket

@[expose] public section

namespace DiskCovering.N24.B14.Annular.Block000
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 1ack 0 0 8 1ack 3 0 8 1ack 5 0 8 1ack 7 0 8 1ack 9 0 8 1ack b 0 8 1ack d 0 8 1ack e 0 8 10v8 0 1 8 10v8 3 1 8 10v8 5 1 8 10v8 7 1 8 10v8 9 1 8 10v8 b 1 8 10v8 c 1 8 10v8 e 1 8 yhw 0 2 8 yhw 3 2 8 yhw 5 2 8 yhw 7 2 8 yhw 9 2 8 yhw a 2 8 yhw c 2 8 yhw e 2 8 xwk 0 3 8 xwk 3 3 8 xwk 5 3 8 xwk 7 3 8 xwk 8 3 8 xwk a 3 8 xwk c 3 8 xwk e 3"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block000

namespace DiskCovering.N24.B14.Annular.Block001
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 xr8 0 4 8 xr8 3 4 8 xr8 5 4 8 xr8 6 4 8 xr8 8 4 8 xr8 a 4 8 xr8 c 4 8 xr8 e 4 8 xpw 0 5 8 xpw 3 5 8 xpw 4 5 8 xpw 6 5 8 xpw 8 5 8 xpw a 5 8 xpw c 5 8 xpw e 5 8 1ac8 0 6 8 1ac8 2 6 8 1ac8 5 6 8 1ac8 7 6 8 1ac8 9 6 8 1ac8 b 6 8 1ac8 d 6 8 1ac8 e 6 8 10uw 0 7 8 10uw 2 7 8 10uw 5 7 8 10uw 7 7 8 10uw 9 7 8 10uw b 7 8 10uw c 7 8 10uw e 7"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block001

namespace DiskCovering.N24.B14.Annular.Block002
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 yhk 0 8 8 yhk 2 8 8 yhk 5 8 8 yhk 7 8 8 yhk 9 8 8 yhk a 8 8 yhk c 8 8 yhk e 8 8 xw8 0 9 8 xw8 2 9 8 xw8 5 9 8 xw8 7 9 8 xw8 8 9 8 xw8 a 9 8 xw8 c 9 8 xw8 e 9 8 xqw 0 a 8 xqw 2 a 8 xqw 5 a 8 xqw 6 a 8 xqw 8 a 8 xqw a a 8 xqw c a 8 xqw e a 8 1aaw 0 b 8 1aaw 2 b 8 1aaw 4 b 8 1aaw 7 b 8 1aaw 9 b 8 1aaw b b 8 1aaw d b 8 1aaw e b"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block002

namespace DiskCovering.N24.B14.Annular.Block003
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 10tk 0 c 8 10tk 2 c 8 10tk 4 c 8 10tk 7 c 8 10tk 9 c 8 10tk b c 8 10tk c c 8 10tk e c 8 yg8 0 d 8 yg8 2 d 8 yg8 4 d 8 yg8 7 d 8 yg8 9 d 8 yg8 a d 8 yg8 c d 8 yg8 e d 8 xuw 0 e 8 xuw 2 e 8 xuw 4 e 8 xuw 7 e 8 xuw 8 e 8 xuw a e 8 xuw c e 8 xuw e e 8 1a5k 0 f 8 1a5k 2 f 8 1a5k 4 f 8 1a5k 6 f 8 1a5k 9 f 8 1a5k b f 8 1a5k d f 8 1a5k e f"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block003

namespace DiskCovering.N24.B14.Annular.Block004
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 10o8 0 g 8 10o8 2 g 8 10o8 4 g 8 10o8 6 g 8 10o8 9 g 8 10o8 b g 8 10o8 c g 8 10o8 e g 8 yaw 0 h 8 yaw 2 h 8 yaw 4 h 8 yaw 6 h 8 yaw 9 h 8 yaw a h 8 yaw c h 8 yaw e h 8 19k8 0 i 8 19k8 2 i 8 19k8 4 i 8 19k8 6 i 8 19k8 8 i 8 19k8 b i 8 19k8 d i 8 19k8 e i 8 102w 0 j 8 102w 2 j 8 102w 4 j 8 102w 6 j 8 102w 8 j 8 102w b j 8 102w c j 8 102w e j"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block004

namespace DiskCovering.N24.B14.Annular.Block005
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 176w 0 k 8 176w 2 k 8 176w 4 k 8 176w 6 k 8 176w 8 k 8 176w a k 8 176w d k 8 176w e k 8 xpk 0 7q 8 xpk 2 7q 8 xpk 4 7q 8 xpk 6 7q 8 xpk 8 7r 8 xpk a 7r 8 xpk c 7r 8 xpk e 7r 8 1aak 0 l 8 1aak 2 l 8 1aak 3 l 8 1aak 7 l 8 1aak 9 l 8 1aak b l 8 1aak d l 8 1aak e l 8 1a58 0 m 8 1a58 2 m 8 1a58 3 m 8 1a58 6 m 8 1a58 9 m 8 1a58 b m 8 1a58 d m 8 1a58 e m"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block005

namespace DiskCovering.N24.B14.Annular.Block006
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 19jw 0 n 8 19jw 2 n 8 19jw 3 n 8 19jw 6 n 8 19jw 8 n 8 19jw b n 8 19jw d n 8 19jw e n 8 176k 0 o 8 176k 2 o 8 176k 3 o 8 176k 6 o 8 176k 8 o 8 176k a o 8 176k d o 8 176k e o 8 1a3w 0 p 8 1a3w 2 p 8 1a3w 3 p 8 1a3w 5 p 8 1a3w 9 p 8 1a3w b p 8 1a3w d p 8 1a3w e p 8 19ik 0 q 8 19ik 2 q 8 19ik 3 q 8 19ik 5 q 8 19ik 8 q 8 19ik b q 8 19ik d q 8 19ik e q"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block006

namespace DiskCovering.N24.B14.Annular.Block007
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 1ac5 0 r 8 1ac5 5 r 8 1ac5 7 r 8 1ac5 9 r 8 1ac5 b r 8 1ac5 d r 8 1ac5 e r 8 10ut 0 s 8 10ut 5 s 8 10ut 7 s 8 10ut 9 s 8 10ut b s 8 10ut c s 8 10ut e s 8 yhh 0 t 8 yhh 5 t 8 yhh 7 t 8 yhh 9 t 8 yhh a t 8 yhh c t 8 yhh e t 8 1aat 0 u 8 1aat 4 u 8 1aat 7 u 8 1aat 9 u 8 1aat b u 8 1aat d u 8 1aat e u 8 10th 0 v 8 10th 4 v 8 10th 7 v 8 10th 9 v"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block007

namespace DiskCovering.N24.B14.Annular.Block008
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 10th b v 8 10th c v 8 10th e v 8 yg5 0 w 8 yg5 4 w 8 yg5 7 w 8 yg5 9 w 8 yg5 a w 8 yg5 c w 8 yg5 e w 8 xut 0 x 8 xut 4 x 8 xut 7 x 8 xut 8 x 8 xut a x 8 xut c x 8 xut e x 8 1a5h 0 y 8 1a5h 4 y 8 1a5h 6 y 8 1a5h 9 y 8 1a5h b y 8 1a5h d y 8 1a5h e y 8 10o5 0 z 8 10o5 4 z 8 10o5 6 z 8 10o5 9 z 8 10o5 b z 8 10o5 c z 8 10o5 e z 8 yat 0 10"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block008

namespace DiskCovering.N24.B14.Annular.Block009
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 yat 4 10 8 yat 6 10 8 yat 9 10 8 yat a 10 8 yat c 10 8 yat e 10 8 19k5 0 11 8 19k5 4 11 8 19k5 6 11 8 19k5 8 11 8 19k5 b 11 8 19k5 d 11 8 19k5 e 11 8 102t 0 12 8 102t 4 12 8 102t 6 12 8 102t 8 12 8 102t b 12 8 102t c 12 8 102t e 12 8 176t 0 13 8 176t 4 13 8 176t 6 13 8 176t 8 13 8 176t a 13 8 176t d 13 8 176t e 13 8 xph 4 7s 8 xph 6 7t 8 xph 8 7v 8 xph a 7w 8 xph c 7x"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block009

namespace DiskCovering.N24.B14.Annular.Block010
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 xph e 7u 8 1a55 0 14 8 1a55 3 14 8 1a55 6 14 8 1a55 9 14 8 1a55 b 14 8 1a55 d 14 8 1a55 e 14 8 10nt 0 15 8 10nt 3 15 8 10nt 6 15 8 10nt 9 15 8 10nt b 15 8 10nt c 15 8 10nt e 15 8 19jt 0 7y 8 19jt 3 7y 8 19jt 6 7y 8 19jt 8 7z 8 19jt b 7z 8 19jt d 7z 8 19jt e 7z 8 102h 0 80 8 102h 3 80 8 102h 6 80 8 102h 8 81 8 102h b 81 8 102h c 81 8 102h e 81 8 xp5 3 82 8 xp5 6 83 8 xp5 8 85"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block010

namespace DiskCovering.N24.B14.Annular.Block011
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 8 xp5 a 86 8 xp5 c 87 8 xp5 e 84 8 xnt 3 88 8 xnt 5 89 8 xnt 8 8b 8 xnt a 8c 8 xnt c 8d 8 xnt e 8a 8 xih 3 8e 8 xih 5 8f 8 xih 7 8h 8 xih a 8i 8 xih c 8j 8 xih e 8g 9 55fk 0 18 9 55fk 2 18 9 55fk 3 18 9 55fk 5 18 9 55fk 7 18 9 55fk 9 18 9 55fk b 18 9 55fk d 18 9 55fk e 18 9 55e8 0 19 9 55e8 3 19 9 55e8 5 19 9 55e8 7 19 9 55e8 9 19 9 55e8 b 19 9 55e8 d 19 9 55e8 e 19"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block011

namespace DiskCovering.N24.B14.Annular.Block012
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 43gw 0 1a 9 43gw 3 1a 9 43gw 5 1a 9 43gw 7 1a 9 43gw 9 1a 9 43gw b 1a 9 43gw c 1a 9 43gw e 1a 9 3tzk 0 1b 9 3tzk 3 1b 9 3tzk 5 1b 9 3tzk 7 1b 9 3tzk 9 1b 9 3tzk a 1b 9 3tzk c 1b 9 3tzk e 1b 9 3rm8 0 1c 9 3rm8 3 1c 9 3rm8 5 1c 9 3rm8 7 1c 9 3rm8 8 1c 9 3rm8 a 1c 9 3rm8 c 1c 9 3rm8 e 1c 9 3r0w 0 1d 9 3r0w 3 1d 9 3r0w 5 1d 9 3r0w 6 1d 9 3r0w 8 1d 9 3r0w a 1d 9 3r0w c 1d 9 3r0w e 1d"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block012

namespace DiskCovering.N24.B14.Annular.Block013
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3qvk 0 1e 9 3qvk 3 1e 9 3qvk 4 1e 9 3qvk 6 1e 9 3qvk 8 1e 9 3qvk a 1e 9 3qvk c 1e 9 3qvk e 1e 9 55cw 0 1f 9 55cw 2 1f 9 55cw 5 1f 9 55cw 7 1f 9 55cw 9 1f 9 55cw b 1f 9 55cw d 1f 9 55cw e 1f 9 43fk 0 1g 9 43fk 2 1g 9 43fk 5 1g 9 43fk 7 1g 9 43fk 9 1g 9 43fk b 1g 9 43fk c 1g 9 43fk e 1g 9 3ty8 0 1h 9 3ty8 2 1h 9 3ty8 5 1h 9 3ty8 7 1h 9 3ty8 9 1h 9 3ty8 a 1h 9 3ty8 c 1h 9 3ty8 e 1h"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block013

namespace DiskCovering.N24.B14.Annular.Block014
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3rkw 0 1i 9 3rkw 2 1i 9 3rkw 5 1i 9 3rkw 7 1i 9 3rkw 8 1i 9 3rkw a 1i 9 3rkw c 1i 9 3rkw e 1i 9 3qzk 0 1j 9 3qzk 2 1j 9 3qzk 5 1j 9 3qzk 6 1j 9 3qzk 8 1j 9 3qzk a 1j 9 3qzk c 1j 9 3qzk e 1j 9 557k 0 1k 9 557k 2 1k 9 557k 4 1k 9 557k 7 1k 9 557k 9 1k 9 557k b 1k 9 557k d 1k 9 557k e 1k 9 43a8 0 1l 9 43a8 2 1l 9 43a8 4 1l 9 43a8 7 1l 9 43a8 9 1l 9 43a8 b 1l 9 43a8 c 1l 9 43a8 e 1l"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block014

namespace DiskCovering.N24.B14.Annular.Block015
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3tsw 0 1m 9 3tsw 2 1m 9 3tsw 4 1m 9 3tsw 7 1m 9 3tsw 9 1m 9 3tsw a 1m 9 3tsw c 1m 9 3tsw e 1m 9 3rfk 0 1n 9 3rfk 2 1n 9 3rfk 4 1n 9 3rfk 7 1n 9 3rfk 8 1n 9 3rfk a 1n 9 3rfk c 1n 9 3rfk e 1n 9 54m8 0 1o 9 54m8 2 1o 9 54m8 4 1o 9 54m8 6 1o 9 54m8 9 1o 9 54m8 b 1o 9 54m8 d 1o 9 54m8 e 1o 9 42ow 0 1p 9 42ow 2 1p 9 42ow 4 1p 9 42ow 6 1p 9 42ow 9 1p 9 42ow b 1p 9 42ow c 1p 9 42ow e 1p"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block015

namespace DiskCovering.N24.B14.Annular.Block016
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3t7k 0 1q 9 3t7k 2 1q 9 3t7k 4 1q 9 3t7k 6 1q 9 3t7k 9 1q 9 3t7k a 1q 9 3t7k c 1q 9 3t7k e 1q 9 528w 0 1r 9 528w 2 1r 9 528w 4 1r 9 528w 6 1r 9 528w 8 1r 9 528w b 1r 9 528w d 1r 9 528w e 1r 9 40bk 0 1s 9 40bk 2 1s 9 40bk 4 1s 9 40bk 6 1s 9 40bk 8 1s 9 40bk b 1s 9 40bk c 1s 9 40bk e 1s 9 4srk 0 1t 9 4srk 2 1t 9 4srk 4 1t 9 4srk 6 1t 9 4srk 8 1t 9 4srk a 1t 9 4srk d 1t 9 4srk e 1t"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block016

namespace DiskCovering.N24.B14.Annular.Block017
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3qu8 0 1u 9 3qu8 2 1u 9 3qu8 4 1u 9 3qu8 6 1u 9 3qu8 8 1u 9 3qu8 a 1u 9 3qu8 c 1u 9 3qu8 e 1u 9 4ja8 0 1v 9 4ja8 2 1v 9 4ja8 4 1v 9 4ja8 6 1v 9 4ja8 8 1v 9 4ja8 a 1v 9 4ja8 b 1v 9 4ja8 d 1v 9 4ja8 e 1v 9 3xy8 0 1w 9 3xy8 2 1w 9 3xy8 4 1w 9 3xy8 6 1w 9 3xy8 8 1w 9 3xy8 9 1w 9 3xy8 b 1w 9 3xy8 c 1w 9 3xy8 e 1w 9 3sm8 0 1x 9 3sm8 2 1x 9 3sm8 4 1x 9 3sm8 6 1x 9 3sm8 7 1x 9 3sm8 9 1x"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block017

namespace DiskCovering.N24.B14.Annular.Block018
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3sm8 a 1x 9 3sm8 c 1x 9 3sm8 e 1x 9 55bk 0 1y 9 55bk 2 1y 9 55bk 3 1y 9 55bk 5 1y 9 55bk 7 1y 9 55bk 9 1y 9 55bk b 1y 9 55bk d 1y 9 55bk e 1y 9 5568 0 1z 9 5568 2 1z 9 5568 3 1z 9 5568 7 1z 9 5568 9 1z 9 5568 b 1z 9 5568 d 1z 9 5568 e 1z 9 54kw 0 20 9 54kw 2 20 9 54kw 3 20 9 54kw 6 20 9 54kw 9 20 9 54kw b 20 9 54kw d 20 9 54kw e 20 9 527k 0 21 9 527k 2 21 9 527k 3 21 9 527k 6 21"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block018

namespace DiskCovering.N24.B14.Annular.Block019
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 527k 8 21 9 527k b 21 9 527k d 21 9 527k e 21 9 4sq8 0 22 9 4sq8 2 22 9 4sq8 3 22 9 4sq8 6 22 9 4sq8 8 22 9 4sq8 a 22 9 4sq8 d 22 9 4sq8 e 22 9 550w 0 23 9 550w 2 23 9 550w 3 23 9 550w 5 23 9 550w 7 23 9 550w 9 23 9 550w b 23 9 550w d 23 9 550w e 23 9 54fk 0 24 9 54fk 2 24 9 54fk 3 24 9 54fk 5 24 9 54fk 9 24 9 54fk b 24 9 54fk d 24 9 54fk e 24 9 5228 0 25 9 5228 2 25 9 5228 3 25"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block019

namespace DiskCovering.N24.B14.Annular.Block020
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 5228 5 25 9 5228 8 25 9 5228 b 25 9 5228 d 25 9 5228 e 25 9 53u8 0 26 9 53u8 2 26 9 53u8 3 26 9 53u8 5 26 9 53u8 7 26 9 53u8 9 26 9 53u8 b 26 9 53u8 d 26 9 53u8 e 26 9 55dw 0 27 9 55dw 3 27 9 55dw 5 27 9 55dw 7 27 9 55dw 9 27 9 55dw b 27 9 55dw d 27 9 55dw e 27 9 43gk 0 28 9 43gk 3 28 9 43gk 5 28 9 43gk 7 28 9 43gk 9 28 9 43gk b 28 9 43gk c 28 9 43gk e 28 9 3tz8 0 29 9 3tz8 3 29"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block020

namespace DiskCovering.N24.B14.Annular.Block021
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3tz8 5 29 9 3tz8 7 29 9 3tz8 9 29 9 3tz8 a 29 9 3tz8 c 29 9 3tz8 e 29 9 55ck 0 2a 9 55ck 5 2a 9 55ck 7 2a 9 55ck 9 2a 9 55ck b 2a 9 55ck d 2a 9 55ck e 2a 9 43f8 0 2b 9 43f8 5 2b 9 43f8 7 2b 9 43f8 9 2b 9 43f8 b 2b 9 43f8 c 2b 9 43f8 e 2b 9 3txw 0 2c 9 3txw 5 2c 9 3txw 7 2c 9 3txw 9 2c 9 3txw a 2c 9 3txw c 2c 9 3txw e 2c 9 3rkk 0 2d 9 3rkk 5 2d 9 3rkk 7 2d 9 3rkk 8 2d 9 3rkk a 2d"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block021

namespace DiskCovering.N24.B14.Annular.Block022
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3rkk c 2d 9 3rkk e 2d 9 3qz8 0 2e 9 3qz8 5 2e 9 3qz8 6 2e 9 3qz8 8 2e 9 3qz8 a 2e 9 3qz8 c 2e 9 3qz8 e 2e 9 5578 0 2f 9 5578 4 2f 9 5578 7 2f 9 5578 9 2f 9 5578 b 2f 9 5578 d 2f 9 5578 e 2f 9 439w 0 2g 9 439w 4 2g 9 439w 7 2g 9 439w 9 2g 9 439w b 2g 9 439w c 2g 9 439w e 2g 9 3tsk 0 2h 9 3tsk 4 2h 9 3tsk 7 2h 9 3tsk 9 2h 9 3tsk a 2h 9 3tsk c 2h 9 3tsk e 2h 9 3rf8 0 2i 9 3rf8 4 2i"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block022

namespace DiskCovering.N24.B14.Annular.Block023
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3rf8 7 2i 9 3rf8 8 2i 9 3rf8 a 2i 9 3rf8 c 2i 9 3rf8 e 2i 9 54lw 0 2j 9 54lw 4 2j 9 54lw 6 2j 9 54lw 9 2j 9 54lw b 2j 9 54lw d 2j 9 54lw e 2j 9 42ok 0 2k 9 42ok 4 2k 9 42ok 6 2k 9 42ok 9 2k 9 42ok b 2k 9 42ok c 2k 9 42ok e 2k 9 3t78 0 2l 9 3t78 4 2l 9 3t78 6 2l 9 3t78 9 2l 9 3t78 a 2l 9 3t78 c 2l 9 3t78 e 2l 9 528k 0 2m 9 528k 4 2m 9 528k 6 2m 9 528k 8 2m 9 528k b 2m 9 528k d 2m"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block023

namespace DiskCovering.N24.B14.Annular.Block024
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 528k e 2m 9 40b8 0 2n 9 40b8 4 2n 9 40b8 6 2n 9 40b8 8 2n 9 40b8 b 2n 9 40b8 c 2n 9 40b8 e 2n 9 4sr8 0 2o 9 4sr8 4 2o 9 4sr8 6 2o 9 4sr8 8 2o 9 4sr8 a 2o 9 4sr8 d 2o 9 4sr8 e 2o 9 3qtw 0 8k 9 3qtw 4 8k 9 3qtw 6 8k 9 3qtw 8 8l 9 3qtw a 8l 9 3qtw c 8l 9 3qtw e 8l 9 2owk 0 2p 9 2owk 4 2p 9 2owk 6 2p 9 2owk 8 2p 9 2owk a 2p 9 2owk c 2p 9 2owk d 2p 9 4j9w 0 2q 9 4j9w 4 2q 9 4j9w 6 2q"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block024

namespace DiskCovering.N24.B14.Annular.Block025
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4j9w 8 2q 9 4j9w a 2q 9 4j9w b 2q 9 4j9w d 2q 9 4j9w e 2q 9 3hck 0 2r 9 3hck 4 2r 9 3hck 6 2r 9 3hck 8 2r 9 3hck a 2r 9 3hck b 2r 9 3hck e 2r 9 2ff8 0 2s 9 2ff8 4 2s 9 2ff8 6 2s 9 2ff8 8 2s 9 2ff8 a 2s 9 2ff8 b 2s 9 2ff8 d 2s 9 3xxw 0 2t 9 3xxw 4 2t 9 3xxw 6 2t 9 3xxw 8 2t 9 3xxw 9 2t 9 3xxw b 2t 9 3xxw c 2t 9 3xxw e 2t 9 3ogk 0 2u 9 3ogk 4 2u 9 3ogk 6 2u 9 3ogk 8 2u 9 3ogk 9 2u"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block025

namespace DiskCovering.N24.B14.Annular.Block026
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3ogk c 2u 9 3ogk e 2u 9 3ez8 0 2v 9 3ez8 4 2v 9 3ez8 6 2v 9 3ez8 8 2v 9 3ez8 9 2v 9 3ez8 b 2v 9 3ez8 e 2v 9 2d1w 0 2w 9 2d1w 4 2w 9 2d1w 6 2w 9 2d1w 8 2w 9 2d1w 9 2w 9 2d1w b 2w 9 2d1w d 2w 9 3slw 0 2x 9 3slw 4 2x 9 3slw 6 2x 9 3slw 7 2x 9 3slw 9 2x 9 3slw a 2x 9 3slw c 2x 9 3slw e 2x 9 3q8k 0 2y 9 3q8k 4 2y 9 3q8k 6 2y 9 3q8k 7 2y 9 3q8k a 2y 9 3q8k c 2y 9 3q8k e 2y 9 3nv8 0 2z"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block026

namespace DiskCovering.N24.B14.Annular.Block027
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3nv8 4 2z 9 3nv8 6 2z 9 3nv8 7 2z 9 3nv8 9 2z 9 3nv8 c 2z 9 3nv8 e 2z 9 3edw 0 30 9 3edw 4 30 9 3edw 6 30 9 3edw 7 30 9 3edw 9 30 9 3edw b 30 9 3edw e 30 9 2cgk 0 31 9 2cgk 4 31 9 2cgk 6 31 9 2cgk 7 31 9 2cgk 9 31 9 2cgk b 31 9 2cgk d 31 9 3r9w 0 32 9 3r9w 4 32 9 3r9w 5 32 9 3r9w 7 32 9 3r9w 8 32 9 3r9w a 32 9 3r9w c 32 9 3r9w e 32 9 3qok 0 33 9 3qok 4 33 9 3qok 5 33 9 3qok 8 33"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block027

namespace DiskCovering.N24.B14.Annular.Block028
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3qok a 33 9 3qok c 33 9 3qok e 33 9 3q38 0 34 9 3q38 4 34 9 3q38 5 34 9 3q38 7 34 9 3q38 a 34 9 3q38 c 34 9 3q38 e 34 9 3npw 0 35 9 3npw 4 35 9 3npw 5 35 9 3npw 7 35 9 3npw 9 35 9 3npw c 35 9 3npw e 35 9 3e8k 0 36 9 3e8k 4 36 9 3e8k 5 36 9 3e8k 7 36 9 3e8k 9 36 9 3e8k b 36 9 3e8k e 36 9 2cb8 0 37 9 2cb8 4 37 9 2cb8 5 37 9 2cb8 7 37 9 2cb8 9 37 9 2cb8 b 37 9 2cb8 d 37 9 55b8 0 38"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block028

namespace DiskCovering.N24.B14.Annular.Block029
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 55b8 3 38 9 55b8 5 38 9 55b8 7 38 9 55b8 9 38 9 55b8 b 38 9 55b8 d 38 9 55b8 e 38 9 43dw 0 39 9 43dw 3 39 9 43dw 5 39 9 43dw 7 39 9 43dw 9 39 9 43dw b 39 9 43dw c 39 9 43dw e 39 9 3twk 0 3a 9 3twk 3 3a 9 3twk 5 3a 9 3twk 7 3a 9 3twk 9 3a 9 3twk a 3a 9 3twk c 3a 9 3twk e 3a 9 3rj8 0 3b 9 3rj8 3 3b 9 3rj8 5 3b 9 3rj8 7 3b 9 3rj8 8 3b 9 3rj8 a 3b 9 3rj8 c 3b 9 3rj8 e 3b 9 3qxw 0 3c"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block029

namespace DiskCovering.N24.B14.Annular.Block030
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3qxw 3 3c 9 3qxw 5 3c 9 3qxw 6 3c 9 3qxw 8 3c 9 3qxw a 3c 9 3qxw c 3c 9 3qxw e 3c 9 555w 0 3d 9 555w 3 3d 9 555w 7 3d 9 555w 9 3d 9 555w b 3d 9 555w d 3d 9 555w e 3d 9 438k 0 3e 9 438k 3 3e 9 438k 7 3e 9 438k 9 3e 9 438k b 3e 9 438k c 3e 9 438k e 3e 9 3tr8 0 3f 9 3tr8 3 3f 9 3tr8 7 3f 9 3tr8 9 3f 9 3tr8 a 3f 9 3tr8 c 3f 9 3tr8 e 3f 9 3rdw 0 3g 9 3rdw 3 3g 9 3rdw 7 3g 9 3rdw 8 3g"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block030

namespace DiskCovering.N24.B14.Annular.Block031
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3rdw a 3g 9 3rdw c 3g 9 3rdw e 3g 9 54kk 0 3h 9 54kk 3 3h 9 54kk 6 3h 9 54kk 9 3h 9 54kk b 3h 9 54kk d 3h 9 54kk e 3h 9 42n8 0 3i 9 42n8 3 3i 9 42n8 6 3i 9 42n8 9 3i 9 42n8 b 3i 9 42n8 c 3i 9 42n8 e 3i 9 3t5w 0 3j 9 3t5w 3 3j 9 3t5w 6 3j 9 3t5w 9 3j 9 3t5w a 3j 9 3t5w c 3j 9 3t5w e 3j 9 5278 0 8m 9 5278 3 8m 9 5278 6 8m 9 5278 8 8n 9 5278 b 8n 9 5278 d 8n 9 5278 e 8n 9 409w 0 3k"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block031

namespace DiskCovering.N24.B14.Annular.Block032
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 409w 3 3k 9 409w 6 3k 9 409w 8 3k 9 409w b 3k 9 409w c 3k 9 409w e 3k 9 4spw 0 8o 9 4spw 3 8o 9 4spw 6 8o 9 4spw 8 8p 9 4spw a 8p 9 4spw d 8p 9 4spw e 8p 9 3qsk 3 8q 9 3qsk 6 8r 9 3qsk 8 8t 9 3qsk a 8u 9 3qsk c 8v 9 3qsk e 8s 9 2ov8 0 3l 9 2ov8 3 3l 9 2ov8 6 3l 9 2ov8 8 3l 9 2ov8 a 3l 9 2ov8 c 3l 9 2ov8 d 3l 9 4j8k 0 3m 9 4j8k 3 3m 9 4j8k 6 3m 9 4j8k 8 3m 9 4j8k a 3m 9 4j8k b 3m"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block032

namespace DiskCovering.N24.B14.Annular.Block033
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4j8k d 3m 9 4j8k e 3m 9 3hb8 0 3n 9 3hb8 3 3n 9 3hb8 6 3n 9 3hb8 8 3n 9 3hb8 a 3n 9 3hb8 b 3n 9 3hb8 e 3n 9 2fdw 0 3o 9 2fdw 3 3o 9 2fdw 6 3o 9 2fdw 8 3o 9 2fdw a 3o 9 2fdw b 3o 9 2fdw d 3o 9 3xwk 0 3p 9 3xwk 3 3p 9 3xwk 6 3p 9 3xwk 8 3p 9 3xwk 9 3p 9 3xwk b 3p 9 3xwk c 3p 9 3xwk e 3p 9 3of8 0 3q 9 3of8 3 3q 9 3of8 6 3q 9 3of8 8 3q 9 3of8 9 3q 9 3of8 c 3q 9 3of8 e 3q 9 3exw 0 3r"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block033

namespace DiskCovering.N24.B14.Annular.Block034
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3exw 3 3r 9 3exw 6 3r 9 3exw 8 3r 9 3exw 9 3r 9 3exw b 3r 9 3exw e 3r 9 2d0k 0 3s 9 2d0k 3 3s 9 2d0k 6 3s 9 2d0k 8 3s 9 2d0k 9 3s 9 2d0k b 3s 9 2d0k d 3s 9 3skk 0 3t 9 3skk 3 3t 9 3skk 6 3t 9 3skk 7 3t 9 3skk 9 3t 9 3skk a 3t 9 3skk c 3t 9 3skk e 3t 9 3q78 0 8w 9 3q78 3 8w 9 3q78 6 8w 9 3q78 7 8x 9 3q78 a 8x 9 3q78 c 8x 9 3q78 e 8x 9 3ntw 0 3u 9 3ntw 3 3u 9 3ntw 6 3u 9 3ntw 7 3u"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block034

namespace DiskCovering.N24.B14.Annular.Block035
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3ntw 9 3u 9 3ntw c 3u 9 3ntw e 3u 9 3eck 0 3v 9 3eck 3 3v 9 3eck 6 3v 9 3eck 7 3v 9 3eck 9 3v 9 3eck b 3v 9 3eck e 3v 9 2cf8 0 3w 9 2cf8 3 3w 9 2cf8 6 3w 9 2cf8 7 3w 9 2cf8 9 3w 9 2cf8 b 3w 9 2cf8 d 3w 9 550k 0 3x 9 550k 3 3x 9 550k 5 3x 9 550k 7 3x 9 550k 9 3x 9 550k b 3x 9 550k d 3x 9 550k e 3x 9 4338 0 3y 9 4338 3 3y 9 4338 5 3y 9 4338 7 3y 9 4338 9 3y 9 4338 b 3y 9 4338 c 3y"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block035

namespace DiskCovering.N24.B14.Annular.Block036
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4338 e 3y 9 3tlw 0 3z 9 3tlw 3 3z 9 3tlw 5 3z 9 3tlw 7 3z 9 3tlw 9 3z 9 3tlw a 3z 9 3tlw c 3z 9 3tlw e 3z 9 3r8k 0 40 9 3r8k 3 40 9 3r8k 5 40 9 3r8k 7 40 9 3r8k 8 40 9 3r8k a 40 9 3r8k c 40 9 3r8k e 40 9 54f8 0 41 9 54f8 3 41 9 54f8 5 41 9 54f8 9 41 9 54f8 b 41 9 54f8 d 41 9 54f8 e 41 9 42hw 0 42 9 42hw 3 42 9 42hw 5 42 9 42hw 9 42 9 42hw b 42 9 42hw c 42 9 42hw e 42 9 3t0k 0 43"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block036

namespace DiskCovering.N24.B14.Annular.Block037
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3t0k 3 43 9 3t0k 5 43 9 3t0k 9 43 9 3t0k a 43 9 3t0k c 43 9 3t0k e 43 9 521w 0 8y 9 521w 3 8y 9 521w 5 8y 9 521w 8 8z 9 521w b 8z 9 521w d 8z 9 521w e 8z 9 404k 0 90 9 404k 3 90 9 404k 5 90 9 404k 8 91 9 404k b 91 9 404k c 91 9 404k e 91 9 3qn8 3 92 9 3qn8 5 93 9 3qn8 8 95 9 3qn8 a 96 9 3qn8 c 97 9 3qn8 e 94 9 2opw 0 45 9 2opw 3 45 9 2opw 5 45 9 2opw 8 45 9 2opw a 45 9 2opw c 45"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block037

namespace DiskCovering.N24.B14.Annular.Block038
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 2opw d 45 9 4j38 0 46 9 4j38 3 46 9 4j38 5 46 9 4j38 8 46 9 4j38 a 46 9 4j38 b 46 9 4j38 d 46 9 4j38 e 46 9 3h5w 0 47 9 3h5w 3 47 9 3h5w 5 47 9 3h5w 8 47 9 3h5w a 47 9 3h5w b 47 9 3h5w e 47 9 2f8k 0 48 9 2f8k 3 48 9 2f8k 5 48 9 2f8k 8 48 9 2f8k a 48 9 2f8k b 48 9 2f8k d 48 9 3xr8 0 49 9 3xr8 3 49 9 3xr8 5 49 9 3xr8 8 49 9 3xr8 9 49 9 3xr8 b 49 9 3xr8 c 49 9 3xr8 e 49 9 3esk 0 4b"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block038

namespace DiskCovering.N24.B14.Annular.Block039
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3esk 3 4b 9 3esk 5 4b 9 3esk 8 4b 9 3esk 9 4b 9 3esk b 4b 9 3esk e 4b 9 2cv8 0 4c 9 2cv8 3 4c 9 2cv8 5 4c 9 2cv8 8 4c 9 2cv8 9 4c 9 2cv8 b 4c 9 2cv8 d 4c 9 53tw 0 4d 9 53tw 3 4d 9 53tw 5 4d 9 53tw 7 4d 9 53tw 9 4d 9 53tw b 4d 9 53tw d 4d 9 53tw e 4d 9 41wk 0 4e 9 41wk 3 4e 9 41wk 5 4e 9 41wk 7 4e 9 41wk 9 4e 9 41wk b 4e 9 41wk c 4e 9 41wk e 4e 9 3sf8 0 4f 9 3sf8 3 4f 9 3sf8 5 4f"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block039

namespace DiskCovering.N24.B14.Annular.Block040
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3sf8 7 4f 9 3sf8 9 4f 9 3sf8 a 4f 9 3sf8 c 4f 9 3sf8 e 4f 9 51gk 0 4g 9 51gk 3 4g 9 51gk 5 4g 9 51gk 7 4g 9 51gk b 4g 9 51gk d 4g 9 51gk e 4g 9 3zj8 0 4h 9 3zj8 3 4h 9 3zj8 5 4h 9 3zj8 7 4h 9 3zj8 b 4h 9 3zj8 c 4h 9 3zj8 e 4h 9 4rz8 0 98 9 4rz8 3 98 9 4rz8 5 98 9 4rz8 7 99 9 4rz8 a 99 9 4rz8 d 9a 9 4rz8 e 9a 9 3q1w 3 9b 9 3q1w 5 9c 9 3q1w 7 9e 9 3q1w a 9f 9 3q1w c 9g 9 3q1w e 9d"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block040

namespace DiskCovering.N24.B14.Annular.Block041
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 2o4k 0 4i 9 2o4k 3 4i 9 2o4k 5 4i 9 2o4k 7 4i 9 2o4k a 4i 9 2o4k c 4i 9 2o4k d 4i 9 4ihw 0 4j 9 4ihw 3 4j 9 4ihw 5 4j 9 4ihw 7 4j 9 4ihw a 4j 9 4ihw b 4j 9 4ihw d 4j 9 4ihw e 4j 9 3gkk 0 4k 9 3gkk 3 4k 9 3gkk 5 4k 9 3gkk 7 4k 9 3gkk a 4k 9 3gkk b 4k 9 3gkk e 4k 9 2en8 0 4l 9 2en8 3 4l 9 2en8 5 4l 9 2en8 7 4l 9 2en8 a 4l 9 2en8 b 4l 9 2en8 d 4l 9 4z38 0 4m 9 4z38 3 4m 9 4z38 5 4m"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block041

namespace DiskCovering.N24.B14.Annular.Block042
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4z38 7 4m 9 4z38 9 4m 9 4z38 b 4m 9 4z38 d 4m 9 4z38 e 4m 9 3x5w 0 4n 9 3x5w 3 4n 9 3x5w 5 4n 9 3x5w 7 4n 9 3x5w 9 4n 9 3x5w b 4n 9 3x5w c 4n 9 3x5w e 4n 9 4plw 0 4o 9 4plw 3 4o 9 4plw 5 4o 9 4plw 7 4o 9 4plw 9 4o 9 4plw d 4o 9 4plw e 4o 9 3nok 3 9h 9 3nok 5 9i 9 3nok 7 9k 9 3nok 9 9l 9 3nok c 9m 9 3nok e 9j 9 2lr8 0 4p 9 2lr8 3 4p 9 2lr8 5 4p 9 2lr8 7 4p 9 2lr8 9 4p 9 2lr8 c 4p"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block042

namespace DiskCovering.N24.B14.Annular.Block043
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 2lr8 d 4p 9 4g4k 0 4q 9 4g4k 3 4q 9 4g4k 5 4q 9 4g4k 7 4q 9 4g4k 9 4q 9 4g4k b 4q 9 4g4k d 4q 9 4g4k e 4q 9 3e78 3 9n 9 3e78 5 9o 9 3e78 7 9q 9 3e78 9 9r 9 3e78 b 9s 9 3e78 e 9p 9 2c9w 0 4r 9 2c9w 3 4r 9 2c9w 5 4r 9 2c9w 7 4r 9 2c9w 9 4r 9 2c9w b 4r 9 2c9w d 4r 9 34pw 0 4s 9 34pw 3 4s 9 34pw 5 4s 9 34pw 7 4s 9 34pw 9 4s 9 34pw b 4s 9 34pw c 4s 9 34pw e 4s 9 3lb8 0 4t 9 3lb8 3 4t"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block043

namespace DiskCovering.N24.B14.Annular.Block044
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3lb8 5 4t 9 3lb8 7 4t 9 3lb8 9 4t 9 3lb8 a 4t 9 3lb8 c 4t 9 3lb8 e 4t 9 2jdw 0 4u 9 2jdw 3 4u 9 2jdw 5 4u 9 2jdw 7 4u 9 2jdw 9 4u 9 2jdw a 4u 9 2jdw c 4u 9 2jdw d 4u 9 3btw 0 4v 9 3btw 3 4v 9 3btw 5 4v 9 3btw 7 4v 9 3btw 9 4v 9 3btw a 4v 9 3btw e 4v 9 32ck 0 4w 9 32ck 3 4w 9 32ck 5 4w 9 32ck 7 4w 9 32ck 9 4w 9 32ck a 4w 9 32ck c 4w 9 32ck e 4w 9 3pgk 0 4x 9 3pgk 3 4x 9 3pgk 5 4x"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block044

namespace DiskCovering.N24.B14.Annular.Block045
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3pgk 7 4x 9 3pgk 8 4x 9 3pgk a 4x 9 3pgk c 4x 9 3pgk e 4x 9 3fz8 0 4y 9 3fz8 3 4y 9 3fz8 5 4y 9 3fz8 7 4y 9 3fz8 8 4y 9 3fz8 a 4y 9 3fz8 b 4y 9 3fz8 e 4y 9 2e1w 0 4z 9 2e1w 3 4z 9 2e1w 5 4z 9 2e1w 7 4z 9 2e1w 8 4z 9 2e1w a 4z 9 2e1w b 4z 9 2e1w d 4z 9 3n38 0 50 9 3n38 3 50 9 3n38 5 50 9 3n38 7 50 9 3n38 8 50 9 3n38 c 50 9 3n38 e 50 9 3dlw 0 51 9 3dlw 3 51 9 3dlw 5 51 9 3dlw 7 51"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block045

namespace DiskCovering.N24.B14.Annular.Block046
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3dlw 8 51 9 3dlw b 51 9 3dlw e 51 9 3kpw 0 52 9 3kpw 3 52 9 3kpw 5 52 9 3kpw 7 52 9 3kpw 8 52 9 3kpw a 52 9 3kpw c 52 9 3kpw e 52 9 3b8k 0 53 9 3b8k 3 53 9 3b8k 5 53 9 3b8k 7 53 9 3b8k 8 53 9 3b8k a 53 9 3b8k e 53 9 31r8 0 54 9 31r8 3 54 9 31r8 5 54 9 31r8 7 54 9 31r8 8 54 9 31r8 a 54 9 31r8 c 54 9 31r8 e 54 9 3qhw 0 55 9 3qhw 3 55 9 3qhw 5 55 9 3qhw 6 55 9 3qhw 8 55 9 3qhw a 55"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block046

namespace DiskCovering.N24.B14.Annular.Block047
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3qhw c 55 9 3qhw e 55 9 3o4k 0 56 9 3o4k 3 56 9 3o4k 5 56 9 3o4k 6 56 9 3o4k 8 56 9 3o4k 9 56 9 3o4k c 56 9 3o4k e 56 9 3en8 0 57 9 3en8 3 57 9 3en8 5 57 9 3en8 6 57 9 3en8 8 57 9 3en8 9 57 9 3en8 b 57 9 3en8 e 57 9 3pwk 0 58 9 3pwk 3 58 9 3pwk 5 58 9 3pwk 6 58 9 3pwk a 58 9 3pwk c 58 9 3pwk e 58 9 3nj8 0 59 9 3nj8 3 59 9 3nj8 5 59 9 3nj8 6 59 9 3nj8 9 59 9 3nj8 c 59 9 3nj8 e 59"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block047

namespace DiskCovering.N24.B14.Annular.Block048
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3e1w 0 5a 9 3e1w 3 5a 9 3e1w 5 5a 9 3e1w 6 5a 9 3e1w 9 5a 9 3e1w b 5a 9 3e1w e 5a 9 3pb8 0 5b 9 3pb8 3 5b 9 3pb8 5 5b 9 3pb8 6 5b 9 3pb8 8 5b 9 3pb8 a 5b 9 3pb8 c 5b 9 3pb8 e 5b 9 3mxw 0 5c 9 3mxw 3 5c 9 3mxw 5 5c 9 3mxw 6 5c 9 3mxw 8 5c 9 3mxw c 5c 9 3mxw e 5c 9 3dgk 0 5d 9 3dgk 3 5d 9 3dgk 5 5d 9 3dgk 6 5d 9 3dgk 8 5d 9 3dgk b 5d 9 3dgk e 5d 9 3kkk 0 5e 9 3kkk 3 5e 9 3kkk 5 5e"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block048

namespace DiskCovering.N24.B14.Annular.Block049
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3kkk 6 5e 9 3kkk 8 5e 9 3kkk a 5e 9 3kkk c 5e 9 3kkk e 5e 9 3b38 0 5f 9 3b38 3 5f 9 3b38 5 5f 9 3b38 6 5f 9 3b38 8 5f 9 3b38 a 5f 9 3b38 e 5f 9 31lw 0 5g 9 31lw 3 5g 9 31lw 5 5g 9 31lw 6 5g 9 31lw 8 5g 9 31lw a 5g 9 31lw c 5g 9 31lw e 5g 9 3qr8 0 5h 9 3qr8 3 5h 9 3qr8 4 5h 9 3qr8 6 5h 9 3qr8 8 5h 9 3qr8 a 5h 9 3qr8 c 5h 9 3qr8 e 5h 9 3q5w 0 5i 9 3q5w 3 5i 9 3q5w 4 5i 9 3q5w 6 5i"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block049

namespace DiskCovering.N24.B14.Annular.Block050
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3q5w 7 5i 9 3q5w a 5i 9 3q5w c 5i 9 3q5w e 5i 9 3nsk 0 5j 9 3nsk 3 5j 9 3nsk 4 5j 9 3nsk 6 5j 9 3nsk 7 5j 9 3nsk 9 5j 9 3nsk c 5j 9 3nsk e 5j 9 3eb8 0 5k 9 3eb8 3 5k 9 3eb8 4 5k 9 3eb8 6 5k 9 3eb8 7 5k 9 3eb8 9 5k 9 3eb8 b 5k 9 3eb8 e 5k 9 3qlw 0 5l 9 3qlw 3 5l 9 3qlw 4 5l 9 3qlw 8 5l 9 3qlw a 5l 9 3qlw c 5l 9 3qlw e 5l 9 3q0k 0 9t 9 3q0k 3 9t 9 3q0k 4 9t 9 3q0k 7 9u 9 3q0k a 9u"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block050

namespace DiskCovering.N24.B14.Annular.Block051
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3q0k c 9u 9 3q0k e 9u 9 3e5w 0 9v 9 3e5w 3 9v 9 3e5w 4 9v 9 3e5w 7 9w 9 3e5w 9 9w 9 3e5w b 9w 9 3e5w e 9w 9 3qgk 0 5n 9 3qgk 3 5n 9 3qgk 4 5n 9 3qgk 6 5n 9 3qgk 8 5n 9 3qgk a 5n 9 3qgk c 5n 9 3qgk e 5n 9 3pv8 0 5o 9 3pv8 3 5o 9 3pv8 4 5o 9 3pv8 6 5o 9 3pv8 a 5o 9 3pv8 c 5o 9 3pv8 e 5o 9 3nhw 0 9x 9 3nhw 3 9x 9 3nhw 4 9x 9 3nhw 6 9y 9 3nhw 9 9y 9 3nhw c 9y 9 3nhw e 9y 9 3e0k 0 5p"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block051

namespace DiskCovering.N24.B14.Annular.Block052
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3e0k 3 5p 9 3e0k 4 5p 9 3e0k 6 5p 9 3e0k 9 5p 9 3e0k b 5p 9 3e0k e 5p 9 3p9w 0 5q 9 3p9w 3 5q 9 3p9w 4 5q 9 3p9w 6 5q 9 3p9w 8 5q 9 3p9w a 5q 9 3p9w c 5q 9 3p9w e 5q 9 3mwk 0 5r 9 3mwk 3 5r 9 3mwk 4 5r 9 3mwk 6 5r 9 3mwk 8 5r 9 3mwk c 5r 9 3mwk e 5r 9 3df8 0 5s 9 3df8 3 5s 9 3df8 4 5s 9 3df8 6 5s 9 3df8 8 5s 9 3df8 b 5s 9 3df8 e 5s 9 3kj8 0 5t 9 3kj8 3 5t 9 3kj8 4 5t 9 3kj8 6 5t"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block052

namespace DiskCovering.N24.B14.Annular.Block053
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3kj8 8 5t 9 3kj8 a 5t 9 3kj8 c 5t 9 3kj8 e 5t 9 3b1w 0 5u 9 3b1w 3 5u 9 3b1w 4 5u 9 3b1w 6 5u 9 3b1w 8 5u 9 3b1w a 5u 9 3b1w e 5u 9 31kk 0 5v 9 31kk 3 5v 9 31kk 4 5v 9 31kk 6 5v 9 31kk 8 5v 9 31kk a 5v 9 31kk c 5v 9 31kk e 5v 9 556w 0 5w 9 556w 2 5w 9 556w 4 5w 9 556w 7 5w 9 556w 9 5w 9 556w b 5w 9 556w d 5w 9 556w e 5w 9 439k 0 5x 9 439k 2 5x 9 439k 4 5x 9 439k 7 5x 9 439k 9 5x"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block053

namespace DiskCovering.N24.B14.Annular.Block054
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 439k b 5x 9 439k c 5x 9 439k e 5x 9 3ts8 0 5y 9 3ts8 2 5y 9 3ts8 4 5y 9 3ts8 7 5y 9 3ts8 9 5y 9 3ts8 a 5y 9 3ts8 c 5y 9 3ts8 e 5y 9 3rew 0 5z 9 3rew 2 5z 9 3rew 4 5z 9 3rew 7 5z 9 3rew 8 5z 9 3rew a 5z 9 3rew c 5z 9 3rew e 5z 9 54lk 0 60 9 54lk 2 60 9 54lk 4 60 9 54lk 6 60 9 54lk 9 60 9 54lk b 60 9 54lk d 60 9 54lk e 60 9 42o8 0 61 9 42o8 2 61 9 42o8 4 61 9 42o8 6 61 9 42o8 9 61"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block054

namespace DiskCovering.N24.B14.Annular.Block055
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 42o8 b 61 9 42o8 c 61 9 42o8 e 61 9 3t6w 0 62 9 3t6w 2 62 9 3t6w 4 62 9 3t6w 6 62 9 3t6w 9 62 9 3t6w a 62 9 3t6w c 62 9 3t6w e 62 9 5288 0 63 9 5288 2 63 9 5288 4 63 9 5288 6 63 9 5288 8 63 9 5288 b 63 9 5288 d 63 9 5288 e 63 9 40aw 0 64 9 40aw 2 64 9 40aw 4 64 9 40aw 6 64 9 40aw 8 64 9 40aw b 64 9 40aw c 64 9 40aw e 64 9 4sqw 0 65 9 4sqw 2 65 9 4sqw 4 65 9 4sqw 6 65 9 4sqw 8 65"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block055

namespace DiskCovering.N24.B14.Annular.Block056
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4sqw a 65 9 4sqw d 65 9 4sqw e 65 9 3qtk 0 a1 9 3qtk 2 9z 9 3qtk 4 a0 9 3qtk 6 a1 9 3qtk 8 a3 9 3qtk a a3 9 3qtk c a3 9 3qtk e a2 9 4j9k 0 66 9 4j9k 2 66 9 4j9k 4 66 9 4j9k 6 66 9 4j9k 8 66 9 4j9k a 66 9 4j9k b 66 9 4j9k d 66 9 4j9k e 66 9 3xxk 0 67 9 3xxk 2 67 9 3xxk 4 67 9 3xxk 6 67 9 3xxk 8 67 9 3xxk 9 67 9 3xxk b 67 9 3xxk c 67 9 3xxk e 67 9 555k 0 68 9 555k 2 68 9 555k 7 68"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block056

namespace DiskCovering.N24.B14.Annular.Block057
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 555k 9 68 9 555k b 68 9 555k d 68 9 555k e 68 9 4388 0 69 9 4388 2 69 9 4388 7 69 9 4388 9 69 9 4388 b 69 9 4388 c 69 9 4388 e 69 9 3tqw 0 6a 9 3tqw 2 6a 9 3tqw 7 6a 9 3tqw 9 6a 9 3tqw a 6a 9 3tqw c 6a 9 3tqw e 6a 9 3rdk 0 6b 9 3rdk 2 6b 9 3rdk 7 6b 9 3rdk 8 6b 9 3rdk a 6b 9 3rdk c 6b 9 3rdk e 6b 9 54k8 0 6c 9 54k8 2 6c 9 54k8 6 6c 9 54k8 9 6c 9 54k8 b 6c 9 54k8 d 6c 9 54k8 e 6c"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block057

namespace DiskCovering.N24.B14.Annular.Block058
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 42mw 0 6d 9 42mw 2 6d 9 42mw 6 6d 9 42mw 9 6d 9 42mw b 6d 9 42mw c 6d 9 42mw e 6d 9 3t5k 0 6e 9 3t5k 2 6e 9 3t5k 6 6e 9 3t5k 9 6e 9 3t5k a 6e 9 3t5k c 6e 9 3t5k e 6e 9 526w 0 a4 9 526w 2 a4 9 526w 6 a4 9 526w 8 a5 9 526w b a5 9 526w d a5 9 526w e a5 9 409k 0 a6 9 409k 2 a6 9 409k 6 a6 9 409k 8 a7 9 409k b a7 9 409k c a7 9 409k e a7 9 4spk 0 a8 9 4spk 2 a8 9 4spk 6 a8 9 4spk 8 a9"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block058

namespace DiskCovering.N24.B14.Annular.Block059
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4spk a a9 9 4spk d aa 9 4spk e aa 9 3qs8 2 ab 9 3qs8 6 ac 9 3qs8 8 ae 9 3qs8 a af 9 3qs8 c ag 9 3qs8 e ad 9 4j88 0 6f 9 4j88 2 6f 9 4j88 6 6f 9 4j88 8 6f 9 4j88 a 6f 9 4j88 b 6f 9 4j88 d 6f 9 4j88 e 6f 9 3haw 0 6g 9 3haw 2 6g 9 3haw 6 6g 9 3haw 8 6g 9 3haw a 6g 9 3haw b 6g 9 3haw e 6g 9 3xw8 0 6h 9 3xw8 2 6h 9 3xw8 6 6h 9 3xw8 8 6h 9 3xw8 9 6h 9 3xw8 b 6h 9 3xw8 c 6h 9 3xw8 e 6h"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block059

namespace DiskCovering.N24.B14.Annular.Block060
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3oew 0 ah 9 3oew 2 ah 9 3oew 6 ah 9 3oew 8 ai 9 3oew 9 ai 9 3oew c ai 9 3oew e ai 9 3exk 0 6i 9 3exk 2 6i 9 3exk 6 6i 9 3exk 8 6i 9 3exk 9 6i 9 3exk b 6i 9 3exk e 6i 9 3sk8 0 6j 9 3sk8 2 6j 9 3sk8 6 6j 9 3sk8 7 6j 9 3sk8 9 6j 9 3sk8 a 6j 9 3sk8 c 6j 9 3sk8 e 6j 9 3q6w 0 aj 9 3q6w 2 aj 9 3q6w 6 aj 9 3q6w 7 ak 9 3q6w a ak 9 3q6w c ak 9 3q6w e ak 9 3ntk 0 al 9 3ntk 2 al 9 3ntk 6 al"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block060

namespace DiskCovering.N24.B14.Annular.Block061
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3ntk 7 am 9 3ntk 9 am 9 3ntk c am 9 3ntk e am 9 3ec8 0 6k 9 3ec8 2 6k 9 3ec8 6 6k 9 3ec8 7 6k 9 3ec8 9 6k 9 3ec8 b 6k 9 3ec8 e 6k 9 5508 0 6l 9 5508 2 6l 9 5508 5 6l 9 5508 7 6l 9 5508 9 6l 9 5508 b 6l 9 5508 d 6l 9 5508 e 6l 9 432w 0 6m 9 432w 2 6m 9 432w 5 6m 9 432w 7 6m 9 432w 9 6m 9 432w b 6m 9 432w c 6m 9 432w e 6m 9 54ew 0 an 9 54ew 2 an 9 54ew 5 an 9 54ew 9 ao 9 54ew b ao"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block061

namespace DiskCovering.N24.B14.Annular.Block062
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 54ew d ao 9 54ew e ao 9 42hk 0 ap 9 42hk 2 ap 9 42hk 5 ap 9 42hk 9 aq 9 42hk b aq 9 42hk c aq 9 42hk e aq 9 3t08 0 ar 9 3t08 2 ar 9 3t08 5 ar 9 3t08 9 as 9 3t08 a as 9 3t08 c as 9 3t08 e as 9 521k 0 av 9 521k 2 at 9 521k 5 au 9 521k 8 aw 9 521k b ax 9 521k d az 9 521k e ay 9 4048 0 b1 9 4048 2 b0 9 4048 5 b1 9 4048 8 b3 9 4048 b b4 9 4048 c b5 9 4048 e b2 9 4sk8 2 b6 9 4sk8 5 b7"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block062

namespace DiskCovering.N24.B14.Annular.Block063
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4sk8 8 b8 9 4sk8 a b9 9 4sk8 d bb 9 4sk8 e ba 9 3qmw 2 bc 9 3qmw 5 bd 9 3qmw 8 bf 9 3qmw a bg 9 3qmw c bh 9 3qmw e be 9 4j2w 0 6n 9 4j2w 2 6n 9 4j2w 5 6n 9 4j2w 8 6n 9 4j2w a 6n 9 4j2w b 6n 9 4j2w d 6n 9 4j2w e 6n 9 3h5k 0 bi 9 3h5k 2 bi 9 3h5k 5 bi 9 3h5k 8 bj 9 3h5k a bk 9 3h5k b bl 9 3h5k e bj 9 3xqw 0 6o 9 3xqw 2 6o 9 3xqw 5 6o 9 3xqw 8 6o 9 3xqw 9 6o 9 3xqw b 6o 9 3xqw c 6o"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block063

namespace DiskCovering.N24.B14.Annular.Block064
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3xqw e 6o 9 3o9k 0 bo 9 3o9k 2 bm 9 3o9k 5 bn 9 3o9k 8 br 9 3o9k 9 bs 9 3o9k c bq 9 3o9k e bp 9 3es8 0 bt 9 3es8 2 bt 9 3es8 5 bt 9 3es8 8 bv 9 3es8 9 bw 9 3es8 b bu 9 3es8 e bu 9 53tk 0 6p 9 53tk 2 6p 9 53tk 5 6p 9 53tk 7 6p 9 53tk 9 6p 9 53tk b 6p 9 53tk d 6p 9 53tk e 6p 9 41w8 0 6q 9 41w8 2 6q 9 41w8 5 6q 9 41w8 7 6q 9 41w8 9 6q 9 41w8 b 6q 9 41w8 c 6q 9 41w8 e 6q 9 3sew 0 bx"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block064

namespace DiskCovering.N24.B14.Annular.Block065
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3sew 2 bx 9 3sew 5 bx 9 3sew 7 bx 9 3sew 9 by 9 3sew a by 9 3sew c by 9 3sew e by 9 51g8 0 bz 9 51g8 2 bz 9 51g8 5 bz 9 51g8 7 c0 9 51g8 b c0 9 51g8 d c1 9 51g8 e c1 9 3ziw 0 c2 9 3ziw 2 c2 9 3ziw 5 c2 9 3ziw 7 c3 9 3ziw b c4 9 3ziw c c4 9 3ziw e c3 9 4ryw 2 c5 9 4ryw 5 c6 9 4ryw 7 c7 9 4ryw a c8 9 4ryw d ca 9 4ryw e c9 9 3q1k 2 cb 9 3q1k 5 cc 9 3q1k 7 ce 9 3q1k a cf 9 3q1k c cg"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block065

namespace DiskCovering.N24.B14.Annular.Block066
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3q1k e cd 9 4ihk 0 6r 9 4ihk 2 6r 9 4ihk 5 6r 9 4ihk 7 6r 9 4ihk a 6r 9 4ihk b 6r 9 4ihk d 6r 9 4ihk e 6r 9 3gk8 0 cj 9 3gk8 2 ch 9 3gk8 5 ci 9 3gk8 7 cl 9 3gk8 a cm 9 3gk8 b cn 9 3gk8 e ck 9 4z2w 0 co 9 4z2w 2 co 9 4z2w 5 co 9 4z2w 7 co 9 4z2w 9 cp 9 4z2w b cp 9 4z2w d cp 9 4z2w e cp 9 3x5k 0 cq 9 3x5k 2 cq 9 3x5k 5 cq 9 3x5k 7 cq 9 3x5k 9 cr 9 3x5k b cr 9 3x5k c cr 9 3x5k e cr"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block066

namespace DiskCovering.N24.B14.Annular.Block067
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4plk 0 cu 9 4plk 2 cs 9 4plk 5 ct 9 4plk 7 cv 9 4plk 9 cw 9 4plk d cy 9 4plk e cx 9 3no8 2 cz 9 3no8 5 d0 9 3no8 7 d2 9 3no8 9 d3 9 3no8 c d4 9 3no8 e d1 9 4g48 0 d5 9 4g48 2 d5 9 4g48 5 d5 9 4g48 7 d5 9 4g48 9 d6 9 4g48 b d6 9 4g48 d d7 9 4g48 e d7 9 3e6w 2 d8 9 3e6w 5 d9 9 3e6w 7 db 9 3e6w 9 dc 9 3e6w b dd 9 3e6w e da 9 3law 0 6s 9 3law 2 6s 9 3law 5 6s 9 3law 7 6s 9 3law 9 6s"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block067

namespace DiskCovering.N24.B14.Annular.Block068
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3law a 6s 9 3law c 6s 9 3law e 6s 9 3pg8 0 de 9 3pg8 2 de 9 3pg8 5 de 9 3pg8 7 de 9 3pg8 8 df 9 3pg8 a df 9 3pg8 c df 9 3pg8 e df 9 3fyw 0 6t 9 3fyw 2 6t 9 3fyw 5 6t 9 3fyw 7 6t 9 3fyw 8 6t 9 3fyw a 6t 9 3fyw b 6t 9 3fyw e 6t 9 3n2w 0 dg 9 3n2w 2 dg 9 3n2w 5 dg 9 3n2w 7 di 9 3n2w 8 di 9 3n2w c dh 9 3n2w e dh 9 3kpk 0 6u 9 3kpk 2 6u 9 3kpk 5 6u 9 3kpk 7 6u 9 3kpk 8 6u 9 3kpk a 6u"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block068

namespace DiskCovering.N24.B14.Annular.Block069
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3kpk c 6u 9 3kpk e 6u 9 3o48 0 6w 9 3o48 2 6w 9 3o48 5 6w 9 3o48 6 6w 9 3o48 8 6w 9 3o48 9 6w 9 3o48 c 6w 9 3o48 e 6w 9 3pw8 0 dj 9 3pw8 2 dj 9 3pw8 5 dj 9 3pw8 6 dl 9 3pw8 a dm 9 3pw8 c dm 9 3pw8 e dk 9 3niw 2 dn 9 3niw 5 do 9 3niw 6 dq 9 3niw 9 dr 9 3niw c ds 9 3niw e dp 9 3paw 0 dt 9 3paw 2 dt 9 3paw 5 dt 9 3paw 6 dt 9 3paw 8 du 9 3paw a du 9 3paw c du 9 3paw e du 9 3mxk 0 dv"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block069

namespace DiskCovering.N24.B14.Annular.Block070
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3mxk 2 dv 9 3mxk 5 dv 9 3mxk 6 dw 9 3mxk 8 dw 9 3mxk c dw 9 3mxk e dw 9 3kk8 0 6x 9 3kk8 2 6x 9 3kk8 5 6x 9 3kk8 6 6x 9 3kk8 8 6x 9 3kk8 a 6x 9 3kk8 c 6x 9 3kk8 e 6x 9 525k 0 dx 9 525k 2 dx 9 525k 4 dx 9 525k 6 dx 9 525k 8 dy 9 525k b dy 9 525k d dy 9 525k e dy 9 4088 0 dz 9 4088 2 dz 9 4088 4 dz 9 4088 6 dz 9 4088 8 e0 9 4088 b e0 9 4088 c e0 9 4088 e e0 9 4so8 0 e1 9 4so8 2 e1"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block070

namespace DiskCovering.N24.B14.Annular.Block071
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4so8 4 e1 9 4so8 6 e1 9 4so8 8 e2 9 4so8 a e2 9 4so8 d e3 9 4so8 e e3 9 3qqw 2 e4 9 3qqw 4 e5 9 3qqw 6 e6 9 3qqw 8 e8 9 3qqw a e9 9 3qqw c ea 9 3qqw e e7 9 4j6w 0 6y 9 4j6w 2 6y 9 4j6w 4 6y 9 4j6w 6 6y 9 4j6w 8 6y 9 4j6w a 6y 9 4j6w b 6y 9 4j6w d 6y 9 4j6w e 6y 9 3xuw 0 6z 9 3xuw 2 6z 9 3xuw 4 6z 9 3xuw 6 6z 9 3xuw 8 6z 9 3xuw 9 6z 9 3xuw b 6z 9 3xuw c 6z 9 3xuw e 6z 9 54dk 0 70"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block071

namespace DiskCovering.N24.B14.Annular.Block072
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 54dk 2 70 9 54dk 4 70 9 54dk 9 70 9 54dk b 70 9 54dk d 70 9 54dk e 70 9 42g8 0 71 9 42g8 2 71 9 42g8 4 71 9 42g8 9 71 9 42g8 b 71 9 42g8 c 71 9 42g8 e 71 9 3syw 0 72 9 3syw 2 72 9 3syw 4 72 9 3syw 9 72 9 3syw a 72 9 3syw c 72 9 3syw e 72 9 5208 0 eb 9 5208 2 eb 9 5208 4 eb 9 5208 8 ec 9 5208 b ec 9 5208 d ee 9 5208 e ed 9 402w 0 ef 9 402w 2 ef 9 402w 4 ef 9 402w 8 eg 9 402w b eh"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block072

namespace DiskCovering.N24.B14.Annular.Block073
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 402w c eh 9 402w e eg 9 4siw 0 ej 9 4siw 2 ei 9 4siw 4 ej 9 4siw 8 ek 9 4siw a el 9 4siw d en 9 4siw e em 9 3qlk 2 eo 9 3qlk 4 ep 9 3qlk 8 er 9 3qlk a es 9 3qlk c et 9 3qlk e eq 9 4j1k 0 73 9 4j1k 2 73 9 4j1k 4 73 9 4j1k 8 73 9 4j1k a 73 9 4j1k b 73 9 4j1k d 73 9 4j1k e 73 9 3xpk 0 74 9 3xpk 2 74 9 3xpk 4 74 9 3xpk 8 74 9 3xpk 9 74 9 3xpk b 74 9 3xpk c 74 9 3xpk e 74 9 3o88 0 ev"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block073

namespace DiskCovering.N24.B14.Annular.Block074
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3o88 2 eu 9 3o88 4 ev 9 3o88 8 ey 9 3o88 9 ez 9 3o88 c ex 9 3o88 e ew 9 51ew 0 f0 9 51ew 2 f0 9 51ew 4 f0 9 51ew 7 f1 9 51ew b f2 9 51ew d f4 9 51ew e f3 9 3zhk 0 f5 9 3zhk 2 f5 9 3zhk 4 f5 9 3zhk 7 f6 9 3zhk b f7 9 3zhk c f8 9 3zhk e f6 9 4rxk 2 f9 9 4rxk 4 fa 9 4rxk 7 fb 9 4rxk a fc 9 4rxk d fe 9 4rxk e fd 9 3q08 2 ff 9 3q08 4 fg 9 3q08 7 fi 9 3q08 a fj 9 3q08 c fk 9 3q08 e fh"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block074

namespace DiskCovering.N24.B14.Annular.Block075
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4ig8 0 fl 9 4ig8 2 fl 9 4ig8 4 fl 9 4ig8 7 fl 9 4ig8 a fm 9 4ig8 b fm 9 4ig8 d fm 9 4ig8 e fm 9 4z1k 0 fn 9 4z1k 2 fn 9 4z1k 4 fn 9 4z1k 7 fn 9 4z1k 9 fo 9 4z1k b fo 9 4z1k d fp 9 4z1k e fp 9 4pk8 2 fq 9 4pk8 4 fr 9 4pk8 7 fs 9 4pk8 9 ft 9 4pk8 d fv 9 4pk8 e fu 9 3nmw 2 fw 9 3nmw 4 fx 9 3nmw 7 fz 9 3nmw 9 g0 9 3nmw c g1 9 3nmw e fy 9 4g2w 0 g4 9 4g2w 2 g2 9 4g2w 4 g3 9 4g2w 7 g4"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block075

namespace DiskCovering.N24.B14.Annular.Block076
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4g2w 9 g5 9 4g2w b g6 9 4g2w d g8 9 4g2w e g7 9 3pew 0 g9 9 3pew 2 g9 9 3pew 4 g9 9 3pew 7 g9 9 3pew 8 gb 9 3pew a gc 9 3pew c gc 9 3pew e ga 9 3qg8 2 gd 9 3qg8 4 ge 9 3qg8 6 gf 9 3qg8 8 gh 9 3qg8 a gi 9 3qg8 c gj 9 3qg8 e gg 9 4iw8 0 75 9 4iw8 2 75 9 4iw8 4 75 9 4iw8 6 75 9 4iw8 8 75 9 4iw8 a 75 9 4iw8 b 75 9 4iw8 d 75 9 4iw8 e 75 9 519k 0 gk 9 519k 2 gk 9 519k 4 gk 9 519k 6 gl"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block076

namespace DiskCovering.N24.B14.Annular.Block077
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 519k b gl 9 519k d gl 9 519k e gl 9 3zc8 0 76 9 3zc8 2 76 9 3zc8 4 76 9 3zc8 6 76 9 3zc8 b 76 9 3zc8 c 76 9 3zc8 e 76 9 4rs8 0 gn 9 4rs8 2 gm 9 4rs8 4 gn 9 4rs8 6 go 9 4rs8 a gp 9 4rs8 d gr 9 4rs8 e gq 9 3puw 2 gs 9 3puw 4 gt 9 3puw 6 gv 9 3puw a gw 9 3puw c gx 9 3puw e gu 9 4iaw 0 77 9 4iaw 2 77 9 4iaw 4 77 9 4iaw 6 77 9 4iaw a 77 9 4iaw b 77 9 4iaw d 77 9 4iaw e 77 9 4pew 2 gy"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block077

namespace DiskCovering.N24.B14.Annular.Block078
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4pew 4 gz 9 4pew 6 h0 9 4pew 9 h1 9 4pew d h3 9 4pew e h2 9 4hpk 0 78 9 4hpk 2 78 9 4hpk 4 78 9 4hpk 6 78 9 4hpk 8 78 9 4hpk a 78 9 4hpk b 78 9 4hpk d 78 9 4hpk e 78 9 4otk 0 h4 9 4otk 2 h4 9 4otk 4 h4 9 4otk 6 h5 9 4otk 8 h5 9 4otk d h6 9 4otk e h6 9 54d8 0 79 9 54d8 2 79 9 54d8 3 79 9 54d8 9 79 9 54d8 b 79 9 54d8 d 79 9 54d8 e 79 9 51zw 0 7a 9 51zw 2 7a 9 51zw 3 7a 9 51zw 8 7a"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block078

namespace DiskCovering.N24.B14.Annular.Block079
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 51zw b 7a 9 51zw d 7a 9 51zw e 7a 9 4sik 0 7b 9 4sik 2 7b 9 4sik 3 7b 9 4sik 8 7b 9 4sik a 7b 9 4sik d 7b 9 4sik e 7b 9 51ek 0 7c 9 51ek 2 7c 9 51ek 3 7c 9 51ek 7 7c 9 51ek b 7c 9 51ek d 7c 9 51ek e 7c 9 4rx8 0 h7 9 4rx8 2 h7 9 4rx8 3 h7 9 4rx8 7 h8 9 4rx8 a h8 9 4rx8 d h8 9 4rx8 e h8 9 4pjw 0 7d 9 4pjw 2 7d 9 4pjw 3 7d 9 4pjw 7 7d 9 4pjw 9 7d 9 4pjw d 7d 9 4pjw e 7d 9 5198 0 7e"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block079

namespace DiskCovering.N24.B14.Annular.Block080
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 5198 2 7e 9 5198 3 7e 9 5198 6 7e 9 5198 b 7e 9 5198 d 7e 9 5198 e 7e 9 4rrw 0 h9 9 4rrw 2 h9 9 4rrw 3 h9 9 4rrw 6 ha 9 4rrw a ha 9 4rrw d ha 9 4rrw e ha 9 517w 0 7f 9 517w 2 7f 9 517w 3 7f 9 517w 5 7f 9 517w b 7f 9 517w d 7f 9 517w e 7f 9 555h 0 7g 9 555h 7 7g 9 555h 9 7g 9 555h b 7g 9 555h d 7g 9 555h e 7g 9 4385 0 7h 9 4385 7 7h 9 4385 9 7h 9 4385 b 7h 9 4385 c 7h 9 4385 e 7h"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block080

namespace DiskCovering.N24.B14.Annular.Block081
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 54k5 0 7i 9 54k5 6 7i 9 54k5 9 7i 9 54k5 b 7i 9 54k5 d 7i 9 54k5 e 7i 9 42mt 0 7j 9 42mt 6 7j 9 42mt 9 7j 9 42mt b 7j 9 42mt c 7j 9 42mt e 7j 9 3t5h 0 7k 9 3t5h 6 7k 9 3t5h 9 7k 9 3t5h a 7k 9 3t5h c 7k 9 3t5h e 7k 9 526t 0 7l 9 526t 6 7l 9 526t 8 7l 9 526t b 7l 9 526t d 7l 9 526t e 7l 9 409h 0 7m 9 409h 6 7m 9 409h 8 7m 9 409h b 7m 9 409h c 7m 9 409h e 7m 9 4sph 0 hb 9 4sph 6 hb"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block081

namespace DiskCovering.N24.B14.Annular.Block082
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 4sph 8 hb 9 4sph a hc 9 4sph d hc 9 4sph e hc 9 3qs5 6 hd 9 3qs5 8 he 9 3qs5 a hg 9 3qs5 c hh 9 3qs5 e hf 9 54et 0 7n 9 54et 5 7n 9 54et 9 7n 9 54et b 7n 9 54et d 7n 9 54et e 7n 9 42hh 0 7o 9 42hh 5 7o 9 42hh 9 7o 9 42hh b 7o 9 42hh c 7o 9 42hh e 7o 9 3t05 0 7p 9 3t05 5 7p 9 3t05 9 7p 9 3t05 a 7p 9 3t05 c 7p 9 3t05 e 7p 9 521h 0 hi 9 521h 5 hi 9 521h 8 hi 9 521h b hk 9 521h d hk"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block082

namespace DiskCovering.N24.B14.Annular.Block083
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 521h e hj 9 4045 0 hl 9 4045 5 hl 9 4045 8 hl 9 4045 b hn 9 4045 c hn 9 4045 e hm 9 4sk5 0 hq 9 4sk5 5 ho 9 4sk5 8 hp 9 4sk5 a hs 9 4sk5 d ht 9 4sk5 e hr 9 3qmt 5 hu 9 3qmt 8 hv 9 3qmt a hx 9 3qmt c hy 9 3qmt e hw 9 3h5h 0 hz 9 3h5h 5 hz 9 3h5h 8 hz 9 3h5h a i1 9 3h5h b i1 9 3h5h e i0 9 3o9h 0 i3 9 3o9h 5 i2 9 3o9h 8 i3 9 3o9h 9 i5 9 3o9h c i5 9 3o9h e i4 9 51g5 0 i6 9 51g5 5 i6"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block083

namespace DiskCovering.N24.B14.Annular.Block084
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 51g5 7 i6 9 51g5 b i7 9 51g5 d i7 9 51g5 e i7 9 3zit 0 i8 9 3zit 5 i8 9 3zit 7 i8 9 3zit b i9 9 3zit c i9 9 3zit e i9 9 4ryt 0 ic 9 4ryt 5 ia 9 4ryt 7 ib 9 4ryt a ie 9 4ryt d if 9 4ryt e id 9 3q1h 5 ig 9 3q1h 7 ih 9 3q1h a ij 9 3q1h c ik 9 3q1h e ii 9 4plh 0 il 9 4plh 5 il 9 4plh 7 il 9 4plh 9 in 9 4plh d in 9 4plh e im 9 5205 0 io 9 5205 4 io 9 5205 8 io 9 5205 b iq 9 5205 d iq"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block084

namespace DiskCovering.N24.B14.Annular.Block085
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 5205 e ip 9 402t 0 ir 9 402t 4 ir 9 402t 8 ir 9 402t b it 9 402t c it 9 402t e is 9 4sit 0 iw 9 4sit 4 iu 9 4sit 8 iv 9 4sit a iy 9 4sit d iz 9 4sit e ix 9 3qlh 4 j0 9 3qlh 8 j1 9 3qlh a j3 9 3qlh c j4 9 3qlh e j2 9 51et 0 j6 9 51et 4 j5 9 51et 7 j6 9 51et b j8 9 51et d j8 9 51et e j7 9 4rxh 4 j9 9 4rxh 7 ja 9 4rxh a jc 9 4rxh d jd 9 4rxh e jb 9 3q05 4 je 9 3q05 7 jf 9 3q05 a jh"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block085

namespace DiskCovering.N24.B14.Annular.Block086
open AnnularPacket
def data : CompactData.Payload := ⟨129, "w 9 3q05 c ji 9 3q05 e jg 9 3git 4 jj 9 3git 7 jk 9 3git a jm 9 3git b jn 9 3git e jl 9 4pk5 4 jo 9 4pk5 7 jp 9 4pk5 9 jr 9 4pk5 d js 9 4pk5 e jq 9 3nmt 4 jt 9 3nmt 7 ju 9 3nmt 9 jw 9 3nmt c jx 9 3nmt e jv 9 3e5h 4 jy 9 3e5h 7 jz 9 3e5h 9 k1 9 3e5h b k2 9 3e5h e k0 9 3n1h 0 k5 9 3n1h 4 k3 9 3n1h 7 k4 9 3n1h 8 k7 9 3n1h c k8 9 3n1h e k6 9 3put 4 k9 9 3put 6 ka 9 3put a kc 9 3put c kd"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block086

namespace DiskCovering.N24.B14.Annular.Block087
open AnnularPacket
def data : CompactData.Payload := ⟨45, "b 9 3put e kb 9 3nhh 4 ke 9 3nhh 6 kf 9 3nhh 9 kh 9 3nhh c ki 9 3nhh e kg 9 3nh5 3 kj 9 3nh5 6 kk 9 3nh5 9 km 9 3nh5 c kn 9 3nh5 e kl"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=11 := by native_decide
theorem ok : rows.all Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.B14.Annular.Block087

namespace DiskCovering.N24.B14.Annular
open AnnularPacket
def bundles : List {rs : List Ticket // rs.all Ticket.check=true} := [
  Block000.bundle,
  Block001.bundle,
  Block002.bundle,
  Block003.bundle,
  Block004.bundle,
  Block005.bundle,
  Block006.bundle,
  Block007.bundle,
  Block008.bundle,
  Block009.bundle,
  Block010.bundle,
  Block011.bundle,
  Block012.bundle,
  Block013.bundle,
  Block014.bundle,
  Block015.bundle,
  Block016.bundle,
  Block017.bundle,
  Block018.bundle,
  Block019.bundle,
  Block020.bundle,
  Block021.bundle,
  Block022.bundle,
  Block023.bundle,
  Block024.bundle,
  Block025.bundle,
  Block026.bundle,
  Block027.bundle,
  Block028.bundle,
  Block029.bundle,
  Block030.bundle,
  Block031.bundle,
  Block032.bundle,
  Block033.bundle,
  Block034.bundle,
  Block035.bundle,
  Block036.bundle,
  Block037.bundle,
  Block038.bundle,
  Block039.bundle,
  Block040.bundle,
  Block041.bundle,
  Block042.bundle,
  Block043.bundle,
  Block044.bundle,
  Block045.bundle,
  Block046.bundle,
  Block047.bundle,
  Block048.bundle,
  Block049.bundle,
  Block050.bundle,
  Block051.bundle,
  Block052.bundle,
  Block053.bundle,
  Block054.bundle,
  Block055.bundle,
  Block056.bundle,
  Block057.bundle,
  Block058.bundle,
  Block059.bundle,
  Block060.bundle,
  Block061.bundle,
  Block062.bundle,
  Block063.bundle,
  Block064.bundle,
  Block065.bundle,
  Block066.bundle,
  Block067.bundle,
  Block068.bundle,
  Block069.bundle,
  Block070.bundle,
  Block071.bundle,
  Block072.bundle,
  Block073.bundle,
  Block074.bundle,
  Block075.bundle,
  Block076.bundle,
  Block077.bundle,
  Block078.bundle,
  Block079.bundle,
  Block080.bundle,
  Block081.bundle,
  Block082.bundle,
  Block083.bundle,
  Block084.bundle,
  Block085.bundle,
  Block086.bundle,
  Block087.bundle]
def table := IndexedBlocks.ofCheckedLists Ticket.check bundles
theorem count : table.val.size=2795 := by native_decide
def ticket (i : Fin 2795) := table.val.get (i.cast count.symm)
theorem ok (i : Fin 2795) : (ticket i).check=true := table.property _
end DiskCovering.N24.B14.Annular
