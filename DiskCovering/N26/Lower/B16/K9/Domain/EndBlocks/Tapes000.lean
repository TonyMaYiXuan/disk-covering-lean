module

public import DiskCovering.N26.Lower.B16.K9.Domain.Capped
meta import DiskCovering.N26.Lower.B16.K9.Domain.Capped

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineDomain

def finalTape000 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape000

def finalTape001 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape001

def finalTape002 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape002

def finalTape003 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape003

def finalTape004 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape004

def finalTape005 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape005

def finalTape006 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape006

def finalTape007 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape007

def finalTape008 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape008

def finalTape009 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape009

def finalTape010 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape010

def finalTape011 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape011

def finalTape012 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape012

def finalTape013 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape013

def finalTape014 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape014

def finalTape015 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape015

def finalTape016 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape016

def finalTape017 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape017

def finalTape018 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape018

def finalTape019 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape019

def finalTape020 : CompactData.Payload := ⟨65, "1c 0 @1,d 4 0 0 0 2 0 1 0 3 @k,b @8,i 4 1 0 1 2 1 1 1 @12,4"⟩
attribute [irreducible] finalTape020

def finalTape021 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape021

def finalTape022 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape022

def finalTape023 : CompactData.Payload := ⟨49, "1c 0 @1,1b"⟩
attribute [irreducible] finalTape023

private def tapes : List (CoreBlock × CompactData.Payload) := [
  (⟨coreTape000,passCore000⟩,finalTape000),
  (⟨coreTape001,passCore001⟩,finalTape001),
  (⟨coreTape002,passCore002⟩,finalTape002),
  (⟨coreTape003,passCore003⟩,finalTape003),
  (⟨coreTape004,passCore004⟩,finalTape004),
  (⟨coreTape005,passCore005⟩,finalTape005),
  (⟨coreTape006,passCore006⟩,finalTape006),
  (⟨coreTape007,passCore007⟩,finalTape007),
  (⟨coreTape008,passCore008⟩,finalTape008),
  (⟨coreTape009,passCore009⟩,finalTape009),
  (⟨coreTape010,passCore010⟩,finalTape010),
  (⟨coreTape011,passCore011⟩,finalTape011),
  (⟨coreTape012,passCore012⟩,finalTape012),
  (⟨coreTape013,passCore013⟩,finalTape013),
  (⟨coreTape014,passCore014⟩,finalTape014),
  (⟨coreTape015,passCore015⟩,finalTape015),
  (⟨coreTape016,passCore016⟩,finalTape016),
  (⟨coreTape017,passCore017⟩,finalTape017),
  (⟨coreTape018,passCore018⟩,finalTape018),
  (⟨coreTape019,passCore019⟩,finalTape019),
  (⟨coreTape020,passCore020⟩,finalTape020),
  (⟨coreTape021,passCore021⟩,finalTape021),
  (⟨coreTape022,passCore022⟩,finalTape022),
  (⟨coreTape023,passCore023⟩,finalTape023)
]

private theorem allPassed : finishBatch tapes = true := by native_decide

private theorem finalReceipt {b : CoreBlock} {t : CompactData.Payload} (h : (b,t) ∈ tapes) :
    finishPass b t = true :=
  List.all_eq_true.mp ((finish_batch_spec tapes) ▸ allPassed) (b,t) h

theorem paidFinal000 : finishPass ⟨coreTape000,passCore000⟩ finalTape000=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=0) (by decide +kernel))

theorem paidFinal001 : finishPass ⟨coreTape001,passCore001⟩ finalTape001=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=1) (by decide +kernel))

theorem paidFinal002 : finishPass ⟨coreTape002,passCore002⟩ finalTape002=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=2) (by decide +kernel))

theorem paidFinal003 : finishPass ⟨coreTape003,passCore003⟩ finalTape003=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=3) (by decide +kernel))

theorem paidFinal004 : finishPass ⟨coreTape004,passCore004⟩ finalTape004=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=4) (by decide +kernel))

theorem paidFinal005 : finishPass ⟨coreTape005,passCore005⟩ finalTape005=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=5) (by decide +kernel))

theorem paidFinal006 : finishPass ⟨coreTape006,passCore006⟩ finalTape006=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=6) (by decide +kernel))

theorem paidFinal007 : finishPass ⟨coreTape007,passCore007⟩ finalTape007=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=7) (by decide +kernel))

theorem paidFinal008 : finishPass ⟨coreTape008,passCore008⟩ finalTape008=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=8) (by decide +kernel))

theorem paidFinal009 : finishPass ⟨coreTape009,passCore009⟩ finalTape009=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=9) (by decide +kernel))

theorem paidFinal010 : finishPass ⟨coreTape010,passCore010⟩ finalTape010=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=10) (by decide +kernel))

theorem paidFinal011 : finishPass ⟨coreTape011,passCore011⟩ finalTape011=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=11) (by decide +kernel))

theorem paidFinal012 : finishPass ⟨coreTape012,passCore012⟩ finalTape012=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=12) (by decide +kernel))

theorem paidFinal013 : finishPass ⟨coreTape013,passCore013⟩ finalTape013=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=13) (by decide +kernel))

theorem paidFinal014 : finishPass ⟨coreTape014,passCore014⟩ finalTape014=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=14) (by decide +kernel))

theorem paidFinal015 : finishPass ⟨coreTape015,passCore015⟩ finalTape015=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=15) (by decide +kernel))

theorem paidFinal016 : finishPass ⟨coreTape016,passCore016⟩ finalTape016=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=16) (by decide +kernel))

theorem paidFinal017 : finishPass ⟨coreTape017,passCore017⟩ finalTape017=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=17) (by decide +kernel))

theorem paidFinal018 : finishPass ⟨coreTape018,passCore018⟩ finalTape018=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=18) (by decide +kernel))

theorem paidFinal019 : finishPass ⟨coreTape019,passCore019⟩ finalTape019=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=19) (by decide +kernel))

theorem paidFinal020 : finishPass ⟨coreTape020,passCore020⟩ finalTape020=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=20) (by decide +kernel))

theorem paidFinal021 : finishPass ⟨coreTape021,passCore021⟩ finalTape021=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=21) (by decide +kernel))

theorem paidFinal022 : finishPass ⟨coreTape022,passCore022⟩ finalTape022=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=22) (by decide +kernel))

theorem paidFinal023 : finishPass ⟨coreTape023,passCore023⟩ finalTape023=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=23) (by decide +kernel))

end DiskCovering.N26.Residual.B16NineDomain
