module

public import DiskCovering.N24.Lower.B13.DecorationChecks
meta import DiskCovering.N24.Lower.B13.DecorationChecks

@[expose] public section

namespace DiskCovering.N24.Lower.B13.Decorations.Block000
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 0
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 0≤j.val) (hi : j.val<48) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-0) (List.mem_range.mpr (by omega))
  have eq : 0+(j.val-0)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block000

namespace DiskCovering.N24.Lower.B13.Decorations.Block001
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 48
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 48≤j.val) (hi : j.val<96) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-48) (List.mem_range.mpr (by omega))
  have eq : 48+(j.val-48)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block001

namespace DiskCovering.N24.Lower.B13.Decorations.Block002
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 96
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 96≤j.val) (hi : j.val<144) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-96) (List.mem_range.mpr (by omega))
  have eq : 96+(j.val-96)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block002

namespace DiskCovering.N24.Lower.B13.Decorations.Block003
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 144
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 144≤j.val) (hi : j.val<192) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-144) (List.mem_range.mpr (by omega))
  have eq : 144+(j.val-144)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block003

namespace DiskCovering.N24.Lower.B13.Decorations.Block004
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 192
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 192≤j.val) (hi : j.val<240) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-192) (List.mem_range.mpr (by omega))
  have eq : 192+(j.val-192)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block004

namespace DiskCovering.N24.Lower.B13.Decorations.Block005
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 240
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 240≤j.val) (hi : j.val<288) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-240) (List.mem_range.mpr (by omega))
  have eq : 240+(j.val-240)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block005

namespace DiskCovering.N24.Lower.B13.Decorations.Block006
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 288
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 288≤j.val) (hi : j.val<336) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-288) (List.mem_range.mpr (by omega))
  have eq : 288+(j.val-288)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block006

namespace DiskCovering.N24.Lower.B13.Decorations.Block007
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 336
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 336≤j.val) (hi : j.val<384) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-336) (List.mem_range.mpr (by omega))
  have eq : 336+(j.val-336)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block007

namespace DiskCovering.N24.Lower.B13.Decorations.Block008
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 384
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 384≤j.val) (hi : j.val<432) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-384) (List.mem_range.mpr (by omega))
  have eq : 384+(j.val-384)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block008

namespace DiskCovering.N24.Lower.B13.Decorations.Block009
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 432
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 432≤j.val) (hi : j.val<480) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-432) (List.mem_range.mpr (by omega))
  have eq : 432+(j.val-432)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block009

namespace DiskCovering.N24.Lower.B13.Decorations.Block010
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 480
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 480≤j.val) (hi : j.val<528) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-480) (List.mem_range.mpr (by omega))
  have eq : 480+(j.val-480)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block010

namespace DiskCovering.N24.Lower.B13.Decorations.Block011
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 528
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 528≤j.val) (hi : j.val<576) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-528) (List.mem_range.mpr (by omega))
  have eq : 528+(j.val-528)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block011

namespace DiskCovering.N24.Lower.B13.Decorations.Block012
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 576
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 576≤j.val) (hi : j.val<624) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-576) (List.mem_range.mpr (by omega))
  have eq : 576+(j.val-576)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block012

namespace DiskCovering.N24.Lower.B13.Decorations.Block013
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 624
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 624≤j.val) (hi : j.val<672) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-624) (List.mem_range.mpr (by omega))
  have eq : 624+(j.val-624)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block013

namespace DiskCovering.N24.Lower.B13.Decorations.Block014
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 672
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 672≤j.val) (hi : j.val<720) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-672) (List.mem_range.mpr (by omega))
  have eq : 672+(j.val-672)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block014

namespace DiskCovering.N24.Lower.B13.Decorations.Block015
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 720
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 720≤j.val) (hi : j.val<768) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-720) (List.mem_range.mpr (by omega))
  have eq : 720+(j.val-720)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block015

namespace DiskCovering.N24.Lower.B13.Decorations.Block016
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 768
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 768≤j.val) (hi : j.val<816) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-768) (List.mem_range.mpr (by omega))
  have eq : 768+(j.val-768)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block016

namespace DiskCovering.N24.Lower.B13.Decorations.Block017
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 816
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 816≤j.val) (hi : j.val<864) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-816) (List.mem_range.mpr (by omega))
  have eq : 816+(j.val-816)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block017

namespace DiskCovering.N24.Lower.B13.Decorations.Block018
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 864
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 864≤j.val) (hi : j.val<912) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-864) (List.mem_range.mpr (by omega))
  have eq : 864+(j.val-864)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block018

namespace DiskCovering.N24.Lower.B13.Decorations.Block019
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 912
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 912≤j.val) (hi : j.val<960) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-912) (List.mem_range.mpr (by omega))
  have eq : 912+(j.val-912)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block019

namespace DiskCovering.N24.Lower.B13.Decorations.Block020
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 960
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 960≤j.val) (hi : j.val<1008) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-960) (List.mem_range.mpr (by omega))
  have eq : 960+(j.val-960)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block020

namespace DiskCovering.N24.Lower.B13.Decorations.Block021
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1008
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1008≤j.val) (hi : j.val<1056) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1008) (List.mem_range.mpr (by omega))
  have eq : 1008+(j.val-1008)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block021

namespace DiskCovering.N24.Lower.B13.Decorations.Block022
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1056
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1056≤j.val) (hi : j.val<1104) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1056) (List.mem_range.mpr (by omega))
  have eq : 1056+(j.val-1056)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block022

namespace DiskCovering.N24.Lower.B13.Decorations.Block023
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1104
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1104≤j.val) (hi : j.val<1152) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1104) (List.mem_range.mpr (by omega))
  have eq : 1104+(j.val-1104)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block023

namespace DiskCovering.N24.Lower.B13.Decorations.Block024
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1152
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1152≤j.val) (hi : j.val<1200) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1152) (List.mem_range.mpr (by omega))
  have eq : 1152+(j.val-1152)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block024

namespace DiskCovering.N24.Lower.B13.Decorations.Block025
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1200
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1200≤j.val) (hi : j.val<1248) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1200) (List.mem_range.mpr (by omega))
  have eq : 1200+(j.val-1200)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block025

namespace DiskCovering.N24.Lower.B13.Decorations.Block026
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1248
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1248≤j.val) (hi : j.val<1296) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1248) (List.mem_range.mpr (by omega))
  have eq : 1248+(j.val-1248)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block026

namespace DiskCovering.N24.Lower.B13.Decorations.Block027
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1296
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1296≤j.val) (hi : j.val<1344) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1296) (List.mem_range.mpr (by omega))
  have eq : 1296+(j.val-1296)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block027

namespace DiskCovering.N24.Lower.B13.Decorations.Block028
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1344
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1344≤j.val) (hi : j.val<1392) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1344) (List.mem_range.mpr (by omega))
  have eq : 1344+(j.val-1344)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block028

namespace DiskCovering.N24.Lower.B13.Decorations.Block029
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1392
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1392≤j.val) (hi : j.val<1440) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1392) (List.mem_range.mpr (by omega))
  have eq : 1392+(j.val-1392)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block029

namespace DiskCovering.N24.Lower.B13.Decorations.Block030
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1440
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1440≤j.val) (hi : j.val<1488) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1440) (List.mem_range.mpr (by omega))
  have eq : 1440+(j.val-1440)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block030

namespace DiskCovering.N24.Lower.B13.Decorations.Block031
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1488
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1488≤j.val) (hi : j.val<1536) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1488) (List.mem_range.mpr (by omega))
  have eq : 1488+(j.val-1488)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block031

namespace DiskCovering.N24.Lower.B13.Decorations.Block032
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1536
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1536≤j.val) (hi : j.val<1584) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1536) (List.mem_range.mpr (by omega))
  have eq : 1536+(j.val-1536)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block032

namespace DiskCovering.N24.Lower.B13.Decorations.Block033
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1584
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1584≤j.val) (hi : j.val<1632) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1584) (List.mem_range.mpr (by omega))
  have eq : 1584+(j.val-1584)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block033

namespace DiskCovering.N24.Lower.B13.Decorations.Block034
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1632
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1632≤j.val) (hi : j.val<1680) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1632) (List.mem_range.mpr (by omega))
  have eq : 1632+(j.val-1632)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block034

namespace DiskCovering.N24.Lower.B13.Decorations.Block035
open DiskCovering.N24.Lower.B13.DecorationChecks

def start : Nat := 1680
theorem accepted : (List.range 48).all (fun j=>testedAt (start+j))=true := by native_decide
theorem allCases (j : Fin 1728) (lo : 1680≤j.val) (_hi : j.val<1728) : tested j=true := by
  have h:=List.all_eq_true.mp accepted (j.val-1680) (List.mem_range.mpr (by omega))
  have eq : 1680+(j.val-1680)=j.val := by omega
  simpa only [start,eq,testedAt,dite_eq_left j.isLt] using h
attribute [irreducible] start
end DiskCovering.N24.Lower.B13.Decorations.Block035

namespace DiskCovering.N24.Lower.B13.Decorations
open DiskCovering.N24.Lower.B13.DecorationChecks

theorem accepted (k : Fin 1728) : tested k=true := by
  by_cases h0 : k.val<48
  · exact Block000.allCases k (by omega) h0
  by_cases h1 : k.val<96
  · exact Block001.allCases k (by omega) h1
  by_cases h2 : k.val<144
  · exact Block002.allCases k (by omega) h2
  by_cases h3 : k.val<192
  · exact Block003.allCases k (by omega) h3
  by_cases h4 : k.val<240
  · exact Block004.allCases k (by omega) h4
  by_cases h5 : k.val<288
  · exact Block005.allCases k (by omega) h5
  by_cases h6 : k.val<336
  · exact Block006.allCases k (by omega) h6
  by_cases h7 : k.val<384
  · exact Block007.allCases k (by omega) h7
  by_cases h8 : k.val<432
  · exact Block008.allCases k (by omega) h8
  by_cases h9 : k.val<480
  · exact Block009.allCases k (by omega) h9
  by_cases h10 : k.val<528
  · exact Block010.allCases k (by omega) h10
  by_cases h11 : k.val<576
  · exact Block011.allCases k (by omega) h11
  by_cases h12 : k.val<624
  · exact Block012.allCases k (by omega) h12
  by_cases h13 : k.val<672
  · exact Block013.allCases k (by omega) h13
  by_cases h14 : k.val<720
  · exact Block014.allCases k (by omega) h14
  by_cases h15 : k.val<768
  · exact Block015.allCases k (by omega) h15
  by_cases h16 : k.val<816
  · exact Block016.allCases k (by omega) h16
  by_cases h17 : k.val<864
  · exact Block017.allCases k (by omega) h17
  by_cases h18 : k.val<912
  · exact Block018.allCases k (by omega) h18
  by_cases h19 : k.val<960
  · exact Block019.allCases k (by omega) h19
  by_cases h20 : k.val<1008
  · exact Block020.allCases k (by omega) h20
  by_cases h21 : k.val<1056
  · exact Block021.allCases k (by omega) h21
  by_cases h22 : k.val<1104
  · exact Block022.allCases k (by omega) h22
  by_cases h23 : k.val<1152
  · exact Block023.allCases k (by omega) h23
  by_cases h24 : k.val<1200
  · exact Block024.allCases k (by omega) h24
  by_cases h25 : k.val<1248
  · exact Block025.allCases k (by omega) h25
  by_cases h26 : k.val<1296
  · exact Block026.allCases k (by omega) h26
  by_cases h27 : k.val<1344
  · exact Block027.allCases k (by omega) h27
  by_cases h28 : k.val<1392
  · exact Block028.allCases k (by omega) h28
  by_cases h29 : k.val<1440
  · exact Block029.allCases k (by omega) h29
  by_cases h30 : k.val<1488
  · exact Block030.allCases k (by omega) h30
  by_cases h31 : k.val<1536
  · exact Block031.allCases k (by omega) h31
  by_cases h32 : k.val<1584
  · exact Block032.allCases k (by omega) h32
  by_cases h33 : k.val<1632
  · exact Block033.allCases k (by omega) h33
  by_cases h34 : k.val<1680
  · exact Block034.allCases k (by omega) h34
  exact Block035.allCases k (by omega) k.isLt

end DiskCovering.N24.Lower.B13.Decorations
