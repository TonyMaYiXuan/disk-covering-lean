module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Block000
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block001
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block002
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block003
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block004
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block005
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block006
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block007
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block008
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block009
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block010
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block011
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block012
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block013
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block014
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block015
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block016
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block017
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block018
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block019
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block020
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block021
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block022
public import DiskCovering.N25.Lower.B15.K8.Annulus.Block023
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block005

@[expose] public section

namespace DiskCovering.N25.B15.EightAnnulus

open NineExterior

/-- Locate the checked row before evaluating its harmonic response. -/
private inductive Address where
  | eightAnnulus000 (i : Fin 12)
  | eightAnnulus001 (i : Fin 12)
  | eightAnnulus002 (i : Fin 12)
  | eightAnnulus003 (i : Fin 12)
  | eightAnnulus004 (i : Fin 12)
  | eightAnnulus005 (i : Fin 12)
  | eightAnnulus006 (i : Fin 12)
  | eightAnnulus007 (i : Fin 12)
  | eightAnnulus008 (i : Fin 12)
  | eightAnnulus009 (i : Fin 12)
  | eightAnnulus010 (i : Fin 12)
  | eightAnnulus011 (i : Fin 12)
  | eightAnnulus012 (i : Fin 12)
  | eightAnnulus013 (i : Fin 12)
  | eightAnnulus014 (i : Fin 12)
  | eightAnnulus015 (i : Fin 12)
  | eightAnnulus016 (i : Fin 12)
  | eightAnnulus017 (i : Fin 12)
  | eightAnnulus018 (i : Fin 12)
  | eightAnnulus019 (i : Fin 12)
  | eightAnnulus020 (i : Fin 12)
  | eightAnnulus021 (i : Fin 12)
  | eightAnnulus022 (i : Fin 12)
  | eightAnnulus023 (i : Fin 8)
  | nineExterior000 (i : Fin 12)
  | nineExterior001 (i : Fin 12)
  | nineExterior002 (i : Fin 12)
  | nineExterior003 (i : Fin 12)
  | nineExterior004 (i : Fin 12)
  | nineExterior005 (i : Fin 12)

private def Address.resolve : Address → {r : Entry // entryCheck r = true}
  | .eightAnnulus000 i => DiskCovering.N25.B15.EightAnnulus.Block000.item i
  | .eightAnnulus001 i => DiskCovering.N25.B15.EightAnnulus.Block001.item i
  | .eightAnnulus002 i => DiskCovering.N25.B15.EightAnnulus.Block002.item i
  | .eightAnnulus003 i => DiskCovering.N25.B15.EightAnnulus.Block003.item i
  | .eightAnnulus004 i => DiskCovering.N25.B15.EightAnnulus.Block004.item i
  | .eightAnnulus005 i => DiskCovering.N25.B15.EightAnnulus.Block005.item i
  | .eightAnnulus006 i => DiskCovering.N25.B15.EightAnnulus.Block006.item i
  | .eightAnnulus007 i => DiskCovering.N25.B15.EightAnnulus.Block007.item i
  | .eightAnnulus008 i => DiskCovering.N25.B15.EightAnnulus.Block008.item i
  | .eightAnnulus009 i => DiskCovering.N25.B15.EightAnnulus.Block009.item i
  | .eightAnnulus010 i => DiskCovering.N25.B15.EightAnnulus.Block010.item i
  | .eightAnnulus011 i => DiskCovering.N25.B15.EightAnnulus.Block011.item i
  | .eightAnnulus012 i => DiskCovering.N25.B15.EightAnnulus.Block012.item i
  | .eightAnnulus013 i => DiskCovering.N25.B15.EightAnnulus.Block013.item i
  | .eightAnnulus014 i => DiskCovering.N25.B15.EightAnnulus.Block014.item i
  | .eightAnnulus015 i => DiskCovering.N25.B15.EightAnnulus.Block015.item i
  | .eightAnnulus016 i => DiskCovering.N25.B15.EightAnnulus.Block016.item i
  | .eightAnnulus017 i => DiskCovering.N25.B15.EightAnnulus.Block017.item i
  | .eightAnnulus018 i => DiskCovering.N25.B15.EightAnnulus.Block018.item i
  | .eightAnnulus019 i => DiskCovering.N25.B15.EightAnnulus.Block019.item i
  | .eightAnnulus020 i => DiskCovering.N25.B15.EightAnnulus.Block020.item i
  | .eightAnnulus021 i => DiskCovering.N25.B15.EightAnnulus.Block021.item i
  | .eightAnnulus022 i => DiskCovering.N25.B15.EightAnnulus.Block022.item i
  | .eightAnnulus023 i => DiskCovering.N25.B15.EightAnnulus.Block023.item i
  | .nineExterior000 i => DiskCovering.N25.B15.NineExterior.Block000.item i
  | .nineExterior001 i => DiskCovering.N25.B15.NineExterior.Block001.item i
  | .nineExterior002 i => DiskCovering.N25.B15.NineExterior.Block002.item i
  | .nineExterior003 i => DiskCovering.N25.B15.NineExterior.Block003.item i
  | .nineExterior004 i => DiskCovering.N25.B15.NineExterior.Block004.item i
  | .nineExterior005 i => DiskCovering.N25.B15.NineExterior.Block005.item i

private def providers00 : List Address := [
  .nineExterior000 8,
  .nineExterior000 9,
  .eightAnnulus000 0,
  .eightAnnulus000 1,
  .eightAnnulus000 2,
  .eightAnnulus000 3,
  .eightAnnulus000 4,
  .eightAnnulus000 5,
  .nineExterior001 11,
  .nineExterior002 1,
  .eightAnnulus000 6,
  .nineExterior002 9,
  .eightAnnulus000 7,
  .eightAnnulus000 8,
  .nineExterior003 5,
  .nineExterior003 9,
  .nineExterior003 11,
  .nineExterior004 1,
  .nineExterior004 2,
  .eightAnnulus000 9,
  .nineExterior004 9,
  .eightAnnulus000 10,
  .eightAnnulus000 11,
  .eightAnnulus001 0,
  .eightAnnulus001 1,
  .eightAnnulus001 2,
  .eightAnnulus001 3,
  .eightAnnulus001 4,
  .eightAnnulus001 5,
  .eightAnnulus001 6,
  .eightAnnulus001 7,
  .eightAnnulus001 8,
  .nineExterior001 6,
  .eightAnnulus001 9,
  .eightAnnulus001 10,
  .eightAnnulus001 11,
  .eightAnnulus002 0,
  .eightAnnulus002 1,
  .eightAnnulus002 2,
  .eightAnnulus002 3,
  .eightAnnulus002 4,
  .eightAnnulus002 5,
  .eightAnnulus002 6,
  .eightAnnulus002 7,
  .eightAnnulus002 8,
  .nineExterior004 8,
  .eightAnnulus002 9,
  .eightAnnulus002 10,
  .eightAnnulus002 11,
  .nineExterior004 11]

private theorem providers00_length : providers00.length = 50 := rfl

private def providers01 : List Address := [
  .eightAnnulus003 0,
  .eightAnnulus003 1,
  .eightAnnulus003 2,
  .eightAnnulus003 3,
  .eightAnnulus003 4,
  .eightAnnulus003 5,
  .eightAnnulus003 6,
  .eightAnnulus003 7,
  .eightAnnulus003 8,
  .nineExterior003 3,
  .nineExterior005 3,
  .nineExterior005 5,
  .nineExterior003 0,
  .nineExterior003 1,
  .eightAnnulus003 9,
  .eightAnnulus003 10,
  .eightAnnulus003 11,
  .eightAnnulus004 0,
  .eightAnnulus004 1,
  .eightAnnulus004 2,
  .eightAnnulus004 3,
  .nineExterior005 4,
  .nineExterior004 5,
  .nineExterior004 4,
  .nineExterior005 1,
  .nineExterior004 3,
  .nineExterior001 4,
  .nineExterior001 7,
  .nineExterior001 9,
  .nineExterior005 2,
  .nineExterior003 6,
  .nineExterior004 6,
  .nineExterior004 7,
  .nineExterior001 3,
  .nineExterior001 8,
  .nineExterior003 10,
  .nineExterior005 0,
  .nineExterior001 5,
  .eightAnnulus004 4,
  .eightAnnulus004 5,
  .eightAnnulus004 6,
  .eightAnnulus004 7,
  .eightAnnulus004 8,
  .eightAnnulus004 9,
  .eightAnnulus004 10,
  .nineExterior000 10,
  .nineExterior004 10,
  .eightAnnulus004 11,
  .nineExterior001 1,
  .nineExterior001 0]

private theorem providers01_length : providers01.length = 50 := rfl

private def providers02 : List Address := [
  .nineExterior001 2,
  .nineExterior000 11,
  .nineExterior002 7,
  .nineExterior002 8,
  .nineExterior002 4,
  .nineExterior003 4,
  .nineExterior003 8,
  .nineExterior004 0,
  .nineExterior001 10,
  .nineExterior002 3,
  .eightAnnulus005 0,
  .eightAnnulus005 1,
  .eightAnnulus005 2,
  .eightAnnulus005 3,
  .eightAnnulus005 4,
  .eightAnnulus005 5,
  .eightAnnulus005 6,
  .eightAnnulus005 7,
  .eightAnnulus005 8,
  .eightAnnulus005 9,
  .nineExterior002 2,
  .eightAnnulus005 10,
  .eightAnnulus005 11,
  .eightAnnulus006 0,
  .eightAnnulus006 1,
  .eightAnnulus006 2,
  .eightAnnulus006 3,
  .nineExterior003 7,
  .nineExterior002 11,
  .nineExterior003 2,
  .nineExterior002 10,
  .nineExterior002 5,
  .nineExterior002 0,
  .nineExterior002 6,
  .eightAnnulus006 4,
  .eightAnnulus006 5,
  .eightAnnulus006 6,
  .eightAnnulus006 7,
  .eightAnnulus006 8,
  .eightAnnulus006 9,
  .eightAnnulus006 10,
  .eightAnnulus006 11,
  .eightAnnulus007 0,
  .eightAnnulus007 1,
  .eightAnnulus007 2,
  .eightAnnulus007 3,
  .eightAnnulus007 4,
  .eightAnnulus007 5,
  .eightAnnulus007 6,
  .eightAnnulus007 7]

private theorem providers02_length : providers02.length = 50 := rfl

private def providers03 : List Address := [
  .eightAnnulus007 8,
  .eightAnnulus007 9,
  .eightAnnulus007 10,
  .eightAnnulus007 11,
  .eightAnnulus008 0,
  .eightAnnulus008 1,
  .eightAnnulus008 2,
  .eightAnnulus008 3,
  .eightAnnulus008 4,
  .eightAnnulus008 5,
  .eightAnnulus008 6,
  .eightAnnulus008 7,
  .eightAnnulus008 8,
  .eightAnnulus008 9,
  .eightAnnulus008 10,
  .eightAnnulus008 11,
  .eightAnnulus009 0,
  .eightAnnulus009 1,
  .eightAnnulus009 2,
  .eightAnnulus009 3,
  .eightAnnulus009 4,
  .eightAnnulus009 5,
  .eightAnnulus009 6,
  .eightAnnulus009 7,
  .eightAnnulus009 8,
  .eightAnnulus009 9,
  .eightAnnulus009 10,
  .eightAnnulus009 11,
  .eightAnnulus010 0,
  .eightAnnulus010 1,
  .eightAnnulus010 2,
  .eightAnnulus010 3,
  .eightAnnulus010 4,
  .eightAnnulus010 5,
  .eightAnnulus010 6,
  .eightAnnulus010 7,
  .eightAnnulus010 8,
  .eightAnnulus010 9,
  .eightAnnulus010 10,
  .eightAnnulus010 11,
  .eightAnnulus011 0,
  .eightAnnulus011 1,
  .eightAnnulus011 2,
  .eightAnnulus011 3,
  .eightAnnulus011 4,
  .eightAnnulus011 5,
  .eightAnnulus011 6,
  .eightAnnulus011 7,
  .eightAnnulus011 8,
  .eightAnnulus011 9]

private theorem providers03_length : providers03.length = 50 := rfl

private def providers04 : List Address := [
  .eightAnnulus011 10,
  .eightAnnulus011 11,
  .eightAnnulus012 0,
  .eightAnnulus012 1,
  .eightAnnulus012 2,
  .eightAnnulus012 3,
  .eightAnnulus012 4,
  .eightAnnulus012 5,
  .eightAnnulus012 6,
  .eightAnnulus012 7,
  .eightAnnulus012 8,
  .eightAnnulus012 9,
  .eightAnnulus012 10,
  .eightAnnulus012 11,
  .eightAnnulus013 0,
  .eightAnnulus013 1,
  .eightAnnulus013 2,
  .eightAnnulus013 3,
  .eightAnnulus013 4,
  .eightAnnulus013 5,
  .eightAnnulus013 6,
  .eightAnnulus013 7,
  .eightAnnulus013 8,
  .eightAnnulus013 9,
  .eightAnnulus013 10,
  .eightAnnulus013 11,
  .eightAnnulus014 0,
  .eightAnnulus014 1,
  .eightAnnulus014 2,
  .eightAnnulus014 3,
  .eightAnnulus014 4,
  .eightAnnulus014 5,
  .eightAnnulus014 6,
  .eightAnnulus014 7,
  .eightAnnulus014 8,
  .eightAnnulus014 9,
  .eightAnnulus014 10,
  .eightAnnulus014 11,
  .eightAnnulus015 0,
  .eightAnnulus015 1,
  .eightAnnulus015 2,
  .eightAnnulus015 3,
  .eightAnnulus015 4,
  .eightAnnulus015 5,
  .eightAnnulus015 6,
  .eightAnnulus015 7,
  .eightAnnulus015 8,
  .eightAnnulus015 9,
  .eightAnnulus015 10,
  .eightAnnulus015 11]

private theorem providers04_length : providers04.length = 50 := rfl

private def providers05 : List Address := [
  .eightAnnulus016 0,
  .eightAnnulus016 1,
  .eightAnnulus016 2,
  .eightAnnulus016 3,
  .eightAnnulus016 4,
  .eightAnnulus016 5,
  .eightAnnulus016 6,
  .eightAnnulus016 7,
  .eightAnnulus016 8,
  .eightAnnulus016 9,
  .eightAnnulus016 10,
  .eightAnnulus016 11,
  .eightAnnulus017 0,
  .eightAnnulus017 1,
  .eightAnnulus017 2,
  .eightAnnulus017 3,
  .eightAnnulus017 4,
  .eightAnnulus017 5,
  .eightAnnulus017 6,
  .eightAnnulus017 7,
  .eightAnnulus017 8,
  .eightAnnulus017 9,
  .eightAnnulus017 10,
  .eightAnnulus017 11,
  .eightAnnulus018 0,
  .eightAnnulus018 1,
  .eightAnnulus018 2,
  .eightAnnulus018 3,
  .eightAnnulus018 4,
  .eightAnnulus018 5,
  .eightAnnulus018 6,
  .eightAnnulus018 7,
  .eightAnnulus018 8,
  .eightAnnulus018 9,
  .eightAnnulus018 10,
  .eightAnnulus018 11,
  .eightAnnulus019 0,
  .eightAnnulus019 1,
  .eightAnnulus019 2,
  .eightAnnulus019 3,
  .eightAnnulus019 4,
  .eightAnnulus019 5,
  .eightAnnulus019 6,
  .eightAnnulus019 7,
  .eightAnnulus019 8,
  .eightAnnulus019 9,
  .eightAnnulus019 10,
  .eightAnnulus019 11,
  .eightAnnulus020 0,
  .eightAnnulus020 1]

private theorem providers05_length : providers05.length = 50 := rfl

private def providers06 : List Address := [
  .eightAnnulus020 2,
  .eightAnnulus020 3,
  .eightAnnulus020 4,
  .eightAnnulus020 5,
  .eightAnnulus020 6,
  .eightAnnulus020 7,
  .eightAnnulus020 8,
  .eightAnnulus020 9,
  .eightAnnulus020 10,
  .eightAnnulus020 11,
  .eightAnnulus021 0,
  .eightAnnulus021 1,
  .eightAnnulus021 2,
  .eightAnnulus021 3,
  .eightAnnulus021 4,
  .eightAnnulus021 5,
  .eightAnnulus021 6,
  .eightAnnulus021 7,
  .eightAnnulus021 8,
  .eightAnnulus021 9,
  .eightAnnulus021 10,
  .eightAnnulus021 11,
  .eightAnnulus022 0,
  .eightAnnulus022 1,
  .eightAnnulus022 2,
  .eightAnnulus022 3,
  .eightAnnulus022 4,
  .eightAnnulus022 5,
  .eightAnnulus022 6,
  .eightAnnulus022 7,
  .eightAnnulus022 8,
  .eightAnnulus022 9,
  .eightAnnulus022 10,
  .eightAnnulus022 11,
  .eightAnnulus023 0,
  .eightAnnulus023 1,
  .eightAnnulus023 2,
  .eightAnnulus023 3,
  .eightAnnulus023 4,
  .eightAnnulus023 5,
  .eightAnnulus023 6,
  .eightAnnulus023 7]

private theorem providers06_length : providers06.length = 42 := rfl

private def addressTable : Array Address := ([providers00, providers01, providers02, providers03, providers04, providers05, providers06] : List (List Address)).flatten.toArray

private theorem addressTable_size : addressTable.size = 342 := by
  simp only [addressTable, List.size_toArray, List.length_flatten, List.map_cons, List.map_nil,
    providers00_length, providers01_length, providers02_length, providers03_length, providers04_length, providers05_length, providers06_length,
    List.sum_cons, List.sum_nil]
  rfl

@[no_expose] def catalog (k : Fin 342) : {r : Entry // entryCheck r = true} :=
  Address.resolve (addressTable[k.val]'(addressTable_size.symm ▸ k.isLt))

private theorem catalog_eq_mapped (k : Fin 342) :
    catalog k = (addressTable.map Address.resolve)[k.val]'(by
      rw [Array.size_map, addressTable_size]
      exact k.isLt) := by
  simp only [catalog, Array.getElem_map]

attribute [irreducible] addressTable catalog

end DiskCovering.N25.B15.EightAnnulus
