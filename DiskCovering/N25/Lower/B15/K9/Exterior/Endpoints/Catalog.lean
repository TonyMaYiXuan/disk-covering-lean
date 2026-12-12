module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block008
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block009
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block010
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block011
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block012
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block013
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block014
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block015
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block016
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block017
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block018
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block019
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block020
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block021
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Block022

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles

def certified : Fin 23 → {spec : Spec // ∀ {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (_hB : C.boundary.count=15) (m : Map), Domain C D P m spec → False} := (fun k => match k.val with
  | 0 => ⟨Block000.spec, Block000.impossible⟩
  | 1 => ⟨Block001.spec, Block001.impossible⟩
  | 2 => ⟨Block002.spec, Block002.impossible⟩
  | 3 => ⟨Block003.spec, Block003.impossible⟩
  | 4 => ⟨Block004.spec, Block004.impossible⟩
  | 5 => ⟨Block005.spec, Block005.impossible⟩
  | 6 => ⟨Block006.spec, Block006.impossible⟩
  | 7 => ⟨Block007.spec, Block007.impossible⟩
  | 8 => ⟨Block008.spec, Block008.impossible⟩
  | 9 => ⟨Block009.spec, Block009.impossible⟩
  | 10 => ⟨Block010.spec, Block010.impossible⟩
  | 11 => ⟨Block011.spec, Block011.impossible⟩
  | 12 => ⟨Block012.spec, Block012.impossible⟩
  | 13 => ⟨Block013.spec, Block013.impossible⟩
  | 14 => ⟨Block014.spec, Block014.impossible⟩
  | 15 => ⟨Block015.spec, Block015.impossible⟩
  | 16 => ⟨Block016.spec, Block016.impossible⟩
  | 17 => ⟨Block017.spec, Block017.impossible⟩
  | 18 => ⟨Block018.spec, Block018.impossible⟩
  | 19 => ⟨Block019.spec, Block019.impossible⟩
  | 20 => ⟨Block020.spec, Block020.impossible⟩
  | 21 => ⟨Block021.spec, Block021.impossible⟩
  | _ => ⟨Block022.spec, Block022.impossible⟩)

theorem exclude {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (k : Fin 23) (m : Map) :
    «matches» (certified k).val (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (Core.NineCore.Actual.actualFaces C D P) m=false := by
  cases h : «matches» (certified k).val (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (Core.NineCore.Actual.actualFaces C D P) m
  · rfl
  · exact ((certified k).property C D P hB m (domain C D P m hB _ h)).elim

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior
