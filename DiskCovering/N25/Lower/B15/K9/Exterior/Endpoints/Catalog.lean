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

namespace DiskCovering.N25.B15.NineExterior.Endpoints

open Classification AngularFrame AngularRoles

def certified : Fin 23 → {spec : Spec // ∀ {ρ : ℝ} (C : Prepared25 ρ)
    (D : CentralPatchBoundary.Data C.center C.centralBlock) (P : NineCore.Actual.Parameters C)
    (_hB : C.boundary.count=15) (m : Map), Domain C D P m spec → False} := ![
  ⟨Block000.spec, Block000.impossible⟩,
  ⟨Block001.spec, Block001.impossible⟩,
  ⟨Block002.spec, Block002.impossible⟩,
  ⟨Block003.spec, Block003.impossible⟩,
  ⟨Block004.spec, Block004.impossible⟩,
  ⟨Block005.spec, Block005.impossible⟩,
  ⟨Block006.spec, Block006.impossible⟩,
  ⟨Block007.spec, Block007.impossible⟩,
  ⟨Block008.spec, Block008.impossible⟩,
  ⟨Block009.spec, Block009.impossible⟩,
  ⟨Block010.spec, Block010.impossible⟩,
  ⟨Block011.spec, Block011.impossible⟩,
  ⟨Block012.spec, Block012.impossible⟩,
  ⟨Block013.spec, Block013.impossible⟩,
  ⟨Block014.spec, Block014.impossible⟩,
  ⟨Block015.spec, Block015.impossible⟩,
  ⟨Block016.spec, Block016.impossible⟩,
  ⟨Block017.spec, Block017.impossible⟩,
  ⟨Block018.spec, Block018.impossible⟩,
  ⟨Block019.spec, Block019.impossible⟩,
  ⟨Block020.spec, Block020.impossible⟩,
  ⟨Block021.spec, Block021.impossible⟩,
  ⟨Block022.spec, Block022.impossible⟩]

theorem exclude {ρ : ℝ} (C : Prepared25 ρ) (D : CentralPatchBoundary.Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (k : Fin 23) (m : Map) :
    «matches» (certified k).val (PhysicalWord.supporter C D P hB) (NineCore.Actual.actualFaces C D P) m=false := by
  cases h : «matches» (certified k).val (PhysicalWord.supporter C D P hB) (NineCore.Actual.actualFaces C D P) m
  · rfl
  · exact ((certified k).property C D P hB m (domain C D P m hB _ h)).elim

end DiskCovering.N25.B15.NineExterior.Endpoints
