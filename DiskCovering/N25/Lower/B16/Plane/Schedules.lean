module

public import DiskCovering.N25.Lower.B16.Plane.Block000
public import DiskCovering.N25.Lower.B16.Plane.Block001
public import DiskCovering.N25.Lower.B16.Plane.Block002
public import DiskCovering.N25.Lower.B16.Plane.Block003
public import DiskCovering.N25.Lower.B16.Plane.Block004
public import DiskCovering.N25.Lower.B16.Plane.Block005
public import DiskCovering.N25.Lower.B16.Plane.Block006
public import DiskCovering.N25.Lower.B16.Plane.Block007
public import DiskCovering.N25.Lower.B16.Plane.Block008
public import DiskCovering.N25.Lower.B16.Plane.Block009
public import DiskCovering.N25.Lower.B16.Plane.Block010
public import DiskCovering.N25.Lower.B16.Plane.Block011
public import DiskCovering.N25.Lower.B16.Plane.Block012
public import DiskCovering.N25.Lower.B16.Plane.Block013
public import DiskCovering.N25.Lower.B16.Plane.Block014
public import DiskCovering.N25.Lower.B16.Plane.Block015
public import DiskCovering.N25.Lower.B16.Plane.Block016
public import DiskCovering.N25.Lower.B16.Plane.Block017

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

def schedule0 : Program.Schedule 17 8 1 where
  stage
    | ⟨0, _⟩ => Program.ofBlock 17 8 0 false Block000.rows Block000.block_sound.2.1 Block000.block_sound.2.2
  final := Program.ofBlock 17 8 1 true Block001.rows Block001.block_sound.2.1 Block001.block_sound.2.2

def schedule1 : Program.Schedule 20 3 1 where
  stage
    | ⟨0, _⟩ => Program.ofBlock 20 3 0 false Block002.rows Block002.block_sound.2.1 Block002.block_sound.2.2
  final := Program.ofBlock 20 3 1 true Block003.rows Block003.block_sound.2.1 Block003.block_sound.2.2

def schedule2 : Program.Schedule 17 0 2 where
  stage
    | ⟨0, _⟩ => Program.ofBlock 17 0 0 false Block004.rows Block004.block_sound.2.1 Block004.block_sound.2.2
    | ⟨1, _⟩ => Program.ofBlock 17 0 1 false Block005.rows Block005.block_sound.2.1 Block005.block_sound.2.2
  final := Program.ofBlock 17 0 2 true Block006.rows Block006.block_sound.2.1 Block006.block_sound.2.2

def schedule3 : Program.Schedule 20 8 5 where
  stage
    | ⟨0, _⟩ => Program.ofBlock 20 8 0 false Block007.rows Block007.block_sound.2.1 Block007.block_sound.2.2
    | ⟨1, _⟩ => Program.ofBlock 20 8 1 false Block008.rows Block008.block_sound.2.1 Block008.block_sound.2.2
    | ⟨2, _⟩ => Program.ofBlock 20 8 2 false Block009.rows Block009.block_sound.2.1 Block009.block_sound.2.2
    | ⟨3, _⟩ => Program.ofBlock 20 8 3 false Block010.rows Block010.block_sound.2.1 Block010.block_sound.2.2
    | ⟨4, _⟩ => Program.ofBlock 20 8 4 false Block011.rows Block011.block_sound.2.1 Block011.block_sound.2.2
  final := Program.ofBlock 20 8 5 true Block012.rows Block012.block_sound.2.1 Block012.block_sound.2.2

def schedule4 : Program.Schedule 20 0 4 where
  stage
    | ⟨0, _⟩ => Program.ofBlock 20 0 0 false Block013.rows Block013.block_sound.2.1 Block013.block_sound.2.2
    | ⟨1, _⟩ => Program.ofBlock 20 0 1 false Block014.rows Block014.block_sound.2.1 Block014.block_sound.2.2
    | ⟨2, _⟩ => Program.ofBlock 20 0 2 false Block015.rows Block015.block_sound.2.1 Block015.block_sound.2.2
    | ⟨3, _⟩ => Program.ofBlock 20 0 3 false Block016.rows Block016.block_sound.2.1 Block016.block_sound.2.2
  final := Program.ofBlock 20 0 4 true Block017.rows Block017.block_sound.2.1 Block017.block_sound.2.2

/-- Geometric inputs for the five spatial schedules are tied to the original
central face table and to its true repeated-support mark. -/
def Traced {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : Prop :=
  (P.row=17 ∧ P.repeats=∅ ∧ Nonempty (Program.Realization schedule0)) ∨
  (P.row=20 ∧ P.repeats={3} ∧ Nonempty (Program.Realization schedule1)) ∨
  (P.row=17 ∧ P.repeats={0} ∧ Nonempty (Program.Realization schedule2)) ∨
  (P.row=20 ∧ P.repeats=∅ ∧ Nonempty (Program.Realization schedule3)) ∨
  (P.row=20 ∧ P.repeats={0} ∧ Nonempty (Program.Realization schedule4))

theorem traced_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (h : Traced P) : False := by
  rcases h with ⟨_,_,⟨r⟩⟩ | ⟨_,_,⟨r⟩⟩ | ⟨_,_,⟨r⟩⟩ | ⟨_,_,⟨r⟩⟩ | ⟨_,_,⟨r⟩⟩ <;>
    exact Program.refute r

end DiskCovering.N25.Lower.B16.Plane
