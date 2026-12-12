module

public import DiskCovering.N25.Lower.B16.Plane.Entrance.Block000
public import DiskCovering.N25.Lower.B16.Plane.Entrance.Block001
public import DiskCovering.N25.Lower.B16.Plane.Entrance.Block002
public import DiskCovering.N25.Lower.B16.Plane.Radial.Catalog

@[expose] public section

/-! The three advanced contraction programs begin with their own actual
angular windows, original core injection and deep-neighbour mean gauge. -/

namespace DiskCovering.N25.Lower.B16.Plane.Entrance
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB)

inductive Family where
  | seventeen
  | distinct
  | paired
  deriving DecidableEq, Repr

def Family.core : Family → DiskCovering.N25.Lower.B16.Roles.Row
  | .seventeen => 17
  | .distinct | .paired => 20

def Family.repeated : Family → Finset (Fin 8)
  | .distinct => ∅
  | .seventeen | .paired => {0}

def Family.gauge : Family → Finset (Fin 16)
  | .seventeen => Block000.marks
  | .distinct => Block001.marks
  | .paired => Block002.marks

def Family.window : Family → Fin 16 → ℚ × ℚ
  | .seventeen => Block000.window
  | .distinct => Block001.window
  | .paired => Block002.window

structure Chart (f : Family) where
  frame : DiskCovering.N25.Lower.B16.Plane.Source P f.gauge
  core : P.row=f.core
  marked : P.repeats=f.repeated
  inside : ∀ h : Fin 16,
    theta P f.gauge h.val∈Set.Icc (((f.window h).1:ℚ):ℝ) (((f.window h).2:ℚ):ℝ)

theorem chart (f : Family) (key : P.row=f.core) (mark : P.repeats=f.repeated) :
    Nonempty (Chart P f) := by
  obtain ⟨frame⟩:=DiskCovering.N25.Lower.B16.Plane.actual P f.gauge
  refine ⟨⟨frame,key,mark,?_⟩⟩
  cases f with
  | seventeen => exact Block000.physical P key mark
  | distinct => exact Block001.physical P key mark
  | paired => exact Block002.physical P key mark

theorem shell_support (i : Fin 8) (before : Bool) (k : Fin 112) :
    let d:=DiskCovering.N25.Lower.B16.Plane.Radial.entry k
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i before)+
      (d.turnPrice:ℝ)*P.endpointHalf i before≤P.endpointRadius i := by
  have nonnegative : ∀ j : Fin 112,0≤(DiskCovering.N25.Lower.B16.Plane.Radial.entry j).turnPrice := by decide +kernel
  exact DiskCovering.N25.Lower.B16.Plane.Short.shell_plane P i before _ (DiskCovering.N25.Lower.B16.Plane.Radial.checked k) (nonnegative k)

theorem witness_support (i : Fin 8) (k : Fin 112) :
    let d:=DiskCovering.N25.Lower.B16.Plane.Radial.entry k
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc i+1≤length (P.outside i).witness/U :=
  DiskCovering.N25.Lower.B16.Plane.Short.witness_plane P i _ (DiskCovering.N25.Lower.B16.Plane.Radial.checked k)

end DiskCovering.N25.Lower.B16.Plane.Entrance
