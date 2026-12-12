module

public import DiskCovering.Geometry.Rod.MeshCertificate
public import DiskCovering.N15.Root.SystemData

@[expose] public section

/-! Actual mesh rewrite and rational slack witnesses, generated exclusively
from the supplied source root box.  Every geometric comparison is rechecked
by the rational-interval checker in `Upper.IntervalCertificate`. -/
namespace DiskCovering.N15.Upper
open Geometry.Basic (length)
open Geometry.Rod.MeshCertificate

def initialFaces : List Geometry.Rod.MeshCertificate.Face := [
  ⟨0, 1, 2⟩,
  ⟨0, 2, 3⟩,
  ⟨0, 3, 4⟩,
  ⟨0, 4, 5⟩,
  ⟨0, 5, 6⟩,
  ⟨0, 6, 7⟩,
  ⟨0, 7, 8⟩,
  ⟨0, 8, 9⟩,
  ⟨0, 9, 10⟩]

def meshSteps : List Step := [
  .insert 0 6 7 25,
  .insert 0 8 9 21,
  .insert 0 7 8 11,
  .insert 0 5 6 24,
  .insert 5 6 24 17,
  .insert 0 4 5 16,
  .insert 0 2 3 14,
  .insert 7 8 11 19,
  .insert 6 7 25 18,
  .insert 0 5 24 22,
  .insert 0 3 4 15,
  .insert 0 1 2 12,
  .insert 0 4 16 23,
  .insert 8 9 21 20,
  .insert 0 2 14 13,
  .flip 0 11 8 21,
  .flip 0 21 9 10,
  .flip 0 11 21 10,
  .flip 0 12 2 13,
  .flip 2 13 12 1,
  .flip 0 12 13 14,
  .flip 0 12 14 3,
  .flip 0 12 3 15,
  .flip 0 12 15 4,
  .flip 0 12 4 23,
  .flip 0 12 23 16,
  .flip 0 12 16 5,
  .flip 0 12 5 22,
  .flip 0 24 6 25,
  .flip 0 22 24 25,
  .flip 0 12 22 25,
  .flip 0 25 7 11,
  .flip 0 12 25 11,
  .flip 3 15 12 14,
  .flip 4 23 12 15,
  .flip 4 16 23 15,
  .flip 5 17 24 22,
  .flip 5 17 22 12,
  .flip 5 17 12 16,
  .flip 6 18 25 24,
  .flip 6 18 24 17,
  .flip 7 19 11 25,
  .flip 7 19 25 18,
  .flip 8 20 21 11,
  .flip 8 20 11 19,
  .flip 12 22 25 11,
  .flip 11 19 20 21,
  .flip 11 25 19 21,
  .flip 12 13 14 15,
  .flip 12 13 15 23,
  .flip 12 16 17 22,
  .flip 12 23 16 22,
  .flip 12 13 23 22,
  .flip 13 14 15 23,
  .flip 17 24 22 16,
  .flip 16 24 22 23,
  .flip 18 19 25 24,
  .flip 19 20 21 25]

def finalFaces : List Geometry.Rod.MeshCertificate.Face := [
  ⟨5, 6, 17⟩,
  ⟨4, 5, 16⟩,
  ⟨2, 3, 14⟩,
  ⟨7, 8, 19⟩,
  ⟨6, 7, 18⟩,
  ⟨3, 4, 15⟩,
  ⟨0, 1, 12⟩,
  ⟨8, 9, 20⟩,
  ⟨9, 21, 20⟩,
  ⟨2, 14, 13⟩,
  ⟨9, 10, 21⟩,
  ⟨0, 11, 10⟩,
  ⟨10, 11, 21⟩,
  ⟨1, 2, 13⟩,
  ⟨1, 13, 12⟩,
  ⟨22, 24, 25⟩,
  ⟨0, 12, 11⟩,
  ⟨3, 15, 14⟩,
  ⟨4, 16, 15⟩,
  ⟨15, 16, 23⟩,
  ⟨5, 17, 16⟩,
  ⟨6, 18, 17⟩,
  ⟨17, 18, 24⟩,
  ⟨7, 19, 18⟩,
  ⟨8, 20, 19⟩,
  ⟨11, 12, 22⟩,
  ⟨11, 22, 25⟩,
  ⟨11, 25, 21⟩,
  ⟨12, 13, 22⟩,
  ⟨13, 23, 22⟩,
  ⟨13, 14, 23⟩,
  ⟨14, 15, 23⟩,
  ⟨16, 17, 24⟩,
  ⟨16, 24, 23⟩,
  ⟨22, 23, 24⟩,
  ⟨18, 19, 24⟩,
  ⟨19, 25, 24⟩,
  ⟨19, 20, 25⟩,
  ⟨20, 21, 25⟩]

def slackWitnesses : List ((ℕ × ℕ × ℕ) × (ℚ × ℚ)) := [
  ((4, 5, 12), ((-363234839779 / 1000000000000 : ℚ), (96959150997 / 200000000000 : ℚ))),
  ((5, 6, 13), ((-277647301113 / 500000000000 : ℚ), (1022070231 / 15625000000 : ℚ))),
  ((7, 8, 13), ((-404518226227 / 1000000000000 : ℚ), (-385999863193 / 1000000000000 : ℚ))),
  ((8, 9, 14), ((1027592233 / 1000000000000 : ℚ), (-605776705507 / 1000000000000 : ℚ)))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem mesh_run : run meshSteps initialFaces = finalFaces := by decide

theorem finalFaces_length : finalFaces.length = 39 := by decide

theorem slackWitnesses_length : slackWitnesses.length = 4 := by decide

end DiskCovering.N15.Upper
