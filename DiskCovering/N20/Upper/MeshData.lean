module

public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! A new finite rewrite certificate for the actual 51-face covering mesh.
The source mesh is exactly the supplied 13 boundary triangles, 13 transition
triangles and 25 center faces.  Its reduction to the q₀ fan is reversed here,
so the shared MeshCertificate.run_sound transports coverage forward. -/

namespace DiskCovering.N20.Upper.MeshData

open Geometry.Rod.MeshCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sourceSha256 : String := "6f9e9a93278a7eb246342d15594a268ed176d9e5b4a9d7bbe03009526a23bd4b"

def initial : List Face := [
  ⟨0, 1, 2⟩,
  ⟨0, 2, 3⟩,
  ⟨0, 3, 4⟩,
  ⟨0, 4, 5⟩,
  ⟨0, 5, 6⟩,
  ⟨0, 6, 7⟩,
  ⟨0, 7, 8⟩,
  ⟨0, 8, 9⟩,
  ⟨0, 9, 10⟩,
  ⟨0, 10, 11⟩,
  ⟨0, 11, 12⟩]

def sourceFaces : List Face := [
  ⟨0, 13, 12⟩,
  ⟨0, 14, 13⟩,
  ⟨0, 1, 14⟩,
  ⟨1, 15, 14⟩,
  ⟨1, 2, 15⟩,
  ⟨2, 16, 15⟩,
  ⟨2, 3, 16⟩,
  ⟨3, 17, 16⟩,
  ⟨3, 4, 17⟩,
  ⟨4, 18, 17⟩,
  ⟨4, 5, 18⟩,
  ⟨5, 19, 18⟩,
  ⟨5, 6, 19⟩,
  ⟨6, 20, 19⟩,
  ⟨6, 7, 20⟩,
  ⟨7, 21, 20⟩,
  ⟨7, 8, 21⟩,
  ⟨8, 22, 21⟩,
  ⟨8, 9, 22⟩,
  ⟨9, 23, 22⟩,
  ⟨9, 10, 23⟩,
  ⟨10, 24, 23⟩,
  ⟨10, 11, 24⟩,
  ⟨11, 25, 24⟩,
  ⟨11, 12, 25⟩,
  ⟨12, 13, 25⟩,
  ⟨13, 14, 29⟩,
  ⟨13, 28, 25⟩,
  ⟨13, 29, 28⟩,
  ⟨14, 15, 29⟩,
  ⟨15, 16, 29⟩,
  ⟨16, 17, 30⟩,
  ⟨16, 30, 29⟩,
  ⟨17, 18, 30⟩,
  ⟨18, 19, 31⟩,
  ⟨18, 31, 30⟩,
  ⟨19, 20, 31⟩,
  ⟨20, 21, 32⟩,
  ⟨20, 32, 31⟩,
  ⟨21, 22, 32⟩,
  ⟨22, 23, 27⟩,
  ⟨22, 27, 32⟩,
  ⟨23, 24, 27⟩,
  ⟨24, 25, 28⟩,
  ⟨24, 28, 27⟩,
  ⟨26, 27, 28⟩,
  ⟨26, 32, 27⟩,
  ⟨26, 28, 29⟩,
  ⟨26, 29, 30⟩,
  ⟨26, 30, 31⟩,
  ⟨26, 31, 32⟩]

def finalFaces : List Face := [
  ⟨1, 2, 15⟩,
  ⟨10, 11, 24⟩,
  ⟨6, 7, 20⟩,
  ⟨5, 6, 19⟩,
  ⟨6, 20, 19⟩,
  ⟨2, 16, 15⟩,
  ⟨2, 3, 16⟩,
  ⟨20, 32, 31⟩,
  ⟨19, 20, 31⟩,
  ⟨15, 16, 29⟩,
  ⟨16, 30, 29⟩,
  ⟨26, 30, 31⟩,
  ⟨26, 31, 32⟩,
  ⟨26, 29, 30⟩,
  ⟨26, 28, 29⟩,
  ⟨9, 10, 23⟩,
  ⟨10, 24, 23⟩,
  ⟨26, 32, 27⟩,
  ⟨24, 28, 27⟩,
  ⟨26, 27, 28⟩,
  ⟨23, 24, 27⟩,
  ⟨13, 29, 28⟩,
  ⟨0, 13, 12⟩,
  ⟨11, 12, 25⟩,
  ⟨11, 25, 24⟩,
  ⟨24, 25, 28⟩,
  ⟨12, 13, 25⟩,
  ⟨13, 28, 25⟩,
  ⟨22, 23, 27⟩,
  ⟨22, 27, 32⟩,
  ⟨8, 9, 22⟩,
  ⟨9, 23, 22⟩,
  ⟨7, 8, 21⟩,
  ⟨7, 21, 20⟩,
  ⟨20, 21, 32⟩,
  ⟨8, 22, 21⟩,
  ⟨21, 22, 32⟩,
  ⟨18, 19, 31⟩,
  ⟨18, 31, 30⟩,
  ⟨4, 5, 18⟩,
  ⟨5, 19, 18⟩,
  ⟨3, 4, 17⟩,
  ⟨3, 17, 16⟩,
  ⟨16, 17, 30⟩,
  ⟨4, 18, 17⟩,
  ⟨17, 18, 30⟩,
  ⟨0, 14, 13⟩,
  ⟨14, 15, 29⟩,
  ⟨13, 14, 29⟩,
  ⟨0, 1, 14⟩,
  ⟨1, 15, 14⟩]

def steps : List Step := [
  .flip 0 10 11 12,
  .flip 0 8 9 10,
  .flip 0 6 7 8,
  .flip 0 4 5 6,
  .flip 0 4 6 8,
  .flip 0 4 8 10,
  .flip 0 4 10 12,
  .flip 0 3 4 12,
  .flip 0 1 2 3,
  .flip 0 1 3 12,
  .insert 4 10 12 30,
  .flip 4 8 10 30,
  .flip 4 6 8 30,
  .flip 4 5 6 30,
  .flip 12 3 4 30,
  .insert 1 3 12 15,
  .flip 3 30 12 15,
  .flip 3 4 30 15,
  .flip 1 2 3 15,
  .flip 12 0 1 15,
  .insert 10 12 30 24,
  .flip 12 15 30 24,
  .flip 10 11 12 24,
  .flip 30 8 10 24,
  .insert 8 24 30 32,
  .flip 8 10 24 32,
  .flip 8 9 10 32,
  .insert 6 8 30 20,
  .flip 8 32 30 20,
  .flip 6 7 8 20,
  .insert 5 6 30 19,
  .flip 6 20 30 19,
  .flip 30 4 5 19,
  .insert 4 30 15 16,
  .flip 15 3 4 16,
  .flip 15 2 3 16,
  .insert 20 32 30 31,
  .flip 30 19 20 31,
  .insert 15 30 24 29,
  .flip 15 16 30 29,
  .insert 24 30 32 26,
  .flip 30 31 32 26,
  .flip 24 29 30 26,
  .insert 15 29 24 28,
  .flip 29 26 24 28,
  .flip 24 12 15 28,
  .insert 9 10 32 23,
  .flip 10 24 32 23,
  .flip 32 8 9 23,
  .insert 24 26 32 27,
  .flip 24 28 26 27,
  .flip 32 23 24 27,
  .insert 12 15 28 13,
  .flip 15 29 28 13,
  .flip 12 0 15 13,
  .insert 11 12 24 25,
  .flip 12 28 24 25,
  .flip 12 13 28 25,
  .insert 8 23 32 22,
  .flip 23 27 32 22,
  .flip 8 9 23 22,
  .insert 7 8 20 21,
  .flip 8 32 20 21,
  .flip 8 22 32 21,
  .insert 4 19 30 18,
  .flip 19 31 30 18,
  .flip 4 5 19 18,
  .insert 3 4 16 17,
  .flip 4 30 16 17,
  .flip 4 18 30 17,
  .insert 0 15 13 14,
  .flip 15 29 13 14,
  .flip 0 1 15 14]

theorem trace_endpoint : run steps initial = finalFaces := by decide +kernel

theorem same_source_faces : finalFaces.toFinset = sourceFaces.toFinset := by decide +kernel

theorem initial_is_fan : initial =
    (List.range 11).map (fun i => Geometry.Rod.MeshCertificate.Face.mk 0 (i+1) (i+2)) := by decide +kernel

theorem vertices_bounded : ∀ f ∈ finalFaces, f.a < 33 ∧ f.b < 33 ∧ f.c < 33 := by
  decide +kernel

private def stepVerticesBounded : Step → Prop
  | .insert a b c u | .flip a b c u | .edge a b c u | .merge a b c u =>
    a < 33 ∧ b < 33 ∧ c < 33 ∧ u < 33

private instance (s : Step) : Decidable (stepVerticesBounded s) := by
  cases s <;> unfold stepVerticesBounded <;> infer_instance

theorem step_vertices_bounded : ∀ s ∈ steps,
    match s with
    | .insert a b c u | .flip a b c u | .edge a b c u | .merge a b c u =>
      a < 33 ∧ b < 33 ∧ c < 33 ∧ u < 33 := by
  exact (by decide +kernel : ∀ s ∈ steps, stepVerticesBounded s)

end DiskCovering.N20.Upper.MeshData
