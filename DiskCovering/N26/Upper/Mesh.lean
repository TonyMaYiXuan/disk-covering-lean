module

public import DiskCovering.N26.Upper.Patches

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (InTriangle cross sqNorm)
open Geometry.Rod.MeshCertificate

def patches : List Patch :=
  [ .inner 0 1 16,
    .inner 0 16 15,
    .inner 1 2 17,
    .inner 1 17 16,
    .inner 2 3 17,
    .inner 3 4 18,
    .inner 3 18 17,
    .inner 4 5 18,
    .inner 5 6 19,
    .inner 5 19 18,
    .inner 6 7 19,
    .inner 7 8 20,
    .inner 7 20 19,
    .inner 8 9 20,
    .inner 9 10 21,
    .inner 9 21 20,
    .inner 10 11 21,
    .inner 11 12 22,
    .inner 11 22 21,
    .inner 12 13 22,
    .inner 13 14 23,
    .inner 13 23 22,
    .inner 14 15 23,
    .inner 15 16 23,
    .inner 16 17 24,
    .inner 16 24 23,
    .inner 17 18 24,
    .inner 18 19 25,
    .inner 18 25 24,
    .inner 19 20 25,
    .inner 20 21 25,
    .inner 21 22 25,
    .inner 22 23 24,
    .inner 22 24 25,
    .switching 0 true,
    .belt 0 false,
    .switching 1 true,
    .belt 1 false,
    .switching 2 true,
    .belt 2 false,
    .switching 3 true,
    .belt 3 false,
    .switching 4 true,
    .belt 4 false,
    .switching 5 true,
    .belt 5 false,
    .switching 6 true,
    .belt 6 false,
    .switching 7 true,
    .switching 8 true,
    .belt 8 false,
    .switching 9 true,
    .belt 9 false,
    .switching 10 true,
    .belt 10 false,
    .switching 11 true,
    .belt 11 false,
    .switching 12 true,
    .belt 12 false,
    .switching 13 true,
    .belt 13 false,
    .switching 14 true,
    .belt 14 false,
    .switching 15 true ]

def steps : List Step :=
  [ .insert 39 40 42 23,
    .insert 41 26 42 24,
    .insert 36 37 42 11,
    .insert 35 36 42 10,
    .insert 37 38 42 22,
    .insert 26 27 42 1,
    .insert 30 31 42 5,
    .insert 33 34 42 25,
    .insert 31 32 42 19,
    .insert 38 39 42 13,
    .insert 34 35 42 9,
    .insert 27 28 42 17,
    .insert 26 24 41 16,
    .edge 41 26 16 0,
    .insert 32 33 42 7,
    .insert 35 10 42 21,
    .insert 19 31 32 6,
    .insert 22 37 38 12,
    .insert 25 33 34 20,
    .insert 23 39 40 14,
    .insert 40 41 42 15,
    .insert 28 29 42 3,
    .edge 33 34 20 8,
    .insert 17 27 28 2,
    .insert 29 30 42 18,
    .insert 18 29 30 4,
    .flip 31 19 42 5,
    .flip 35 21 42 9,
    .flip 21 9 35 10,
    .flip 27 17 42 1,
    .flip 17 1 27 2,
    .flip 38 13 42 22,
    .flip 22 12 38 13,
    .flip 34 9 42 25,
    .flip 25 20 34 9,
    .flip 32 7 42 19,
    .flip 30 5 42 18,
    .flip 33 25 42 7,
    .flip 5 19 42 18,
    .flip 7 25 42 19,
    .flip 19 25 42 18,
    .flip 25 7 33 20,
    .flip 7 20 25 19,
    .flip 29 18 42 3,
    .flip 28 3 42 17,
    .flip 36 11 42 10,
    .flip 40 15 42 23,
    .flip 23 14 40 15,
    .flip 18 3 29 4,
    .flip 39 23 42 13,
    .flip 23 13 39 14,
    .flip 19 5 31 6,
    .flip 10 11 42 21,
    .flip 41 24 42 15,
    .flip 24 15 41 16,
    .flip 17 2 28 3,
    .flip 26 1 42 24,
    .flip 24 16 26 1,
    .flip 20 8 34 9,
    .flip 13 23 42 22,
    .flip 15 24 42 23,
    .flip 23 24 42 22,
    .flip 9 21 42 25,
    .flip 18 4 30 5,
    .flip 1 17 42 24,
    .flip 37 22 42 11,
    .flip 11 22 42 21,
    .flip 1 17 24 16,
    .flip 22 11 37 12,
    .flip 17 3 42 24,
    .flip 3 18 42 24,
    .flip 20 7 33 8,
    .flip 15 16 24 23,
    .flip 21 22 42 25,
    .flip 19 6 32 7,
    .flip 16 0 26 1,
    .flip 3 18 24 17,
    .flip 9 21 25 20,
    .flip 16 15 41 0,
    .merge 25 24 18 42,
    .merge 24 25 22 42 ]

def initial : List Face :=
  (List.finRange 16).map (fun i => (Geometry.Rod.MeshCertificate.Face.mk 42 (26+i.val) (26+(next i).val)).normalize)

def terminalCheck : Bool :=
  (run steps initial).all (fun f => (patches.map Patch.face).contains f)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminalCheck_passes : terminalCheck = true := by decide +kernel

theorem terminal_represented {f : Face} (hf : f ∈ run steps initial) :
    ∃ k ∈ patches, k.face = f := by
  have h := List.all_eq_true.mp terminalCheck_passes f hf
  have hmem : f ∈ patches.map Patch.face := by simpa using h
  exact List.mem_map.mp hmem

theorem initial_contains (z : Root.Variables) (i : Fin 16) {p : Point}
    (hp : InTriangle (0,0) (anchorsAt z i) (anchorsAt z (next i)) p) :
    Contains (vertex z) initial p := by
  refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 42 (26+i.val) (26+(next i).val)).normalize, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · simpa only [normalized_vertices, vertex_origin, vertex_anchor] using hp

theorem covers_of_geometric_data (z : Root.Variables) (r : ℝ) (hr : 0 ≤ r)
    (hrsmall : r^2 < 1) (endpoints : Endpoints z r)
    (hunit : ∀ i, sqNorm (anchorsAt z i) = 1)
    (hcross : ∀ i, 0 < cross (anchorsAt z i) (anchorsAt z (next i)))
    (h05 : 0 < cross (anchorsAt z 0) (anchorsAt z 5))
    (h510 : 0 < cross (anchorsAt z 5) (anchorsAt z 10))
    (h100 : 0 < cross (anchorsAt z 10) (anchorsAt z 0))
    (hv : ∀ s ∈ steps, s.Valid (vertex z))
    (hw : ∀ i j k, Patch.inner i j k ∈ patches → InnerWitness z r i j k) :
    covers 26 (centersAt z) r := by
  apply Geometry.FiniteComplex.FiniteRadialFan.covers_of_fan (by decide : 0 < 16) (anchorsAt z) (centersAt z)
    (fun i => owner (next i)) r hr hrsmall 0 5 10 h05 h510 h100 hunit hcross
    (fun i => (endpoints i).2) (fun i => (endpoints (next i)).1)
  intro i p hp
  apply run_elim hv (initial_contains z i hp)
  intro f hf hfp
  obtain ⟨k,hk,rfl⟩ := terminal_represented hf
  exact patch_covered endpoints k (fun i j l h => hw i j l (h ▸ hk)) hfp

end DiskCovering.N26.Upper
