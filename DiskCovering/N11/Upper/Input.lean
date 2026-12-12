module

public import DiskCovering.Geometry.Rod.MeshCertificate

public import DiskCovering.N11.Root.ShapeData

@[expose] public section

namespace DiskCovering.N11.Upper.UpperInput
open Root (boundaryOrder triangleFaces)

open Geometry.Rod.MeshCertificate

def next : Fin 9 → Fin 9 := ![1,2,3,4,5,6,7,8,0]

def prev : Fin 9 → Fin 9 := ![8,0,1,2,3,4,5,6,7]

def activeFaces : Fin 9 → Face := ![⟨9,10,12⟩,⟨9,13,10⟩,⟨9,14,11⟩,⟨9,11,15⟩,⟨9,12,14⟩,⟨9,15,13⟩,⟨11,14,16⟩,⟨11,17,15⟩,⟨11,18,19⟩]

def slackFaces : Fin 2 → Face := ![⟨11,16,18⟩,⟨11,19,17⟩]

def switchFaces : Fin 9 → Face := ![⟨0,12,10⟩,⟨1,14,12⟩,⟨2,16,14⟩,⟨3,18,16⟩,⟨4,19,18⟩,⟨5,17,19⟩,⟨6,15,17⟩,⟨7,13,15⟩,⟨8,10,13⟩]

def capFaces : Fin 9 → Face := ![⟨0,10,8⟩,⟨0,1,12⟩,⟨1,2,14⟩,⟨2,3,16⟩,⟨3,4,18⟩,⟨4,5,19⟩,⟨5,6,17⟩,⟨6,7,15⟩,⟨7,8,13⟩]

def activePermutation : Fin 9 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![0,2,1],![0,1,2],![0,1,2],![0,2,1],![0,1,2],![0,2,1],![0,1,2]]

def slackCenters : Fin 2 → Fin 3 → Fin 11 := ![![2,7,9],![2,10,8]]

noncomputable def slackWitnesses : Fin 2 → Point := ![((-385882560179 : ℝ)/1000000000000,(4624644549 : ℝ)/15625000000),((-385882560179 : ℝ)/1000000000000,(-295977251137 : ℝ)/1000000000000)]

def initial : List Face := [⟨0,29,8⟩,⟨0,1,29⟩,⟨1,2,29⟩,⟨2,3,29⟩,⟨3,4,29⟩,⟨4,5,29⟩,⟨5,6,29⟩,⟨6,7,29⟩,⟨7,8,29⟩]

def steps : List Step := [.insert 29 8 0 10,.insert 29 0 1 12,.insert 29 1 2 14,.insert 29 2 3 16,.insert 29 3 4 18,.insert 29 4 5 19,.insert 29 5 6 17,.insert 29 6 7 15,.insert 29 7 8 13,.flip 29 10 0 12,.flip 29 12 1 14,.flip 29 14 2 16,.flip 29 16 3 18,.flip 29 18 4 19,.flip 29 19 5 17,.flip 29 17 6 15,.flip 29 15 7 13,.flip 29 13 8 10,.edge 29 10 12 9,.edge 10 29 13 9,.insert 29 18 19 11,.flip 12 14 29 9,.flip 19 17 29 11,.flip 17 15 29 11,.flip 13 9 29 15,.flip 18 11 29 16,.flip 16 11 29 14,.merge 11 9 14 29,.merge 9 11 15 29]

def final : List Face := [⟨0,10,8⟩,⟨0,1,12⟩,⟨1,2,14⟩,⟨2,3,16⟩,⟨3,4,18⟩,⟨4,5,19⟩,⟨5,6,17⟩,⟨6,7,15⟩,⟨7,8,13⟩,⟨0,12,10⟩,⟨1,14,12⟩,⟨2,16,14⟩,⟨3,18,16⟩,⟨4,19,18⟩,⟨5,17,19⟩,⟨6,15,17⟩,⟨7,13,15⟩,⟨8,10,13⟩,⟨9,10,12⟩,⟨9,13,10⟩,⟨11,18,19⟩,⟨9,12,14⟩,⟨11,19,17⟩,⟨11,17,15⟩,⟨9,15,13⟩,⟨11,16,18⟩,⟨11,14,16⟩,⟨9,14,11⟩,⟨9,11,15⟩]

theorem trace_endpoint : run steps initial = final := by decide +kernel

theorem initial_faces : initial = List.ofFn (fun i : Fin 9 => (Geometry.Rod.MeshCertificate.Face.mk 29 (prev i).val i.val).normalize) := by decide +kernel

theorem next_prev : ∀ i, prev (next i) = i := by decide +kernel

theorem active_indices : ∀ k j, (activeFaces k).vertex j = 9+(triangleFaces k (activePermutation k j)).val := by decide +kernel

theorem slack_indices : ∀ k j, (slackFaces k).vertex j = 9+(slackCenters k j).val := by decide +kernel

theorem switch_shape : ∀ i, switchFaces i = (Geometry.Rod.MeshCertificate.Face.mk i.val (9+(boundaryOrder (next i)).val) (9+(boundaryOrder i).val)).normalize := by decide +kernel

theorem cap_shape : ∀ i, capFaces i = (Geometry.Rod.MeshCertificate.Face.mk (9+(boundaryOrder i).val) (prev i).val i.val).normalize := by decide +kernel

theorem final_faces : final.Perm (List.ofFn activeFaces ++ List.ofFn slackFaces ++ List.ofFn switchFaces ++ List.ofFn capFaces) := by decide +kernel


end DiskCovering.N11.Upper.UpperInput
