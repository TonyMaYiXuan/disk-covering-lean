module

public import DiskCovering.N12.Root.Contacts
public import DiskCovering.N12.Root.KKTData

@[expose] public section

namespace DiskCovering.N12.Upper
open Root (Params activeWitnesses anchors centersAt faceIndices next9 prev9)
open Geometry.Rod.MeshCertificate
noncomputable section

def vertices (x : Params) (i : ℕ) : Point :=
  if h : i < 12 then centersAt x ⟨i,h⟩
  else if h' : i < 21 then anchors x ⟨i-12,by omega⟩
  else (0,0)

@[simp] theorem vertices_center (x : Params) (i : Fin 12) :
    vertices x i.val = centersAt x i := by simp [vertices,i.isLt]

@[simp] theorem vertices_anchor (x : Params) (i : Fin 9) :
    vertices x (12+i.val) = anchors x i := by
  simp [vertices,show ¬12+i.val<12 by omega,show 12+i.val<21 by omega]

@[simp] theorem vertices_origin (x : Params) : vertices x 21 = (0,0) := by
  norm_num [vertices]

def initialFace (i : Fin 9) : Face :=
  (Geometry.Rod.MeshCertificate.Face.mk 21 (12+i.val) (12+(next9 i).val)).normalize

def initial : List Face := List.ofFn initialFace

def stepAt : Fin 33 → Step :=
  (fun i => match i.val with | 0 => .insert 12 21 20 0 | 1 => .insert 12 13 21 1 | 2 => .insert 13 14 21 2 | 3 => .insert 14 15 21 3 | 4 => .insert 15 16 21 4 | 5 => .insert 16 17 21 5 | 6 => .insert 17 18 21 6 | 7 => .insert 18 19 21 7 | 8 => .insert 19 20 21 8 | 9 => .edge 16 21 4 9 | 10 => .edge 21 16 5 9 | 11 => .edge 19 21 7 10 | 12 => .edge 21 19 8 10 | 13 => .edge 13 21 1 11 | 14 => .edge 21 13 2 11 | 15 => .flip 12 1 21 0 | 16 => .flip 20 0 21 8 | 17 => .flip 8 0 21 10 | 18 => .flip 1 11 21 0 | 19 => .flip 11 1 13 2 | 20 => .flip 14 3 21 2 | 21 => .flip 15 4 21 3 | 22 => .flip 4 9 21 3 | 23 => .flip 2 3 21 11 | 24 => .flip 9 4 16 5 | 25 => .flip 17 6 21 5 | 26 => .flip 18 7 21 6 | 27 => .flip 5 6 21 9 | 28 => .flip 7 10 21 6 | 29 => .flip 10 7 19 8 | 30 => .flip 6 10 21 9 | 31 => .flip 3 9 21 11 | _ => .flip 0 11 21 10)

def steps : List Step := List.ofFn stepAt

def coreFaces : List Face := List.ofFn (fun i : Fin 12 =>
  (Geometry.Rod.MeshCertificate.Face.mk (faceIndices i.castSucc 0).val (faceIndices i.castSucc 1).val
    (faceIndices i.castSucc 2).val).normalize)

def radialFace (i : Fin 9) : Face :=
  (Geometry.Rod.MeshCertificate.Face.mk (12+(prev9 i).val) (12+i.val) i.val).normalize

def switchFace (i : Fin 9) : Face :=
  (Geometry.Rod.MeshCertificate.Face.mk (12+i.val) (next9 i).val i.val).normalize

def centralPiece : Fin 3 → Face :=
  ![(Geometry.Rod.MeshCertificate.Face.mk 21 9 10).normalize,(Geometry.Rod.MeshCertificate.Face.mk 21 10 11).normalize,(Geometry.Rod.MeshCertificate.Face.mk 21 11 9).normalize]

def final : List Face :=
  ((coreFaces ++ List.ofFn radialFace) ++ List.ofFn switchFace) ++ List.ofFn centralPiece

theorem trace_endpoint : (run steps initial).Perm final := by
  decide +kernel

def coreWitnesses (x : Params) : Fin 13 → Point :=
  ![((-500164338897 / 1000000000000), (-120404444647 / 500000000000)),
    ((-500164338897 / 1000000000000), (120404444647 / 500000000000)),
    activeWitnesses x 3,
    activeWitnesses x 0,
    ((41535553863 / 1000000000000), (-553559468199 / 1000000000000)),
    ((229314392517 / 500000000000), (-62550115781 / 200000000000)),
    activeWitnesses x 4,
    activeWitnesses x 1,
    ((229314392517 / 500000000000), (62550115781 / 200000000000)),
    ((41535553863 / 1000000000000), (553559468199 / 1000000000000)),
    activeWitnesses x 5,
    activeWitnesses x 2,
    (0, 0)]

end
end DiskCovering.N12.Upper
