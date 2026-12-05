module

public import DiskCovering.N25.Upper.QuadraticMeshCertificate

@[expose] public section

/-! Pure twenty-five-center candidate data and a constructive mesh rewrite.
The exporter is the offline certificate generator  Every coordinate is a
rational pair a+b*sqrt(2); the table has the original 16+8+1 center order.
-/

namespace DiskCovering.N25.UpperData
open MeshCertificate QuadraticMeshCertificate

def centerData : Fin 25 → QPoint := ![
  ((2, 1), (0, 0)),
  ((2, 1), (0, 1)),
  ((1, 1), (1, 1)),
  ((0, 1), (2, 1)),
  ((0, 0), (2, 1)),
  ((0, -1), (2, 1)),
  ((-1, -1), (1, 1)),
  ((-2, -1), (0, 1)),
  ((-2, -1), (0, 0)),
  ((-2, -1), (0, -1)),
  ((-1, -1), (-1, -1)),
  ((0, -1), (-2, -1)),
  ((0, 0), (-2, -1)),
  ((0, 1), (-2, -1)),
  ((1, 1), (-1, -1)),
  ((2, 1), (0, -1)),
  ((1, (1/2)), (0, (1/2))),
  ((0, (1/2)), (1, (1/2))),
  ((0, (-1/2)), (1, (1/2))),
  ((-1, (-1/2)), (0, (1/2))),
  ((-1, (-1/2)), (0, (-1/2))),
  ((0, (-1/2)), (-1, (-1/2))),
  ((0, (1/2)), (-1, (-1/2))),
  ((1, (1/2)), (0, (-1/2))),
  ((0, 0), (0, 0))]

def anchorData : Fin 16 → QPoint := ![
  ((2, (3/2)), (0, (1/2))),
  ((2, 1), (1, 1)),
  ((1, 1), (2, 1)),
  ((0, (1/2)), (2, (3/2))),
  ((0, (-1/2)), (2, (3/2))),
  ((-1, -1), (2, 1)),
  ((-2, -1), (1, 1)),
  ((-2, (-3/2)), (0, (1/2))),
  ((-2, (-3/2)), (0, (-1/2))),
  ((-2, -1), (-1, -1)),
  ((-1, -1), (-2, -1)),
  ((0, (-1/2)), (-2, (-3/2))),
  ((0, (1/2)), (-2, (-3/2))),
  ((1, 1), (-2, -1)),
  ((2, 1), (-1, -1)),
  ((2, (3/2)), (0, (-1/2)))]

def witnessData : Fin 32 → QPoint := ![
  ((2, (1/2)), (0, (1/2))),
  ((1, 1), (0, 1)),
  ((1, 1), (0, 0)),
  ((0, (1/2)), (0, (1/2))),
  ((0, 1), (1, 1)),
  ((0, (1/2)), (2, (1/2))),
  ((1, (1/2)), (1, (1/2))),
  ((0, 0), (1, 0)),
  ((0, (-1/2)), (2, (1/2))),
  ((0, -1), (1, 1)),
  ((0, 0), (1, 1)),
  ((0, (-1/2)), (0, (1/2))),
  ((-1, -1), (0, 1)),
  ((-2, (-1/2)), (0, (1/2))),
  ((-1, (-1/2)), (1, (1/2))),
  ((-1, 0), (0, 0)),
  ((-2, (-1/2)), (0, (-1/2))),
  ((-1, -1), (0, -1)),
  ((-1, -1), (0, 0)),
  ((0, (-1/2)), (0, (-1/2))),
  ((0, -1), (-1, -1)),
  ((0, (-1/2)), (-2, (-1/2))),
  ((-1, (-1/2)), (-1, (-1/2))),
  ((0, 0), (-1, 0)),
  ((0, (1/2)), (-2, (-1/2))),
  ((0, 1), (-1, -1)),
  ((0, 0), (-1, -1)),
  ((0, (1/2)), (0, (-1/2))),
  ((1, 1), (0, -1)),
  ((2, (1/2)), (0, (-1/2))),
  ((1, (1/2)), (-1, (-1/2))),
  ((1, 0), (0, 0))]

def centerIndices : Fin 32 → Fin 3 → Fin 25 := ![
  ![0,1,16],
  ![1,2,16],
  ![0,16,23],
  ![16,17,24],
  ![2,3,17],
  ![3,4,17],
  ![2,17,16],
  ![17,18,24],
  ![4,5,18],
  ![5,6,18],
  ![4,18,17],
  ![18,19,24],
  ![6,7,19],
  ![7,8,19],
  ![6,19,18],
  ![19,20,24],
  ![8,9,20],
  ![9,10,20],
  ![8,20,19],
  ![20,21,24],
  ![10,11,21],
  ![11,12,21],
  ![10,21,20],
  ![21,22,24],
  ![12,13,22],
  ![13,14,22],
  ![12,22,21],
  ![22,23,24],
  ![14,15,23],
  ![15,0,23],
  ![14,23,22],
  ![23,16,24]]

def next : Fin 16 → Fin 16 := ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0]
def prev : Fin 16 → Fin 16 := ![15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def boundaryCenter (i : Fin 16) : Fin 25 := ⟨i.val, by omega⟩

def vertexData (n : ℕ) : QPoint :=
  if hc : n < 25 then centerData ⟨n, hc⟩
  else if ha : n < 41 then anchorData ⟨n-25, by omega⟩
  else 0

def initialFace (i : Fin 16) : Face :=
  (Face.mk 24 (25+i.val) (25+(next i).val)).normalize

def initial : List Face := List.ofFn initialFace

def centerFaces (k : Fin 32) : Face :=
  (Face.mk (centerIndices k 0).val (centerIndices k 1).val
    (centerIndices k 2).val).normalize

def capFaces (i : Fin 16) : Face :=
  (Face.mk (boundaryCenter i).val (25+(prev i).val) (25+i.val)).normalize

def switchFaces (i : Fin 16) : Face :=
  (Face.mk (25+i.val) (boundaryCenter (next i)).val (boundaryCenter i).val).normalize

def steps : List Step := [
  .insert 24 40 25 0,
  .insert 24 25 26 1,
  .insert 24 26 27 2,
  .insert 24 27 28 3,
  .insert 24 28 29 4,
  .insert 24 29 30 5,
  .insert 24 30 31 6,
  .insert 24 31 32 7,
  .insert 24 32 33 8,
  .insert 24 33 34 9,
  .insert 24 34 35 10,
  .insert 24 35 36 11,
  .insert 24 36 37 12,
  .insert 24 37 38 13,
  .insert 24 38 39 14,
  .insert 24 39 40 15,
  .flip 24 0 25 1,
  .flip 24 1 26 2,
  .flip 24 2 27 3,
  .flip 24 3 28 4,
  .flip 24 4 29 5,
  .flip 24 5 30 6,
  .flip 24 6 31 7,
  .flip 24 7 32 8,
  .flip 24 8 33 9,
  .flip 24 9 34 10,
  .flip 24 10 35 11,
  .flip 24 11 36 12,
  .flip 24 12 37 13,
  .flip 24 13 38 14,
  .flip 24 14 39 15,
  .flip 24 15 40 0,
  .edge 24 1 2 16,
  .edge 1 24 0 16,
  .edge 24 3 4 17,
  .edge 3 24 2 17,
  .edge 24 5 6 18,
  .edge 5 24 4 18,
  .edge 24 7 8 19,
  .edge 7 24 6 19,
  .edge 24 9 10 20,
  .edge 9 24 8 20,
  .edge 24 11 12 21,
  .edge 11 24 10 21,
  .edge 24 13 14 22,
  .edge 13 24 12 22,
  .edge 24 15 0 23,
  .edge 15 24 14 23,
  .flip 24 23 0 16,
  .flip 24 16 2 17,
  .flip 24 17 4 18,
  .flip 24 18 6 19,
  .flip 24 19 8 20,
  .flip 24 20 10 21,
  .flip 24 21 12 22,
  .flip 24 22 14 23]

def final : List Face := [
  ⟨0,40,25⟩,
  ⟨1,25,26⟩,
  ⟨2,26,27⟩,
  ⟨3,27,28⟩,
  ⟨4,28,29⟩,
  ⟨5,29,30⟩,
  ⟨6,30,31⟩,
  ⟨7,31,32⟩,
  ⟨8,32,33⟩,
  ⟨9,33,34⟩,
  ⟨10,34,35⟩,
  ⟨11,35,36⟩,
  ⟨12,36,37⟩,
  ⟨13,37,38⟩,
  ⟨14,38,39⟩,
  ⟨15,39,40⟩,
  ⟨0,25,1⟩,
  ⟨1,26,2⟩,
  ⟨2,27,3⟩,
  ⟨3,28,4⟩,
  ⟨4,29,5⟩,
  ⟨5,30,6⟩,
  ⟨6,31,7⟩,
  ⟨7,32,8⟩,
  ⟨8,33,9⟩,
  ⟨9,34,10⟩,
  ⟨10,35,11⟩,
  ⟨11,36,12⟩,
  ⟨12,37,13⟩,
  ⟨13,38,14⟩,
  ⟨14,39,15⟩,
  ⟨0,15,40⟩,
  ⟨1,2,16⟩,
  ⟨0,1,16⟩,
  ⟨3,4,17⟩,
  ⟨2,3,17⟩,
  ⟨5,6,18⟩,
  ⟨4,5,18⟩,
  ⟨7,8,19⟩,
  ⟨6,7,19⟩,
  ⟨9,10,20⟩,
  ⟨8,9,20⟩,
  ⟨11,12,21⟩,
  ⟨10,11,21⟩,
  ⟨13,14,22⟩,
  ⟨12,13,22⟩,
  ⟨0,23,15⟩,
  ⟨14,15,23⟩,
  ⟨16,24,23⟩,
  ⟨0,16,23⟩,
  ⟨16,17,24⟩,
  ⟨2,17,16⟩,
  ⟨17,18,24⟩,
  ⟨4,18,17⟩,
  ⟨18,19,24⟩,
  ⟨6,19,18⟩,
  ⟨19,20,24⟩,
  ⟨8,20,19⟩,
  ⟨20,21,24⟩,
  ⟨10,21,20⟩,
  ⟨21,22,24⟩,
  ⟨12,22,21⟩,
  ⟨22,23,24⟩,
  ⟨14,23,22⟩]

theorem trace_endpoint : run steps initial = final := by decide +kernel

theorem final_faces : final.Perm
    (List.ofFn centerFaces ++ List.ofFn capFaces ++ List.ofFn switchFaces) := by
  decide +kernel

theorem next_prev : ∀ i, next (prev i) = i := by decide +kernel

theorem vertexData_center : ∀ i : Fin 25, vertexData i.val = centerData i := by
  decide +kernel

theorem vertexData_anchor : ∀ i : Fin 16, vertexData (25+i.val) = anchorData i := by
  decide +kernel

theorem origin_data : vertexData 24 = 0 := by decide +kernel

end DiskCovering.N25.UpperData
