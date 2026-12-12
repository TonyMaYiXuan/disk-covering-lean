module

public import DiskCovering.N17.Root.OriginalData
meta import DiskCovering.N17.Root.OriginalData
public import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! Generated actual 66-step N17 upper mesh.  Thirty vertex slots: the
original twelve anchors and seventeen centers, followed by the origin. -/

namespace DiskCovering.N17.Upper.Input

open Geometry.Rod.MeshCertificate

def initial : List Face := [⟨0, 1, 29⟩, ⟨0, 29, 11⟩, ⟨1, 2, 29⟩, ⟨2, 3, 29⟩, ⟨3, 4, 29⟩, ⟨4, 5, 29⟩, ⟨5, 6, 29⟩, ⟨6, 7, 29⟩, ⟨7, 8, 29⟩, ⟨8, 9, 29⟩, ⟨9, 10, 29⟩, ⟨10, 11, 29⟩]

def steps : List Step := [
  .flip 0 1 29 11,
  .flip 1 2 29 11,
  .flip 10 11 29 9,
  .flip 6 7 29 5,
  .flip 7 8 29 5,
  .flip 3 4 29 2,
  .flip 4 5 29 2,
  .insert 2 29 11 28,
  .flip 29 9 11 28,
  .flip 29 8 9 28,
  .flip 2 5 29 28,
  .flip 11 1 2 28,
  .flip 11 0 1 28,
  .insert 2 5 28 27,
  .flip 2 4 5 27,
  .flip 2 3 4 27,
  .insert 5 28 27 26,
  .flip 5 29 28 26,
  .flip 5 8 29 26,
  .flip 5 7 8 26,
  .flip 5 6 7 26,
  .insert 8 29 26 25,
  .flip 8 28 29 25,
  .flip 8 9 28 25,
  .flip 26 7 8 25,
  .insert 9 28 25 24,
  .flip 9 11 28 24,
  .flip 9 10 11 24,
  .insert 10 11 24 23,
  .flip 11 28 24 23,
  .flip 11 0 28 23,
  .insert 9 10 24 22,
  .flip 10 23 24 22,
  .insert 8 9 25 21,
  .flip 9 24 25 21,
  .flip 9 22 24 21,
  .flip 25 7 8 21,
  .insert 7 21 25 20,
  .flip 21 24 25 20,
  .flip 7 8 21 20,
  .insert 6 7 26 19,
  .flip 7 25 26 19,
  .flip 7 20 25 19,
  .flip 26 5 6 19,
  .insert 5 19 26 18,
  .flip 19 25 26 18,
  .flip 5 6 19 18,
  .insert 4 5 27 17,
  .flip 5 26 27 17,
  .flip 5 18 26 17,
  .flip 27 3 4 17,
  .insert 3 17 27 16,
  .flip 17 26 27 16,
  .flip 3 4 17 16,
  .insert 2 3 27 15,
  .flip 3 16 27 15,
  .insert 1 2 28 14,
  .flip 2 27 28 14,
  .flip 2 15 27 14,
  .flip 28 0 1 14,
  .insert 0 14 28 13,
  .flip 14 27 28 13,
  .flip 0 1 14 13,
  .insert 0 23 11 12,
  .flip 0 28 23 12,
  .flip 0 13 28 12]

def sourceFace (i : Fin 44) : Face :=
  match i.val with
  | 0 => ⟨0, 12, 11⟩
  | 1 => ⟨0, 13, 12⟩
  | 2 => ⟨0, 1, 13⟩
  | 3 => ⟨1, 14, 13⟩
  | 4 => ⟨1, 2, 14⟩
  | 5 => ⟨2, 15, 14⟩
  | 6 => ⟨2, 3, 15⟩
  | 7 => ⟨3, 16, 15⟩
  | 8 => ⟨3, 4, 16⟩
  | 9 => ⟨4, 17, 16⟩
  | 10 => ⟨4, 5, 17⟩
  | 11 => ⟨5, 18, 17⟩
  | 12 => ⟨5, 6, 18⟩
  | 13 => ⟨6, 19, 18⟩
  | 14 => ⟨6, 7, 19⟩
  | 15 => ⟨7, 20, 19⟩
  | 16 => ⟨7, 8, 20⟩
  | 17 => ⟨8, 21, 20⟩
  | 18 => ⟨8, 9, 21⟩
  | 19 => ⟨9, 22, 21⟩
  | 20 => ⟨9, 10, 22⟩
  | 21 => ⟨10, 23, 22⟩
  | 22 => ⟨10, 11, 23⟩
  | 23 => ⟨11, 12, 23⟩
  | 24 => ⟨12, 13, 28⟩
  | 25 => ⟨12, 28, 23⟩
  | 26 => ⟨13, 14, 27⟩
  | 27 => ⟨13, 27, 28⟩
  | 28 => ⟨14, 15, 27⟩
  | 29 => ⟨15, 16, 27⟩
  | 30 => ⟨16, 17, 26⟩
  | 31 => ⟨16, 26, 27⟩
  | 32 => ⟨17, 18, 26⟩
  | 33 => ⟨18, 19, 25⟩
  | 34 => ⟨18, 25, 26⟩
  | 35 => ⟨19, 20, 25⟩
  | 36 => ⟨20, 21, 24⟩
  | 37 => ⟨20, 24, 25⟩
  | 38 => ⟨21, 22, 24⟩
  | 39 => ⟨22, 23, 24⟩
  | 40 => ⟨23, 28, 24⟩
  | 41 => ⟨24, 28, 25⟩
  | 42 => ⟨25, 28, 26⟩
  | 43 => ⟨26, 28, 27⟩
  | _ => ⟨0, 12, 11⟩

def finalFace (i : Fin 46) : Face :=
  match i.val with
  | 0 => ⟨26, 28, 27⟩
  | 1 => ⟨26, 29, 28⟩
  | 2 => ⟨25, 29, 26⟩
  | 3 => ⟨25, 28, 29⟩
  | 4 => ⟨24, 28, 25⟩
  | 5 => ⟨10, 11, 23⟩
  | 6 => ⟨23, 28, 24⟩
  | 7 => ⟨9, 10, 22⟩
  | 8 => ⟨10, 23, 22⟩
  | 9 => ⟨22, 23, 24⟩
  | 10 => ⟨8, 9, 21⟩
  | 11 => ⟨9, 22, 21⟩
  | 12 => ⟨21, 22, 24⟩
  | 13 => ⟨20, 21, 24⟩
  | 14 => ⟨20, 24, 25⟩
  | 15 => ⟨7, 8, 20⟩
  | 16 => ⟨8, 21, 20⟩
  | 17 => ⟨6, 7, 19⟩
  | 18 => ⟨7, 20, 19⟩
  | 19 => ⟨19, 20, 25⟩
  | 20 => ⟨18, 19, 25⟩
  | 21 => ⟨18, 25, 26⟩
  | 22 => ⟨5, 6, 18⟩
  | 23 => ⟨6, 19, 18⟩
  | 24 => ⟨4, 5, 17⟩
  | 25 => ⟨5, 18, 17⟩
  | 26 => ⟨17, 18, 26⟩
  | 27 => ⟨16, 17, 26⟩
  | 28 => ⟨16, 26, 27⟩
  | 29 => ⟨3, 4, 16⟩
  | 30 => ⟨4, 17, 16⟩
  | 31 => ⟨2, 3, 15⟩
  | 32 => ⟨3, 16, 15⟩
  | 33 => ⟨15, 16, 27⟩
  | 34 => ⟨1, 2, 14⟩
  | 35 => ⟨2, 15, 14⟩
  | 36 => ⟨14, 15, 27⟩
  | 37 => ⟨13, 14, 27⟩
  | 38 => ⟨13, 27, 28⟩
  | 39 => ⟨0, 1, 13⟩
  | 40 => ⟨1, 14, 13⟩
  | 41 => ⟨11, 12, 23⟩
  | 42 => ⟨0, 12, 11⟩
  | 43 => ⟨12, 28, 23⟩
  | 44 => ⟨0, 13, 12⟩
  | 45 => ⟨12, 13, 28⟩
  | _ => ⟨26, 28, 27⟩

def parent (i : Fin 46) : Fin 44 :=
  match i.val with
  | 0 => 43
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 41
  | 5 => 22
  | 6 => 40
  | 7 => 20
  | 8 => 21
  | 9 => 39
  | 10 => 18
  | 11 => 19
  | 12 => 38
  | 13 => 36
  | 14 => 37
  | 15 => 16
  | 16 => 17
  | 17 => 14
  | 18 => 15
  | 19 => 35
  | 20 => 33
  | 21 => 34
  | 22 => 12
  | 23 => 13
  | 24 => 10
  | 25 => 11
  | 26 => 32
  | 27 => 30
  | 28 => 31
  | 29 => 8
  | 30 => 9
  | 31 => 6
  | 32 => 7
  | 33 => 29
  | 34 => 4
  | 35 => 5
  | 36 => 28
  | 37 => 26
  | 38 => 27
  | 39 => 2
  | 40 => 3
  | 41 => 23
  | 42 => 0
  | 43 => 25
  | 44 => 1
  | 45 => 24
  | _ => 43

def centerFace (i : Fin 20) : Fin 3 → Fin 17 :=
  match i.val with
  | 0 => ![0, 1, 16]
  | 1 => ![0, 16, 11]
  | 2 => ![1, 2, 15]
  | 3 => ![1, 15, 16]
  | 4 => ![2, 3, 15]
  | 5 => ![3, 4, 15]
  | 6 => ![4, 5, 14]
  | 7 => ![4, 14, 15]
  | 8 => ![5, 6, 14]
  | 9 => ![6, 7, 13]
  | 10 => ![6, 13, 14]
  | 11 => ![7, 8, 13]
  | 12 => ![8, 9, 12]
  | 13 => ![8, 12, 13]
  | 14 => ![9, 10, 12]
  | 15 => ![10, 11, 12]
  | 16 => ![11, 16, 12]
  | 17 => ![12, 16, 13]
  | 18 => ![13, 16, 14]
  | 19 => ![14, 16, 15]
  | _ => ![0, 1, 16]

def witnessNode (i : Fin 20) : Option (Fin 42) :=
  match i.val with
  | 0 => some 29
  | 1 => some 30
  | 2 => none
  | 3 => some 31
  | 4 => some 32
  | 5 => some 33
  | 6 => none
  | 7 => some 34
  | 8 => some 35
  | 9 => some 36
  | 10 => none
  | 11 => none
  | 12 => some 37
  | 13 => some 38
  | 14 => some 39
  | 15 => none
  | 16 => some 40
  | 17 => none
  | 18 => some 41
  | 19 => none
  | _ => some 29

def witnessConstant (i : Fin 20) : ℚ × ℚ :=
  match i.val with
  | 0 => (0,0)
  | 1 => (0,0)
  | 2 => ((516900800073/1000000000000), (344602242317/1000000000000))
  | 3 => (0,0)
  | 4 => (0,0)
  | 5 => (0,0)
  | 6 => ((-330992967209/1000000000000), (127038034031/250000000000))
  | 7 => (0,0)
  | 8 => (0,0)
  | 9 => (0,0)
  | 10 => ((-29699107089/62500000000), (136356322531/1000000000000))
  | 11 => ((-68759489367/125000000000), (-127663058083/500000000000))
  | 12 => (0,0)
  | 13 => (0,0)
  | 14 => (0,0)
  | 15 => ((127763678927/500000000000), (-70781674879/125000000000))
  | 16 => (0,0)
  | 17 => ((-529690383/25000000000), (-16834190439/125000000000))
  | 18 => (0,0)
  | 19 => ((53446272889/1000000000000), (25083356149/200000000000))
  | _ => (0,0)


def next (i : Fin 12) : Fin 12 := ⟨(i.val+1)%12, by omega⟩
def prev (i : Fin 12) : Fin 12 := ⟨(i.val+11)%12, by omega⟩
def outerCenter (i : Fin 12) : Fin 17 := ⟨i.val, by omega⟩
def centerNode (i : Fin 17) : Fin 42 := ⟨12+i.val, by omega⟩

theorem prev_next (i : Fin 12) : prev (next i) = i := by
  fin_cases i <;> decide

theorem trace_endpoint :
    Geometry.Rod.MeshCertificate.run steps initial = List.ofFn finalFace := by native_decide

theorem fan_initial (i : Fin 12) :
    (Geometry.Rod.MeshCertificate.Face.mk 29 i.val (next i).val).normalize ∈ initial := by
  fin_cases i <;> decide

theorem single_face (i : Fin 12) :
    sourceFace ⟨2*i.val, by omega⟩ =
      (Geometry.Rod.MeshCertificate.Face.mk (prev i).val i.val (12+i.val)).normalize := by
  fin_cases i <;> decide

theorem switching_face (i : Fin 12) :
    sourceFace ⟨2*i.val+1, by omega⟩ =
      (Geometry.Rod.MeshCertificate.Face.mk i.val (12+(next i).val) (12+i.val)).normalize := by
  fin_cases i <;> decide

theorem center_face_binding : ∀ (i : Fin 20) (j : Fin 3),
    (sourceFace ⟨24+i.val, by omega⟩).vertex j =
      12+(centerFace i j).val := by native_decide

def activeEdgesCheck : Bool :=
  (List.finRange 20).all fun i =>
    (List.finRange 3).all fun j =>
      match witnessNode i with
      | none => true
      | some w => decide (∃ e : Fin 63,
          Root.OriginalData.edges e = (w, centerNode (centerFace i j)))

theorem activeEdges_checked : activeEdgesCheck = true := by native_decide

theorem active_edges (i : Fin 20) (j : Fin 3) :
    match witnessNode i with
    | none => True
    | some w => ∃ e : Fin 63,
        Root.OriginalData.edges e = (w, centerNode (centerFace i j)) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp activeEdges_checked i (List.mem_finRange i)) j
      (List.mem_finRange j)
  cases hw : witnessNode i with
  | none => trivial
  | some w => simpa [activeEdgesCheck, hw] using h

theorem outer_contacts : ∀ i : Fin 12,
    (∃ e : Fin 63, Root.OriginalData.edges e =
      (⟨(prev i).val, by omega⟩, centerNode (outerCenter i))) ∧
    (∃ e : Fin 63, Root.OriginalData.edges e =
      (⟨i.val, by omega⟩, centerNode (outerCenter i))) := by native_decide

end DiskCovering.N17.Upper.Input
