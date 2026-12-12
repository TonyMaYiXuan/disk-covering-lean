module

public import DiskCovering.N29.Lower.B15.Four.Flag
meta import DiskCovering.N29.Lower.B15.Four.Flag

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval

def prev (B : Finset (Fin 10)) (i : Fin 10) :=
  if B18.K9.Classification.Eighteen.Chord.slot i 8∈B then B18.K9.Classification.Eighteen.Chord.slot i 8 else B18.K9.Classification.Eighteen.Chord.slot i 9

theorem local_rim : ∀ B : Finset (Fin 10),(∀ i∈B,B18.K9.Classification.Eighteen.Chord.slot i 1∉B) → ∀ j,
    (j∈live B → prev B j∈live B ∧ prev B j≠j ∧ coreNext B (prev B j)=j ∧
      (live B).filter (fun i=>j∈corePair B i)={prev B j,j}) ∧
    (j∉live B → (live B).filter (fun i=>j∈corePair B i)=∅) := by native_decide

abbrev U4 := Finset (Fin 4)
structure Path where
  last : Fin 4
  vertex : Fin 4→Fin 4

def Path.edges (p : Path) : FaceSet 4 :=
  (Finset.univ.filter (fun i : Fin 3=>i.val<p.last.val)).image (fun i=>{p.vertex i.castSucc,p.vertex i.succ})
def Path.used (p : Path) := (Finset.univ.filter (fun i : Fin 4=>i≤p.last)).image p.vertex

abbrev LocalPath (L : FaceSet 4) (U : U4) (a b : Fin 4) (p : Path) :=
  p.vertex 0=a ∧ p.vertex p.last=b ∧ p.used=U ∧ p.edges=L ∧
    ∀ i j : Fin 4,i≤p.last → j≤p.last → p.vertex i=p.vertex j → i=j

def incDegree (L : FaceSet 4) (z : Fin 4) := (L.filter (fun e=>z∈e)).card
def debit (z a : Fin 4) : ℕ := if z=a then 1 else 0

private def hasPath (L : FaceSet 4) (U : U4) (a b : Fin 4) : Bool :=
  (List.finRange 4).any fun last =>
    decide (∃ vertex : Fin 4→Fin 4, LocalPath L U a b ⟨last, vertex⟩)

private def pathCheck (k : Fin 4) (U : U4) (a b : Fin 4) : Bool :=
  let L := localSides k U
  !(decide (∀ f∈sourceTriangles.get k, ¬f⊆U) && decide (a∈U) && decide (b∈U) &&
    decide (∀ z∈U,incDegree L z+debit z a+debit z b=2)) || hasPath L U a b

private theorem pathCheck_true : ∀ k U a b, pathCheck k U a b = true := by native_decide

/-- The four actual deep graphs are chordal. After excluding a shell apex
over a genuine DDD face, their induced local subgraphs are forests. The
two DSS end incidences then force precisely one short path, including length zero. -/
theorem path_cases : ∀ (k : Fin 4) (U : U4) (a b : Fin 4),
    (∀ f∈sourceTriangles.get k,¬f⊆U) → a∈U → b∈U →
    (∀ z∈U,incDegree (localSides k U) z+debit z a+debit z b=2) →
    ∃ (last : Fin 4) (vertex : Fin 4→Fin 4),LocalPath (localSides k U) U a b ⟨last,vertex⟩ := by
  intro k U a b triangles ha hb degree
  have check := pathCheck_true k U a b
  have found : hasPath (localSides k U) U a b = true := by
    simpa only [pathCheck, decide_eq_true triangles, decide_eq_true ha, decide_eq_true hb,
      decide_eq_true degree, Bool.and_self, Bool.not_true, Bool.false_or] using check
  obtain ⟨last, _, pass⟩ := List.any_eq_true.mp found
  obtain ⟨vertex, path⟩ := of_decide_eq_true pass
  exact ⟨last, vertex, path⟩

theorem empty_path : ∀ (k : Fin 4) (U : U4),(∀ f∈sourceTriangles.get k,¬f⊆U) →
    (∀ z∈U,incDegree (localSides k U) z=2) → U=∅ := by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
