module

public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OriginalArea
noncomputable section
variable {n : ℕ} {d : Fin n→Point}

def edgeDir {ι : Type*} (rev : Bool) (x y : ι) : ι×ι := if rev then (y,x) else (x,y)

def Directed {K : DiagramLabels n} (a : Orientation K) (f : Finset (Fin n)) (rev : Bool)
    (i j : Fin n) := ∃ hf : f∈K.1,edgeDir rev i j∈tripleEdges (a.val ⟨f,hf⟩)

theorem either_dir {K : DiagramLabels n} (a : Orientation K) {f : Finset (Fin n)} (hf : f∈K.1)
    {i j : Fin n} (ne : i≠j) (hi : i∈f) (hj : j∈f) :
    (i,j)∈tripleEdges (a.val ⟨f,hf⟩) ∨ (j,i)∈tripleEdges (a.val ⟨f,hf⟩) := by
  let t := a.val ⟨f,hf⟩
  have vertices := (a.property.1 ⟨f,hf⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f at vertices
  rw [←vertices] at hi hj
  change (i,j)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) ∨
    (j,i)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n))
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi hj ⊢
  grind

theorem neighbor_dir {K : DiagramLabels n} (a : Orientation K) {f g : Finset (Fin n)} {rev : Bool}
    {i j : Fin n} (src : Directed a f rev i j) (hg : g∈K.1) (diff : f≠g)
    (ne : i≠j) (hi : i∈g) (hj : j∈g) : Directed a g rev j i := by
  obtain ⟨hf,found⟩ := src
  refine ⟨hg,?_⟩
  have stop (e : Fin n×Fin n) (p : e∈tripleEdges (a.val ⟨f,hf⟩))
      (q : e∈tripleEdges (a.val ⟨g,hg⟩)) : False :=
    diff (congrArg Subtype.val (a.property.2.1 _ _ e p q))
  have other := either_dir a hg ne hi hj
  cases rev <;> simp only [edgeDir,ite_true,ite_false,Bool.false_eq_true] at found ⊢ <;>
    grind

theorem rotate_dir {K : DiagramLabels n} (a : Orientation K) {i j k : Fin n} {rev : Bool}
    (_ij : i≠j) (ik : i≠k) (jk : j≠k) (h : Directed a {i,j,k} rev i j) :
    Directed a {i,j,k} rev j k ∧ Directed a {i,j,k} rev k i := by
  obtain ⟨hf,hit⟩ := h
  let t := a.val ⟨{i,j,k},hf⟩
  have v := (a.property.1 ⟨{i,j,k},hf⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))={i,j,k} at v
  have km : k∈({t.1,t.2.1,t.2.2}:Finset (Fin n)) := by rw [v];simp
  change edgeDir rev i j∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at hit
  refine ⟨⟨hf,?_⟩,⟨hf,?_⟩⟩ <;>
    change _∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) <;>
    cases rev <;> simp only [edgeDir,ite_true,ite_false,Bool.false_eq_true,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq] at hit km ⊢ <;> grind

theorem raw_dir_pos {K : DiagramLabels n} (a : Orientation K) {i j k : Fin n}
    (_ij : i≠j) (ik : i≠k) (jk : j≠k) (e : Directed a {i,j,k} false i j) :
    raw a d {i,j,k}=orient (d i) (d j) (d k)/2 := by
  obtain ⟨hf,hit⟩ := e
  let t := a.val ⟨{i,j,k},hf⟩
  have v := (a.property.1 ⟨{i,j,k},hf⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))={i,j,k} at v
  have m : k∈({t.1,t.2.1,t.2.2}:Finset (Fin n)) := by rw [v];simp
  change (i,j)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at hit
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit m
  rw [raw,dite_eq_left hf]
  change orient (d t.1) (d t.2.1) (d t.2.2)/2=orient (d i) (d j) (d k)/2
  rcases hit with ⟨eq₁,eq₂⟩|⟨eq₁,eq₂⟩|⟨eq₁,eq₂⟩
  · have eq₃ : k=t.2.2 := by grind
    rw [eq₁,eq₂,eq₃]
  · have eq₃ : k=t.1 := by grind
    rw [eq₁,eq₂,eq₃];dsimp [orient,cross,vsub];ring
  · have eq₃ : k=t.2.1 := by grind
    rw [eq₁,eq₂,eq₃];dsimp [orient,cross,vsub];ring

theorem raw_dir {K : DiagramLabels n} (a : Orientation K) {i j k : Fin n} {rev : Bool}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (h : Directed a {i,j,k} rev i j) :
    raw a d {i,j,k}=(if rev then -(orient (d i) (d j) (d k)) else orient (d i) (d j) (d k))/2 := by
  cases rev
  · exact raw_dir_pos a ij ik jk h
  · have e : Directed a {j,i,k} false j i := by rw [Finset.insert_comm j i];exact h
    have t := raw_dir_pos (d:=d) a ij.symm jk ik e
    rw [Finset.insert_comm j i] at t
    rw [t];dsimp [orient,cross,vsub];ring

end
end DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
