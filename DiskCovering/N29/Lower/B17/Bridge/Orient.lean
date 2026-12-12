module

public import DiskCovering.N29.Lower.B17.FourBridgeExit
meta import DiskCovering.N29.Lower.B17.FourBridgeExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum DiagramLabels Orientation PhysicalDiagram Rim positiveOwners toTriangle tripleArea tripleEdges)
open Geometry.Rod (orient orient_cyclic)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K10.Classification.SeventeenTen.BridgeChain
open DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem around {K : DiagramLabels n} (a : Orientation K) {i j k : Fin n} (ik : i≠k) (jk : j≠k)
    (face : ({i,j,k}:Finset (Fin n))∈K.1) (edge : (i,j)∈tripleEdges (a.val ⟨_,face⟩)) :
    (j,k)∈tripleEdges (a.val ⟨_,face⟩) ∧ (k,i)∈tripleEdges (a.val ⟨_,face⟩) ∧
      orient (d i) (d j) (d k)=tripleArea d (a.val ⟨_,face⟩) := by
  let f : ↥K.1 := ⟨_,face⟩
  let t := a.val f
  have vertices := (a.property.1 f).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))={i,j,k} at vertices
  have m : k∈({t.1,t.2.1,t.2.2}:Finset (Fin n)) := by rw [vertices];simp
  let edges : Finset (Fin n×Fin n) := {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}
  change (i,j)∈edges at edge
  change (j,k)∈edges ∧ (k,i)∈edges ∧ orient (d i) (d j) (d k)=orient (d t.1) (d t.2.1) (d t.2.2)
  simp only [edges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge m
  rcases edge with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · have g : k=t.2.2 := by grind
    simp [e,f,g,edges]
  · have g : k=t.1 := by grind
    refine ⟨by simp [f,g,edges],by simp [e,g,edges],?_⟩
    rw [e,f,g];exact (orient_cyclic _ _ _).symm
  · have g : k=t.2.1 := by grind
    refine ⟨by simp [f,g,edges],by simp [e,g,edges],?_⟩
    rw [e,f,g];exact orient_cyclic _ _ _

private theorem across {K : DiagramLabels n} (a : Orientation K) {f : ↥K.1} {i j k : Fin n}
    (ij : i≠j) (new : ({i,j,k}:Finset (Fin n))∈K.1) (diff : f.val≠{i,j,k})
    (edge : (j,i)∈tripleEdges (a.val f)) : (i,j)∈tripleEdges (a.val ⟨_,new⟩) := by
  let g : ↥K.1 := ⟨_,new⟩
  let t := toTriangle (a.val g)
  obtain ⟨v,ab,ac,bc⟩ := a.property.1 g
  have actual : t.Valid (⊤ : SimpleGraph (Fin n)) := ⟨ab,bc,ac.symm⟩
  have opts := (directed_or_swap_iff (⊤ : SimpleGraph (Fin n)) t actual i j).2
    ⟨ij,(by change i∈(toTriangle (a.val g)).vertices;rw [v];exact Finset.mem_insert_self _ _),
     (by change j∈(toTriangle (a.val g)).vertices;rw [v];simp [g])⟩
  rcases opts with ok|reverse
  · exact ok
  · exact (diff (congrArg Subtype.val (a.property.2.1 f g _ edge reverse))).elim

def dest (i : Slot) (jump : Bool) : Slot := if jump then i+2 else i+1

theorem end_links : ∀ (a : Slot) (t : Fin 6),t.val≤3 → ∀ s∈(window a t.val).powerset,
    Fits s a t → ∃ (b c : Bool) (j : Slot),
      {a,dest a b}∈sides s ∧ {j,dest j c}∈sides s ∧ dest j c=finish a t := by native_decide

/-- The directed base of an exterior SOO follows the ordered owner rim. A
skipped tip obtains that sign on the far side of its own original OOO. -/
theorem compressed (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (a : Orientation D.labels) {z : Fin n} (out : z∉positiveOwners d) (i : Slot) (b : Bool)
    (f : ({ownerAt D hb i,ownerAt D hb (dest i b),z}:Finset (Fin n))∈D.labels.1) :
    (ownerAt D hb i,ownerAt D hb (dest i b))∈tripleEdges (a.val ⟨_,f⟩) := by
  let o := ownerAt D hb
  have rim (k : Slot) : (o k,o (k+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have h := (by decide : ∀ j : Slot,j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2) i
  have x := (rim17 D hb).1.ne h.1
  have y := (rim17 D hb).1.ne h.2.1
  have w := (rim17 D hb).1.ne h.2.2
  cases b
  · exact rim_directed a x (rim i) f
  · have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
    have near (k : Slot) : o (k+1)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr (fill.rim_subset (rim_edge D hb k))
    have second : o (i+2)∈neighbors D.labels.1 (o (i+1)) := by simpa [show i+1+1=i+2 by abel] using near (i+1)
    have ch := adjacent_of_face f y (by simp) (by simp [dest])
    have ear := original_three D (near i) second (neighbor_symm ch)
    have rev := (around (d:=d) a y w ear (rim_directed a x (rim i) ear)).2.1
    apply across a y f _ rev
    intro eq
    change ({o i,o (i+1),o (i+2)}:Finset (Fin n))={o i,o (i+2),z} at eq
    have mem : z∈({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by rw [eq];simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e|e <;> exact out (e.symm ▸ own _)

theorem positive_flanks (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    {i : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) i t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (left : ({z,p,ownerAt D hb i}:Finset (Fin n))∈D.labels.1)
    (right : ({z,p,ownerAt D hb (finish i t)}:Finset (Fin n))∈D.labels.1) :
    0<orient (d p) (d (ownerAt D hb i)) (d z) ∧ 0<orient (d p) (d z) (d (ownerAt D hb (finish i t))) := by
  let o := ownerAt D hb
  let s := ownerSlots D hb z
  obtain ⟨b,c,j,first,last,ending⟩ := end_links i t small s (Finset.mem_powerset.mpr fit.2.2.2.1) fit
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation M
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have sep (k : Slot) : o k≠z ∧ o k≠p := ⟨fun e => zo (e ▸ own k),fun e => po (e ▸ own k)⟩
  have face (k : Slot) (m : Bool) (e : ({k,dest k m}:Finset Slot)∈sides s) :
      ({o k,o (dest k m),z}:Finset (Fin n))∈D.labels.1 := by
    have used := Finset.mem_filter.mp (actual.symm ▸ Finset.mem_image_of_mem (siteFace D hb z) e)
    have base : ({z,o k,o (dest k m)}:Finset (Fin n))∈D.labels.1 := by
      simpa only [siteFace,Finset.image_insert,Finset.image_singleton,o] using used.1
    have swap : ({o k,o (dest k m),z}:Finset (Fin n))={z,o k,o (dest k m)} := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [swap]
    exact base
  have leftRow := face i b first
  have rightRow := face j c last
  have leftKnown := (around (d:=d) a (sep i).1 (sep _).1 leftRow (compressed D hb a zo i b leftRow)).2.1
  have rightKnown := (around (d:=d) a (sep j).1 (sep _).1 rightRow (compressed D hb a zo j c rightRow)).1
  have l : ({o i,z,p}:Finset (Fin n))∈D.labels.1 := by
    have eq : ({o i,z,p}:Finset (Fin n))={z,p,o i} := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [eq]
    exact left
  have r : ({z,o (dest j c),p}:Finset (Fin n))∈D.labels.1 := by
    rw [ending,Finset.pair_comm (o (finish i t)) p]
    exact right
  have different (k : Slot) (m : Bool) (f : Finset (Fin n)) (yes : p∈f) :
      ({o k,o (dest k m),z}:Finset (Fin n))≠f := by
    intro eq;rw [←eq] at yes
    simp only [Finset.mem_insert,Finset.mem_singleton] at yes
    rcases yes with e|e|e
    · exact (sep _).2 e.symm
    · exact (sep _).2 e.symm
    · exact zp e.symm
  have lc := around (d:=d) a (sep _).2 zp l (across a (sep _).1 l (different i b _ (by simp)) leftKnown)
  have rc := around (d:=d) a zp (sep _).2 r (across a (sep _).1.symm r (different j c _ (by simp)) rightKnown)
  have L : 0<orient (d (o i)) (d z) (d p) := lc.2.2.symm ▸ pos _
  have R : 0<orient (d z) (d (o (dest j c))) (d p) := rc.2.2.symm ▸ pos _
  rw [ending] at R
  rw [orient_cyclic (d p) (d (o i)) (d z),orient_cyclic (d p) (d z) (d (o (finish i t)))]
  exact ⟨L,R⟩

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
