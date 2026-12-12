module

public import DiskCovering.N29.Lower.B17.K11.Physical
public import DiskCovering.N29.Lower.B17.K11.Price

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open K11.Classification.SeventeenEleven (Original bound eccentricity markPay scaled shellPay)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- Local geometric hypotheses of the common marked SOO, jump and SSO
inequalities. They retain the actual deep label, shell and owner cycle,
with the mark recomputed from the original graph at every shell vertex. -/
structure MarkedRing (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (b : ℕ) where
  x : Fin n
  v : Fin b→Fin n
  o : Fin b→Fin n
  labels : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o
  oriented : ∀ i,0≤orient (d (v (finRotate b i))) (d (v i)) (d (o i))
  marked : Finset (Fin b)
  marks : marked=Finset.univ.filter (fun i => v i∈neighbors D.labels.1 x)
  doubleFace : ∀ i∈marked,finRotate b i∈marked → ({x,v i,v (finRotate b i)}:Finset (Fin n))∈D.labels.1
  step_ne : ∀ i : Fin b,i≠finRotate b i
  bases : Function.Injective (fun i : Fin b => ({i,finRotate b i}:Finset (Fin b)))
  ecc : length (scaled d x)≤(eccentricity:ℝ)
  bound : ∀ i,length (scaled d i)≤441631/100000
  shell_low : ∀ i∈shell Q (positiveOwners d) D.labels.1,(B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (scaled d i)
  owner_low : ∀ i∈positiveOwners d,(B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (scaled d i)
  rods : ∀ i∈neighbors D.labels.1 x,length (vsub (scaled d i) (scaled d x))≤2

variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {b : ℕ}

def Original.toMarked (T : Original D Q) : MarkedRing D Q 11 :=
  ⟨T.x,T.v,T.o,T.labels,T.oriented,T.marked,T.marks,T.doubleFace,by decide,by decide,
    T.mass.1,T.mass.2.1,T.mass.2.2.1,T.mass.2.2.2.1,T.mass.2.2.2.2.1⟩

theorem MarkedRing.image (T : MarkedRing D Q b) : T.marked.image T.v=neighbors D.labels.1 T.x∩shell Q (positiveOwners d) D.labels.1 := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hit : i ∈ Finset.univ.filter (fun k => T.v k ∈ neighbors D.labels.1 T.x) := T.marks ▸ hi
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hit).2,T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  · intro h
    obtain ⟨marked,hs⟩ := Finset.mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (T.labels.2.1.symm ▸ hs)
    exact Finset.mem_image.mpr ⟨i,T.marks.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,marked⟩,rfl⟩

def ringFace (T : MarkedRing D Q b) (i : Fin b) : Finset (Fin n) := {T.v i,T.v (finRotate b i),T.o i}
def ringDebit (T : MarkedRing D Q b) (i : Fin b) :=
  shellPay (length (scaled d (T.v i)))+(if i∈T.marked then markPay (length (scaled d (T.v i)))
    (length (vsub (scaled d (T.v i)) (scaled d T.x))) (sqNorm (scaled d T.x)) else 0)

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
