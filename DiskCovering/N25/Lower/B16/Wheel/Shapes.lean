module

public import DiskCovering.N25.Lower.B16.Wheel.Pocket

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Shapes
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.K9.Exterior.NineExterior DiskCovering.N25.Lower.B16.Wheel.Frame DiskCovering.N25.Lower.B16.Wheel.Pocket
open scoped Classical

abbrev Shape := Fin 8 → Nat

def limit (length : Nat) : Nat := if length=2 then 2 else if length=3 then 5 else 1

def position (w : Word) (i : Fin 8) (j : Nat) : Fin 25 :=
  if j=0 then shell i else DiskCovering.N25.Lower.B16.Wheel.Energy.first («prefix» w i.val+(j-1))

def face (w : Word) (i : Fin 8) (c s : Nat) : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple :=
  let n := w i+2
  (position w i c,position w i ((c+s+1)%n),position w i ((c+s+2)%n))

def Demands (s : Shape) (items : Array (Nat × Nat)) : Prop :=
  ∀ p∈items,p.1<8 ∧ s ⟨p.1%8,by omega⟩=p.2

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB) (m : CyclicMap 8)
local notation "w" => step m A.steps
local notation "L" => label C hB A m

def Realizes (s : Shape) : Prop :=
  (∀ i,s i<limit (w i)) ∧ ∀ (i : Fin 8),w i=2 ∨ w i=3 →
    ∀ j : Nat,j<w i → Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (face w i (s i) j)).image L)

private theorem centers4 (i : Fin 8) (len : w i=2)
    (complete : ∃ c : Fin 4,∀ j : Fin 4,j≠c →
      VoronoiAdjacent C.center (L (atVertex w i c)) (L (atVertex w i j))) :
    ∃ c : Fin 4,c.val<2 ∧
      (c.val=0 ↔ VoronoiAdjacent C.center (L (position w i 0)) (L (position w i 2))) ∧
      ∀ j : Fin 4,j≠c → VoronoiAdjacent C.center (L (atVertex w i c)) (L (atVertex w i j)) := by
  let adj := fun (a b : Fin 4) => VoronoiAdjacent C.center (L (atVertex w i a)) (L (atVertex w i b))
  have e0 : adj 0 1 := DiskCovering.N25.Lower.B16.Wheel.Pocket.sides C hB A m i (by omega : 4=w i+2) (by decide) (by decide) 0
  have e1 : adj 1 2 := DiskCovering.N25.Lower.B16.Wheel.Pocket.sides C hB A m i (by omega : 4=w i+2) (by decide) (by decide) 1
  have e2 : adj 2 3 := DiskCovering.N25.Lower.B16.Wheel.Pocket.sides C hB A m i (by omega : 4=w i+2) (by decide) (by decide) 2
  have e3 : adj 3 0 := DiskCovering.N25.Lower.B16.Wheel.Pocket.sides C hB A m i (by omega : 4=w i+2) (by decide) (by decide) 3
  by_cases mid : adj 0 2
  · refine ⟨0,by decide,⟨fun _ => mid,fun _ => rfl⟩,?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact e0
    · exact mid
    · exact e3.symm
  · obtain ⟨c,hc⟩ := complete
    have chord : adj 1 3 := by
      fin_cases c
      · exact (mid (hc 2 (by decide))).elim
      · exact hc 3 (by decide)
      · exact (mid (hc 0 (by decide)).symm).elim
      · exact (hc 1 (by decide)).symm
    refine ⟨1,by decide,⟨fun h => False.elim ((by decide : (1:Fin 4).val≠0) h),fun h => (mid h).elim⟩,?_⟩
    intro j hj
    fin_cases j
    · exact e0.symm
    · exact (hj rfl).elim
    · exact e1
    · exact chord

private theorem rotate_face {n : Nat} (i : Fin 8) (sz : n=w i+2) (lo : 4≤n) (hi : n≤5)
    (c : Fin n) (fan : ∀ j : Fin n,j≠c →
      VoronoiAdjacent C.center (L (atVertex w i c)) (L (atVertex w i j)))
    (j : Nat) (bound : j<w i) : Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (face w i c.val j)).image L) := by
  let a : Fin n := ⟨(c.val+j+1)%n,Nat.mod_lt _ (by omega)⟩
  let b : Fin n := ⟨(c.val+j+2)%n,Nat.mod_lt _ (by omega)⟩
  have ne (x : Nat) (pos : 0<x) (small : x<n) : (c.val+x)%n≠c.val := by
    have hc := c.isLt
    by_cases cut : c.val+x<n
    · rw [Nat.mod_eq_of_lt cut]; omega
    · have right : c.val+x=n+(c.val+x-n) := by omega
      rw [right,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
  have ha : a≠c := fun e => ne (j+1) (by omega) (by omega) (by simpa [a,Nat.add_assoc] using congrArg Fin.val e)
  have hb : b≠c := fun e => ne (j+2) (by omega) (by omega) (by simpa [b,Nat.add_assoc] using congrArg Fin.val e)
  have next : finRotate n a=b := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change ((c.val+j+1)%n+1)%n=(c.val+j+2)%n
    rw [Nat.mod_add_mod]
  have side := DiskCovering.N25.Lower.B16.Wheel.Pocket.sides C hB A m i sz lo hi a
  rw [next] at side
  have h := B15.K9.Exterior.NineExterior.Common.triangle (fan a ha) side (fan b hb).symm
  simpa only [DiskCovering.N25.Lower.B16.Wheel.Energy.members,face,Finset.image_insert,Finset.image_singleton,position,vertex,Function.Embedding.coeFn_mk,atVertex,←sz,a,b] using h

/-- The quadrilateral digit zero is chosen whenever the real shell touches
its middle owner. This rule commutes with reflection of the whole ring. -/
theorem measured (T : CatalogPlacement C hB) :
    ∃ s : Shape, Realizes C hB A m s ∧ ∀ i : Fin 8,w i=2 →
      (s i=0 ↔ VoronoiAdjacent C.center (L (position w i 0)) (L (position w i 2))) := by
  classical
  have localData (i : Fin 8) : ∃ k : Nat,k<limit (w i) ∧
      ((w i=2 ∨ w i=3) → ∀ j,j<w i → Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (face w i k j)).image L)) ∧
      (w i=2 → (k=0 ↔ VoronoiAdjacent C.center (L (position w i 0)) (L (position w i 2)))) := by
    by_cases q : w i=2
    · obtain ⟨c,small,middle,star⟩ := centers4 C hB A m i q
        (DiskCovering.N25.Lower.B16.Wheel.Pocket.fan C hB A m T i (by omega : 4=w i+2) (Or.inl rfl))
      exact ⟨c.val,by simpa [limit,q] using small,fun _ => rotate_face C hB A m i (by omega)
        (by decide) (by decide) c star,fun _ => middle⟩
    by_cases p : w i=3
    · obtain ⟨c,star⟩ := DiskCovering.N25.Lower.B16.Wheel.Pocket.fan C hB A m T i (by omega : 5=w i+2) (Or.inr rfl)
      refine ⟨c.val,by simp [limit,p],fun _ => rotate_face C hB A m i
        (by omega) (by decide) (by decide) c star,fun h => (q h).elim⟩
    · exact ⟨0,by simp [limit,q,p],fun hh => False.elim (hh.elim q p),fun h => (q h).elim⟩
  choose s bounds stars mid using localData
  exact ⟨s,⟨bounds,stars⟩,mid⟩

end DiskCovering.N25.Lower.B16.Wheel.Shapes
