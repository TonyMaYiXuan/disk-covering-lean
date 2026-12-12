module

public import DiskCovering.N25.Lower.B16.Wheel.Sparse
public import DiskCovering.N25.Lower.Classification.Annulus.SmallPolygon

@[expose] public section

/-! Measured sectors with two or three successive outside steps are actual
quadrilaterals or pentagons. The pending orientation of the whole diagram
acts on both the exterior owners and central shell sites. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Pocket
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B15.K9.Exterior.NineExterior
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B16.Wheel.Frame
open scoped Classical

def atVertex {n : Nat} (w : Word) (i : Fin 8) (j : Fin n) : Fin 25 :=
  if j.val=0 then shell i else DiskCovering.N25.Lower.B16.Wheel.Energy.first («prefix» w i.val+(j.val-1))

theorem vertex_inj {n : Nat} (w : Word) (i : Fin 8) (bounded : n≤6) :
    Function.Injective (atVertex (n:=n) w i) := by
  intro a b h
  have hv := congrArg Fin.val h
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  by_cases x : a.val=0 <;> by_cases y : b.val=0 <;>
    simp only [atVertex,x,y,ite_true,ite_false,DiskCovering.N25.Lower.B16.Wheel.Energy.first,shell,Fin.val_mk] at hv <;> omega

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB) (m : CyclicMap 8)
local notation "w" => step m A.steps
local notation "L" => label C hB A m

theorem owner_edge (k : Nat) : VoronoiAdjacent C.center (L (DiskCovering.N25.Lower.B16.Wheel.Energy.first k)) (L (DiskCovering.N25.Lower.B16.Wheel.Energy.first (k+1))) := by
  let a : Fin 16 := ⟨k%16,by omega⟩
  let p := phase C hB A m
  let b := index16 C hB ⟨p.index a.val,p.index_lt _⟩
  have hit (v : Fin 25) (ok : RawIncidence (.anchor a) (.center v)) :
      VoronoiCell C.center (L v) (C.boundary.switch b) := by
    rcases actualSwitchOwner C hB p (core m) a v ok with f|g
    · change VoronoiCell C.center (actualSites C hB p (core m) v) _
      rw [f]; exact (C.boundary.switch_cells b).1
    · change VoronoiCell C.center (actualSites C hB p (core m) v) _
      rw [g]; exact (C.boundary.switch_cells b).2
  refine ⟨(label C hB A m).injective.ne ?_,C.boundary.switch b,hit _ (Or.inl rfl),hit _ (Or.inr ?_)⟩
  · intro e
    have ve := congrArg Fin.val e
    change k%16=(k+1)%16 at ve
    omega
  · change (k+1)%16=(k%16+1)%16
    omega

noncomputable def vertex {n : Nat} (i : Fin 8) (bounded : n≤6) : Fin n ↪ Fin C.m :=
  ⟨fun j => L (atVertex w i j),(label C hB A m).injective.comp (vertex_inj w i bounded)⟩

theorem last_prefix (i : Fin 8) : «prefix» w (i.val+1)=«prefix» w i.val+w i := by
  rw [«prefix»,show (⟨i.val%8,by omega⟩:Fin 8)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem sides {n : Nat} (i : Fin 8) (hn : n=w i+2) (lo : 4≤n) (hi : n≤5)
    (j : Fin n) : VoronoiAdjacent C.center (vertex C hB A m i (by omega : n≤6) j)
      (vertex C hB A m i (by omega : n≤6) (finRotate n j)) := by
  have vn : (finRotate n j).val=(j.val+1)%n := DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j
  have lt := j.isLt
  by_cases start : j.val=0
  · have en : (finRotate n j).val=1 := by rw [vn,start]; exact Nat.mod_eq_of_lt (by omega)
    change VoronoiAdjacent C.center (L (atVertex w i j)) (L (atVertex w i (finRotate n j)))
    dsimp only [atVertex]
    rw [ite_eq_left start, en]
    simpa [DiskCovering.N25.Lower.B16.Wheel.Frame.start] using (shell_start C hB A m i).symm
  by_cases last : j.val+1=n
  · have en : (finRotate n j).val=0 := by rw [vn,last,Nat.mod_self]
    have length : j.val-1=w i := by omega
    change VoronoiAdjacent C.center (L (atVertex w i j)) (L (atVertex w i (finRotate n j)))
    dsimp only [atVertex]
    rw [ite_eq_right start, en]
    simpa only [ite_true,length,finish,last_prefix C hB A m] using
      shell_finish C hB A m i
  · have en : (finRotate n j).val=j.val+1 := by rw [vn,Nat.mod_eq_of_lt (by omega)]
    have e : «prefix» w i.val+j.val=(«prefix» w i.val+(j.val-1))+1 := by omega
    change VoronoiAdjacent C.center (L (atVertex w i j)) (L (atVertex w i (finRotate n j)))
    dsimp only [atVertex]
    rw [ite_eq_right start, en, ite_eq_right (by omega : j.val + 1 ≠ 0), Nat.add_sub_cancel, e]
    exact owner_edge C hB A m («prefix» w i.val+(j.val-1))

theorem outer_sides {n : Nat} (i : Fin 8) (lo : 4≤n) (hi : n≤5) (j : Fin n) :
    vertex C hB A m i (by omega : n≤6) j∈unitBoundaryCells C.center ∨
    vertex C hB A m i (by omega : n≤6) (finRotate n j)∈unitBoundaryCells C.center := by
  have outer (v : Fin n) (ne : v.val≠0) :
      vertex C hB A m i (by omega : n≤6) v∈unitBoundaryCells C.center := by
    change L (atVertex w i v)∈unitBoundaryCells C.center
    rw [atVertex,ite_eq_right ne,label_number]
    exact (C.boundary.owner_range _).mpr ⟨_,rfl⟩
  by_cases start : j.val=0
  · right
    exact outer _ (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,start,Nat.mod_eq_of_lt (by omega)]; decide)
  · exact Or.inl (outer j start)

theorem remote {n : Nat} (T : CatalogPlacement C hB) (V : Fin n ↪ Fin C.m) (hi : n≤5) :
    ∃ t : Fin C.centralBoundary.size,C.centralBoundary.support t∉Classification.Annulus.LocalFilling.vertices C V := by
  by_contra! h
  let p := fun v : Fin 16 => C.boundary.owner (index16 C hB v)
  have inj : Function.Injective p := C.boundary.owner_injective.comp (index16 C hB).injective
  have sub : (Finset.univ.image (support C hB)).image p⊆Classification.Annulus.LocalFilling.vertices C V := by
    intro x hx
    obtain ⟨_,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    change C.boundary.owner (C.centralSupporter _ _)∈_
    rw [C.centralSupporter_owner]
    exact h _
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at count
  have imageBound : (Classification.Annulus.LocalFilling.vertices C V).card≤(Finset.univ : Finset (Fin n)).card :=
    Finset.card_image_le
  have upper : (Classification.Annulus.LocalFilling.vertices C V).card≤n := by simpa using imageBound
  have lower := seven C hB T
  omega

theorem fan (T : CatalogPlacement C hB) {n : Nat} (i : Fin 8) (hn : n=w i+2) (size : n=4 ∨ n=5) :
    ∃ c : Fin n,∀ j : Fin n,j≠c →
      VoronoiAdjacent C.center (L (atVertex w i c)) (L (atVertex w i j)) := by
  have lo : 4≤n := by omega
  have hi : n≤5 := by omega
  let v := vertex C hB A m i (by omega : n≤6)
  obtain ⟨t,h⟩ := remote C hB T v hi
  exact Classification.Annulus.SmallPolygon.actual C v (sides C hB A m i hn lo hi) size
    (Classification.B16CoreActual.central_eq_interior C hB) (outer_sides C hB A m i lo hi)
    C.centralBoundary t h

end DiskCovering.N25.Lower.B16.Wheel.Pocket
