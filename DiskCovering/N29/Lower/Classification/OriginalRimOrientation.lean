module

public import DiskCovering.N29.Lower.Classification.OriginalAreaAngles
public import DiskCovering.N29.Lower.Classification.OriginalFaceArea

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalArea
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

/-- Orientation of a specified original outer face is forced by the unmatched
directed edge and its unique incident face on the same weak triangulation. -/
theorem rim_directed (a : Orientation D.labels) {i j k : Fin n} (ij : i≠j)
    (rim : (i,j)∈D.labels.2) (face : ({i,j,k}:Finset (Fin n))∈D.labels.1) :
    (i,j)∈tripleEdges (a.val ⟨{i,j,k},face⟩) := by
  let f : ↥D.labels.1 := ⟨{i,j,k},face⟩
  let pair : Finset (Fin n) := {i,j}
  let incid := D.labels.1.filter (fun g => pair⊆g)
  have und : pair∈D.labels.2.image (fun ab => ({ab.1,ab.2}:Finset (Fin n))) :=
    Finset.mem_image_of_mem _ rim
  have pf : pair⊆f.val := by simp [pair,f,Finset.insert_subset_iff]
  have cnt := D.incidences.recurs.edge_incidence face pf (by simp [pair,ij])
  rw [ite_eq_left und] at cnt
  have only : incid={f.val} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨face,pf⟩)) (by simpa [incid] using cnt.le)).symm
  rw [←a.property.2.2] at rim
  obtain ⟨g,_,used⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp rim).1
  let t := a.val g
  have vg := (a.property.1 g).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=g.val at vg
  have sub : pair⊆g.val := by
    rw [←vg];change (i,j)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at used
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [pair,Finset.insert_subset_iff]
  have gf : g=f := Subtype.ext (Finset.mem_singleton.mp (only ▸ (Finset.mem_filter.mpr ⟨g.property,sub⟩ : g.val∈incid)))
  change (i,j)∈tripleEdges (a.val f)
  rw [←gf]
  exact used

theorem rim_raw (a : Orientation D.labels) {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rim : (i,j)∈D.labels.2) (h : ({i,j,k}:Finset (Fin n))∈D.labels.1) :
    raw a d {i,j,k}=orient (d i) (d j) (d k)/2 := by
  let f : ↥D.labels.1 := ⟨{i,j,k},h⟩
  let t := a.val f
  obtain ⟨v,ab,ac,bc⟩ := a.property.1 f
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))={i,j,k} at v
  have m : k∈({t.1,t.2.1,t.2.2}:Finset (Fin n)) := by rw [v];simp
  have edge := rim_directed a ij rim h
  change (i,j)∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)) at edge
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge m
  rw [raw,dite_eq_left h]
  change orient (d t.1) (d t.2.1) (d t.2.2)/2=orient (d i) (d j) (d k)/2
  have rot (x y z : Point) : orient x y z=orient y z x := by dsimp [orient,cross,vsub];ring
  rcases edge with ⟨e₁,e₂⟩|⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · have e₃ : k=t.2.2 := by grind
    rw [e₁,e₂,e₃]
  · have e₃ : k=t.1 := by grind
    rw [e₁,e₂,e₃,rot (d t.1) (d t.2.1) (d t.2.2)]
  · have e₃ : k=t.2.1 := by grind
    rw [e₁,e₂,e₃,←rot (d t.2.2) (d t.1) (d t.2.1)]

theorem raw_stokes {K : DiagramLabels n} (a : Orientation K) (d : Fin n→Point) :
    ∑ f∈K.1,raw a d f=∑ ij∈K.2,cross (d ij.1) (d ij.2)/2 := by
  let cost := fun e : Fin n×Fin n => cross (d e.1) (d e.2)/2
  have H := a.integral cost (fun e => by dsimp [cost,cross]; ring)
  rw [←H,←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro f _
  let t := a.val f
  obtain ⟨_,ab,ac,bc⟩ := a.property.1 f
  have x : (t.1,t.2.1)≠(t.2.1,t.2.2) := fun h => ab (congrArg Prod.fst h)
  have y : (t.1,t.2.1)≠(t.2.2,t.1) := fun h => ac (congrArg Prod.fst h)
  have z : (t.2.1,t.2.2)≠(t.2.2,t.1) := fun h => bc (congrArg Prod.fst h)
  rw [raw,dite_eq_left f.property]
  change orient (d t.1) (d t.2.1) (d t.2.2)/2=
    ∑ ij∈({(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}:Finset (Fin n×Fin n)),cost ij
  simp [cost,x,y,z,orient,cross,vsub]; ring


/-- Simultaneous budgets for the original owner polygon and for the remainder
after subtracting selected, genuinely oriented SOO faces. -/
theorem strip_budget (a : Orientation D.labels) (cov : covers n d r)
    {U : Finset (Finset (Fin n))} (sub : U⊆D.labels.1) :
    (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)-(∑ f∈U,raw a d f)≤
      ((D.labels.1.card-U.card:ℕ):ℝ)*faceCap*r^2 := by
  have total := Finset.sum_sdiff (f:=raw a d) sub
  rw [raw_stokes] at total
  have upper : (∑ f∈D.labels.1\U,raw a d f)≤∑ _f∈D.labels.1\U,(faceCap:ℝ)*r^2 :=
    Finset.sum_le_sum (fun f hf => raw_cap a cov (Finset.mem_sdiff.mp hf).1)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset sub,nsmul_eq_mul] at upper
  linarith only [total,upper]

end
end DiskCovering.N29.Lower.Classification.OriginalArea
