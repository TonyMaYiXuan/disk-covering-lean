module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
open DiskCovering.N29.Lower.Classification (Approximation CappedMinimum Rim StrictAt StrictOwner WeakOwner mem_positiveOwners positiveOwners)
open Geometry.Basic (PerturbationCurve cross length unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open scoped Classical
noncomputable section

def sites {n : ℕ} (d : Fin n→Point) (i : Fin n) := reflect (d i)
def rim (p : Rim) : Rim := ⟨reflect p.val,(reflect_norm p.val).trans p.property⟩
theorem twice (p : Point) : reflect (reflect p)=p := by ext <;> simp [reflect]
theorem injective : Function.Injective reflect:=fun _ _ h=>by simpa only [twice] using congrArg reflect h
theorem disk (p : Point) : inUnitDisk (reflect p) ↔ inUnitDisk p := by
  rw [unitDisk_iff,unitDisk_iff,reflect_norm]
theorem distance (p q : Point) : sqDist (reflect p) q=sqDist p (reflect q) := by
  conv_lhs=>rw [←twice q]
  rw [reflect_distance]
theorem covering {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : covers n d r) : covers n (sites d) r := by
  refine ⟨h.1,?_⟩
  intro p hp
  obtain ⟨i,dist⟩:=h.2 (reflect p) ((disk p).mpr hp)
  refine ⟨i,?_⟩
  change sqDist p (reflect (d i))≤r^2
  rw [←distance];exact dist
theorem private_points {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : PrivateWitnesses d r) : PrivateWitnesses (sites d) r := by
  intro i;obtain ⟨p,inside,close,more⟩:=h i
  exact ⟨reflect p,(disk p).mpr inside,by simpa only [sites,reflect_distance] using close,
    fun j ne=>by simpa only [sites,reflect_distance] using more j ne⟩
theorem minimum {M n : ℕ} {r : ℝ} {d : Fin n→Point} (h : CappedMinimum M n r d) :
    CappedMinimum M n r (sites d) := by
  refine ⟨⟨h.count_pos,h.count_le,covering h.covering,private_points h.privatePoints,fun i=>(disk _).mpr (h.inside i),
    injective.comp h.distinct,h.radius_min,h.count_min⟩,?_⟩
  intro i;simpa only [sites,reflect_norm] using h.radial_wall i

theorem strict_at {n : ℕ} (d : Fin n→Point) (i : Fin n) (p : Rim) : StrictAt (sites d) i (rim p) ↔ StrictAt d i p := by
  simp only [StrictAt,rim,sites,reflect_distance]
theorem weak {n : ℕ} (d : Fin n→Point) (i : Fin n) : WeakOwner (sites d) i ↔ WeakOwner d i := by
  constructor
  · rintro ⟨p,h⟩;exact ⟨rim p,fun j=>by simpa only [rim,sites,distance] using h j⟩
  · rintro ⟨p,h⟩;exact ⟨rim p,fun j=>by simpa only [rim,sites,reflect_distance] using h j⟩
theorem strict {n : ℕ} (d : Fin n→Point) (i : Fin n) : StrictOwner (sites d) i ↔ StrictOwner d i := by
  constructor
  · rintro ⟨p,h⟩;exact ⟨rim p,fun j hne=>by simpa only [rim,sites,distance] using h j hne⟩
  · rintro ⟨p,h⟩;exact ⟨rim p,fun j hne=>by simpa only [rim,sites,reflect_distance] using h j hne⟩
theorem positive {n : ℕ} (d : Fin n→Point) : positiveOwners (sites d)=positiveOwners d := by
  ext i;simpa only [mem_positiveOwners] using strict d i

theorem general {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : NormalizedCover d r) : NormalizedCover (sites d) r := by
  refine ⟨covering h.covering,fun i=>by simpa only [sites,reflect_norm] using h.radial_wall i,
    injective.comp h.distinct,?_,?_,?_⟩
  · intro i j k ij jk ik
    have flip : Geometry.Basic.PerturbationCurve.orientation (sites d i) (sites d j) (sites d k)=
        -Geometry.Basic.PerturbationCurve.orientation (d i) (d j) (d k):=by dsimp [Geometry.Basic.PerturbationCurve.orientation,sites,reflect,cross,vsub];ring
    rw [flip];exact neg_ne_zero.mpr (h.no_three_collinear i j k ij jk ik)
  · rintro i j k l ij ik il jk jl kl ⟨w,a,b,c⟩
    apply h.no_four_cocircular i j k l ij ik il jk jl kl
    exact ⟨reflect w,by simpa only [sites,distance] using a,by simpa only [sites,distance] using b,
      by simpa only [sites,distance] using c⟩
  · rintro i j k ij jk ik ⟨w,norm,a,b⟩
    apply h.no_boundary_circumcenter i j k ij jk ik
    exact ⟨reflect w,(reflect_norm _).trans norm,by simpa only [sites,distance] using a,by simpa only [sites,distance] using b⟩

theorem approximation {n : ℕ} {d e : Fin n→Point} {mark : Fin n→Rim} {r ε : ℝ} (h : Approximation d e mark r ε) :
    Approximation (sites d) (sites e) (rim ∘ mark) r ε := by
  refine ⟨?_,covering h.covering,general h.normalized,private_points h.privatePoints,?_,?_⟩
  · intro i;change length (vsub (reflected true (d i)) (reflected true (e i)))≤_
    rw [reflected_length_sub];exact h.moved i
  · intro i;simpa only [weak,strict] using h.owners i
  · intro i p;exact (strict_at e i _).mpr (h.marks i ((strict_at d i _).mp p))

theorem cell {n : ℕ} (d : Fin n→Point) (i : Fin n) (p : Point) :
    VoronoiCell (sites d) i (reflect p) ↔ VoronoiCell d i p := by simp only [VoronoiCell,sites,disk,reflect_distance]
theorem faces {n : ℕ} (d : Fin n→Point) : voronoiFaces (sites d)=voronoiFaces d := by
  ext f;rw [mem_voronoiFaces_iff,mem_voronoiFaces_iff]
  refine and_congr_right (fun _=>?_);constructor
  · rintro ⟨p,h⟩;exact ⟨reflect p,fun i hi=>(cell d i (reflect p)).mp (by simpa only [twice] using h i hi)⟩
  · rintro ⟨p,h⟩;exact ⟨reflect p,fun i hi=>(cell d i p).mpr (h i hi)⟩

theorem boundarySites {n : ℕ} (d : Fin n→Point) : unitBoundaryCells (sites d)=unitBoundaryCells d := by
  ext i;unfold unitBoundaryCells;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,sq,h⟩;exact ⟨reflect p,(reflect_norm _).trans sq,(cell d i (reflect p)).mp (by simpa only [twice] using h)⟩
  · rintro ⟨p,sq,h⟩;exact ⟨reflect p,(reflect_norm _).trans sq,(cell d i p).mpr h⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror
