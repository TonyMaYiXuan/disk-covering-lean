module

public import DiskCovering.N28.Lower.Minimality.FanCut16
public import DiskCovering.N28.Lower.B16.OuterBand

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le unitBoundaryCells)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.FiveStar Classification.ActualCentral B16.Classification.ActualCentral
open Classification.OwnerCycleRotation (shifted next_shift)
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} {h16 : C.count=16} {a : Fin 16}

theorem scaled_side {n : ℕ} {d : Fin n → Point} {f : VoronoiFace d} (hn : NormalizedCover d upperRadius) {u v : Fin n}
    (hu : u∈f.val) (hv : v∈f.val) : sqDist (point (d u)) (point (d v))≤4 := by
  have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (c:=f.witness) (r:=upperRadius)
    (by rw [sqDist_swap]; exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ hu))
    (by rw [sqDist_swap]; exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ hv))
  have E := mul_le_mul_of_nonneg_left h (sq_nonneg upperRadius⁻¹)
  have nz : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have q : upperRadius⁻¹^2*(4*upperRadius^2)=4 := by field_simp [nz]
  rw [q] at E
  exact (sqDist_scale _ _ _).le.trans E

theorem scaled_area {n : ℕ} {d : Fin n → Point} {f : VoronoiFace d} {u v w : Fin n} (K : Corner f u v w) :
    value f=faceArea (point (d u)) (point (d v)) (point (d w)) := by
  simp only [value,K.area,faceArea,scale_cross]; ring

theorem owner_cost (h16 : C.count=16) (a i : Fin 16) :
    ownerCost C (shifted h16 a i)=cross (pa h16 a i) (pa h16 a (i+1))/2 := by
  change cross _ (point (d (C.owner (C.next (shifted h16 a i)))))/2=_
  rw [next_shift]
  rfl

def fanOwnerIndex : Fin 5 → Fin 16 := Fin.castLE (by decide)

private theorem head4 : arc false=({0,1,2,3}:Finset (Fin 16)) := by decide
private theorem sum4 (f : Fin 16 → ℝ) : (∑ j∈arc false,f j)=f 0+f 1+f 2+f 3 := by
  have h0 : (0 : Fin 16) ∉ ({1,2,3} : Finset (Fin 16)) := by decide
  have h1 : (1 : Fin 16) ∉ ({2,3} : Finset (Fin 16)) := by decide
  have h2 : (2 : Fin 16) ∉ ({3} : Finset (Fin 16)) := by decide
  simp only [head4, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton, add_assoc]

private theorem head3 : arc true=({0,1,2}:Finset (Fin 16)) := by decide

/-- Three consecutive neighbor labels yield the original triangle, with the
outer edge in its forced direction. Its face is therefore the one assigned
to this original owner interval. -/
theorem ordered_triangle (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (y : Fin 27) (_hy : y∉unitBoundaryCells d) (j : Fin 16)
    (h₀ : VoronoiAdjacent d y (owner h16 a j)) (h₁ : VoronoiAdjacent d y (owner h16 a (j+1))) :
    ∃ f : VoronoiFace d,Corner f (owner h16 a j) (owner h16 a (j+1)) y := by
  let i := shifted h16 a j
  have next : owner h16 a (j+1)=C.owner (C.next i) := congrArg C.owner (next_shift h16 a j).symm
  have bc : VoronoiAdjacent d (owner h16 a j) (owner h16 a (j+1)) := by
    rw [next]; exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) i
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp bc h₁.symm h₀
  have he : (owner h16 a j,owner h16 a (j+1))∈sides f := by
    rw [next]
    apply boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) i f
    · rw [hf]; simp [i,owner]
    · rw [←next,hf]; simp
  obtain ⟨w,K⟩ := corner_of_edge hn f he
  have hw : w∈f.val := by rw [K.vertices]; simp
  rw [hf] at hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  exact ⟨f,((hw.resolve_left K.ib.symm).resolve_left K.ab.symm) ▸ K⟩

theorem no_four (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (h16 : C.count=16) (a : Fin 16) {y : Fin 27} (hy : y∉unitBoundaryCells d)
    (h : ∀ j : Fin 5,VoronoiAdjacent d y (owner h16 a (fanOwnerIndex j))) : False := by
  let l (j : Fin 4) := fanOwnerIndex j.castSucc
  have lj (j : Fin 4) : l j+1=fanOwnerIndex j.succ := by fin_cases j <;> decide
  choose F k using fun j : Fin 4 => ordered_triangle (h16:=h16) (a:=a) hn hs hp y hy (l j)
    (h j.castSucc) (by rw [lj]; exact h j.succ)
  let o := owner h16 a
  have edge (j : Fin 4) : (o (l j),o (l j+1))∈sides (F j) := by
    rw [(k j).edges]
    exact Finset.mem_insert_self _ _
  have inj : Function.Injective F := by
    intro i j eq
    have he := edge i
    rw [eq,(k j).edges] at he
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
    have n (i : Fin 16) : o i≠y := fun he => hy (he ▸ C.owner_boundary (shifted h16 a i))
    rcases he with he|he|he
    · exact Fin.ext (congrArg (fun t : Fin 16 => t.val) (o.injective he.1))
    · exact (n _ he.2).elim
    · exact (n _ he.1).elim
  let P : Cut false h16 a := {
    site := point (d y)
    faces := ⟨F,inj⟩
    left := scaled_side (f:=F 0) hn
      (show o 0∈(F 0).val from by rw [(k 0).vertices]; exact Finset.mem_insert_self _ _)
      (by rw [(k 0).vertices]; simp)
    right := scaled_side (f:=F 3) hn
      (show o 4∈(F 3).val from by rw [(k 3).vertices]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [(k 3).vertices]; simp)
    area := by
      change (∑ j : Fin 4, value (F j)) = _
      rw [sum4, Fin.sum_univ_four, scaled_area (k 0), scaled_area (k 1),
        scaled_area (k 2), scaled_area (k 3)]
      simp_rw [owner_cost]
      let p := pa h16 a
      let w := point (d y)
      change faceArea (p 0) (p 1) w+faceArea (p 1) (p 2) w+faceArea (p 2) (p 3) w+faceArea (p 3) (p 4) w=
        ((cross (p 0) (p 1)/2+cross (p 1) (p 2)/2)+cross (p 2) (p 3)/2)+cross (p 3) (p 4)/2-
          cross (p 0) (p 4)/2+faceArea (p 0) (p 4) w
      dsimp only [faceArea,cross]; ring }
  exact P.excluded hn

/-- Once all eleven sites are in the block, an exterior shell fan has at
most three original owner intervals. This statement counts its genuine
oriented path, including both initial and terminal switch sites. -/
theorem advance_le_three (A : Frame d σ C) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (h16 : C.count=16)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (i : Fin A.rim.size) : A.advance i≤3 := by
  by_contra! hlarge
  let u (j : Fin 5) : Fin (A.advance i+1) := ⟨j.val,by omega⟩
  let o (j : Fin 5) := A.ownerAt hQ i (u j)
  let e := finCongr h16.symm
  let start := e.symm (o 0)
  have seq (j : Fin 5) : shifted h16 start (fanOwnerIndex j)=o j := by
    induction j using Fin.induction with
    | zero =>
      change e (start + (0 : Fin 16)) = o 0
      rw [add_zero]
      exact e.apply_symm_apply _
    | succ j ih =>
      have hl : fanOwnerIndex j.succ=fanOwnerIndex j.castSucc+1 := by fin_cases j <;> decide
      rw [hl,←next_shift,ih]
      exact (A.ownerAt_next hQ ho i ⟨j.val,by omega⟩).symm
  have n := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  apply no_four hn hs hp h16 start n
  intro j
  have hm : C.owner (o j) ∈ neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d := by
    rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) hQ i]
    exact Finset.mem_image.mpr ⟨u j,Finset.mem_univ _,rfl⟩
  change VoronoiAdjacent d (A.rim.vertex i) (C.owner (shifted h16 start (fanOwnerIndex j)))
  rw [seq j]
  exact mem_neighbors.mp (Finset.mem_inter.mp hm).1

end
end DiskCovering.N28.Lower.Minimality.TwoSideCapacity
