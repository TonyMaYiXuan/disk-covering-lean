module

public import DiskCovering.N24.Lower.B15.Rings.OriginalMesh
public import DiskCovering.N24.Lower.B15.Circle.SixGuardRadius

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Rings Rings.ActualClock Rings.OriginalMesh DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue
open scoped BigOperators Classical

def wordPrefix (w : Fin 8 → ℕ) (i : Fin 8) :=
  ((List.range i.val).map fun j=>w ⟨j%8,by omega⟩).sum

def shellVertex (i : Fin 8) := sh (Fin.castAdd 1 i)

def rimTriangle (w : Fin 8 → ℕ) (i : Fin 8) : RingFace :=
  (ow (wordPrefix w i),shellVertex ((finRotate 8).symm i),shellVertex i)

def singleTriangle (w : Fin 8 → ℕ) (i : Fin 8) : RingFace :=
  (shellVertex i,ow (wordPrefix w i),ow (wordPrefix w i+1))

def needed (g : Core) (w : Fin 8→ℕ) : List RingFace :=
  List.ofFn (deepTriple g)++List.ofFn (rimTriangle w)++
    ((List.finRange 8).filter fun i=>w i=1).map (singleTriangle w)

private theorem singleton_of_total {xs : List ℕ} (total : xs.sum=1)
    (pos : ∀ k∈xs,0<k) : xs=[1] := by
  cases xs with
  | nil => simp at total
  | cons a xs =>
    have first:=pos a (by simp)
    cases xs with
    | nil=>simp at total;rw [total]
    | cons b ys=>
      have second:=pos b (by simp)
      simp only [List.sum_cons] at total;omega

theorem necessary {W : Fin 8→List ℕ} {w : Fin 8→ℕ} {g : Core}
    (width : ∀ i,(W i).sum=w i) (positive : ∀ i k,k∈W i → 0<k)
    (t : RingFace) (hit : t∈needed g w) : t∈mesh g W := by
  have h (i : Fin 8) : offset W i.val=wordPrefix w i := by simp only [offset,wordPrefix,width]
  simp only [needed,List.mem_append,List.mem_ofFn,List.mem_map] at hit
  unfold mesh
  rcases hit with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,mem,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · apply List.mem_append_left _;apply List.mem_append_right _
    exact List.mem_ofFn.mpr ⟨i,by simp only [head,rimTriangle,shellVertex,h]⟩
  · have one : w i=1:=of_decide_eq_true (List.mem_filter.mp mem).2
    have atGuard := singleton_of_total ((width i).trans one) (positive i)
    have len : 0<(W i).length:=by simp [atGuard]
    let j : Fin (W i).length:=⟨0,len⟩
    apply List.mem_append_right _
    apply List.mem_flatMap.mpr;refine ⟨i,List.mem_finRange _,?_⟩
    apply List.mem_flatMap.mpr;refine ⟨j,List.mem_finRange _,?_⟩
    apply List.mem_cons.mpr;left
    simp [singleTriangle,shellVertex,j,before,atGuard,h]

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}

def AtFace (z : Fin 24→Fin D.m) (t : RingFace) : Prop :=
  ∃ f : D.Face,z t.1∈f.val ∧ z t.2.1∈f.val ∧ z t.2.2∈f.val

theorem original {W : Fin 8→List ℕ} {w : Fin 8→ℕ} {g : Core}
    (P : Placed D hb (codes g W))
    (width : ∀ i,(W i).sum=w i) (positive : ∀ i k,k∈W i → 0<k) :
    ∀ t∈needed g w,AtFace (D:=D) P.site t := by
  intro t hit;apply P.faces
  apply List.mem_map.mpr
  exact ⟨_,necessary width positive t hit,rfl⟩

def witness (z : Fin 24→Fin D.m) (t : RingFace) : Point :=
  if h : AtFace (D:=D) z t then D.witness (Classical.choose h) else (0,0)

def cornerAt (t : RingFace) (k : Fin 3) : Fin 24 :=
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

theorem clipped_rods (hu : D.rho≤comparisonRadius) {z : Fin 24→Fin D.m} {t : RingFace}
    (real : AtFace (D:=D) z t) (k : Fin 3) :
    sqDist (Circle.SixGuardRadius.clip (witness (D:=D) z t))
      (Circle.SixGuardRadius.clip (D.center (z (cornerAt t k))))≤1 := by
  apply Circle.SixGuardRadius.rods D.radius_nonneg hu
  rw [witness,dite_eq_left real]
  apply D.witness_rods
  obtain ⟨x,y,z'⟩:=Classical.choose_spec real
  fin_cases k <;> first | exact x | exact y | exact z'

end
end DiskCovering.N24.Lower.B15.Stride
