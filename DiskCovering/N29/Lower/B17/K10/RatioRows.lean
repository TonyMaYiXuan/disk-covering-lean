module

public import DiskCovering.N29.Lower.B17.K10.DeepRatio

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (cross dot length_sq sqDist_pos sqNorm vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open scoped Classical
noncomputable section

/-- Right-upper-entry convention for the Hermitian two-site matrix. -/
def row (xx yy re im : ℝ) (X Y : Point) := xx*sqNorm X+yy*sqNorm Y+2*re*dot X Y-2*im*cross X Y

def halfWidthSq (a b c d : ℝ) := ((b-a)^2+(d-c)^2)/4
def centerSq (a b c d : ℝ) := ((a+b)/2)^2+((c+d)/2)^2
def InRectangle (a b c d : ℝ) (v : Point) := a≤v.1 ∧ v.1≤b ∧ c≤v.2 ∧ v.2≤d

theorem moments {X Y : Point} (pos : 0<sqNorm Y) :
    dot X Y=(ratio X Y).1*sqNorm Y ∧ cross X Y= -(ratio X Y).2*sqNorm Y ∧
      sqNorm X=((ratio X Y).1^2+(ratio X Y).2^2)*sqNorm Y := by
  unfold ratio
  dsimp only
  have flip : cross X Y= -cross Y X := by dsimp [cross];ring
  refine ⟨?_,?_,?_⟩
  · field_simp [pos.ne']
  · rw [flip];field_simp [pos.ne']
  · calc
      sqNorm X = ((dot X Y)^2+(cross Y X)^2)/sqNorm Y := by
        rw [gram]
        exact (mul_div_cancel_right₀ _ pos.ne').symm
      _ = _ := by field_simp [pos.ne']

def FarRows (a b c d : ℝ) (X Y : Point) :=
  row 1 (centerSq a b c d-halfWidthSq a b c d) (-(a+b)/2) (-(c+d)/2) X Y≤0 ∧
      row 0 a (-(1/2)) 0 X Y≤0 ∧ row 0 (-b) (1/2) 0 X Y≤0 ∧
      row 0 c 0 (-(1/2)) X Y≤0 ∧ row 0 (-d) 0 (1/2) X Y≤0

/-- Four side half-planes and their common squared-distance disk. All
five constraints evaluate on the same actual two planar vectors. -/
theorem far_rows {X Y : Point} {a b c d : ℝ} (pos : 0<sqNorm Y) (box : InRectangle a b c d (ratio X Y)) :
    FarRows a b c d X Y := by
  let u:=(ratio X Y).1;let v:=(ratio X Y).2
  change a≤u ∧ u≤b ∧ c≤v ∧ v≤d at box
  obtain ⟨re,im,norm⟩:=moments (X:=X) pos
  change dot X Y=u*sqNorm Y at re
  change cross X Y= -v*sqNorm Y at im
  change sqNorm X=(u^2+v^2)*sqNorm Y at norm
  obtain ⟨au,ub,cv,vd⟩:=box
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr ub)) pos.le
  have k := mul_nonneg (mul_nonneg (sub_nonneg.mpr cv) (sub_nonneg.mpr vd)) pos.le
  dsimp only [FarRows,row,centerSq,halfWidthSq]
  rw [norm,re,im]
  exact ⟨by nlinarith only [h,k],by linarith only [mul_le_mul_of_nonneg_right au pos.le],
    by linarith only [mul_le_mul_of_nonneg_right ub pos.le],by linarith only [mul_le_mul_of_nonneg_right cv pos.le],
    by linarith only [mul_le_mul_of_nonneg_right vd pos.le]⟩

def ChordRow (a b c d : ℝ) (X Y : Point) :=
  row (1+(a+b)+centerSq a b c d-halfWidthSq a b c d) (centerSq a b c d-halfWidthSq a b c d)
      (halfWidthSq a b c d-(a+b)/2-centerSq a b c d) (-(c+d)/2) X Y≤0

/-- A rectangle for tau=X/(Y-X) yields the original XX, YY and signed
off-diagonal XY terms after expansion in the actual X,Y coordinates. -/
theorem chord_row {X Y : Point} {a b c d : ℝ} (pos : 0<sqNorm (vsub Y X))
    (box : InRectangle a b c d (ratio X (vsub Y X))) :
    ChordRow a b c d X Y := by
  have given:=(far_rows pos box).1
  change row 1 (centerSq a b c d-halfWidthSq a b c d) (-(a+b)/2) (-(c+d)/2) X (vsub Y X)≤0 at given
  unfold ChordRow
  convert given using 1
  dsimp [row,vsub,dot,cross,sqNorm,centerSq,halfWidthSq]
  ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def ActualRows (_D : PhysicalDiagram d mark r) (x y : Fin n) : Prop :=
  let X:=scaled d x;let Y:=scaled d y
  ∀ a b c e : ℝ,(InRectangle a b c e (ratio X Y) → FarRows a b c e X Y) ∧
    (InRectangle a b c e (ratio X (vsub Y X)) → ChordRow a b c e X Y)

theorem actual {D : PhysicalDiagram d mark r} {x y : Fin n} (M : CappedMinimum 29 n r d)
    (ne : x≠y) (feasible : RatioSector D x y) : ActualRows D x y := by
  have fpos : 0<sqNorm (scaled d y) := length_sq _ ▸ sq_pos_of_pos feasible.1
  have eq := (scaled_injective M).ne ne
  have cpos : 0<sqNorm (vsub (scaled d y) (scaled d x)) := sqDist_pos eq.symm
  intro a b c e
  exact ⟨far_rows fpos,chord_row cpos⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio
