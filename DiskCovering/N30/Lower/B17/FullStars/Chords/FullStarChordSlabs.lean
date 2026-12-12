module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes
public import DiskCovering.N30.Lower.B17.FullStars.FullStarRates
meta import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordSlabs
open DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open scoped BigOperators
structure Row where
  w : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  k : ℤ
  l : ℤ
  r : ℤ
  deriving Inhabited

def markedRow (d:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (left right:Bool):Row:=
  ⟨100000-(U marked d:ℤ),marked.flux+Fee marked d,
    if left then marked.mark else 0, if right then marked.mark else 0,
    B marked d,if right then 0 else marked.interface,if left then 0 else marked.interface⟩

def nodeIndex (n:ℕ):Fin 36865:=⟨min n 36864,by omega⟩
def corner (R:Row) (i j:ℕ):ℤ:=tick R.w R.a R.k (nodeIndex ((384-i)*96))+
  tick R.w R.b R.l (nodeIndex (i*j))+tick R.w R.c R.r (nodeIndex (i*(96-j)))

def raised (R:Row) (i:Fin 385):ℤ:= (List.range 97).foldl (fun m j=>max m (corner R i.val j)) (corner R i.val 0)
def degrees (R:Row):Vector ℤ 385:=Vector.ofFn (raised R)
def folded (R:Row) (i:Fin 193):ℤ:=max ((degrees R).get ⟨i.val,by omega⟩) ((degrees R).get ⟨384-i.val,by omega⟩)

def hPenalty (R:Row):ℚ:=((3*|R.w|+4*(|R.k|+|R.l|+|R.r|):ℤ):ℚ)/100000*(Energy.Analytic.GapSimplex.piUpper/384)^2/4
def tPenalty (R:Row):ℚ:=((2*|R.w|+4*(|R.l|+|R.r|):ℤ):ℚ)/100000*(Energy.Analytic.GapSimplex.piUpper/96)^2/4
def quote (R:Row) (i:Fin 193):ℚ:=(folded R i:ℚ)/Faces.FullFaceGrid.unit+hPenalty R+tPenalty R

private theorem fold_ge {α:Type} (f:α→ℤ) (xs:List α) (b:ℤ):
    b≤xs.foldl (fun m x=>max m (f x)) b ∧ ∀k∈xs,f k≤xs.foldl (fun m x=>max m (f x)) b:=by
  induction xs generalizing b with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨ge,all⟩:=ih (max b (f x))
    refine ⟨(le_max_left _ _).trans ge,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with h|h
    · subst k; exact (le_max_right _ _).trans ge
    · exact all k h

theorem original_node (R:Row) (i j:ℕ) (hi:i≤384) (hj:j≤96):
    profile (R.w/100000:ℝ) (R.a/100000:ℝ) (R.b/100000:ℝ) (R.c/100000:ℝ) (R.k/100000:ℝ)
      (R.l/100000:ℝ) (R.r/100000:ℝ) ((j:ℝ)/96) (Real.pi*i/384)≤(corner R i j:ℝ)/Faces.FullFaceGrid.unit:=by
  have bound₀:(384-i)*96≤36864:=by omega
  have bound₁:i*j≤36864:=by nlinarith only [Nat.mul_le_mul hi hj]
  have bound₂:i*(96-j)≤36864:=by clear bound₁;nlinarith only [Nat.mul_le_mul hi (Nat.sub_le 96 j)]
  have val {q:ℕ} (h:q≤36864):(nodeIndex q).val=q:=min_eq_left h
  have v:=cost R.w R.a R.k (nodeIndex ((384-i)*96))
  have w:=cost R.w R.b R.l (nodeIndex (i*j))
  have t:=cost R.w R.c R.r (nodeIndex (i*(96-j)))
  simp only [val bound₀] at v
  simp only [val bound₁] at w
  simp only [val bound₂] at t
  have h0:Faces.FullFace.node 36864 ((384-i)*96)=Real.pi-Real.pi*i/384:=by
    unfold Faces.FullFace.node B18.K9.Shell.Ears.NinePath.Ring.node;push_cast [Nat.cast_sub hi];ring
  have h1:Faces.FullFace.node 36864 (i*j)=(j:ℝ)/96*(Real.pi*i/384):=by
    unfold Faces.FullFace.node B18.K9.Shell.Ears.NinePath.Ring.node;push_cast;ring
  have h2:Faces.FullFace.node 36864 (i*(96-j))=(1-(j:ℝ)/96)*(Real.pi*i/384):=by
    unfold Faces.FullFace.node B18.K9.Shell.Ears.NinePath.Ring.node;push_cast [Nat.cast_sub hj];ring
  rw [h0] at v;rw [h1] at w;rw [h2] at t
  dsimp only [DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace.profile,Faces.FullFace.part,corner] at v w t ⊢
  push_cast
  simp only [mul_div_assoc,add_div] at v w t ⊢
  linarith only [v,w,t]

theorem one_node (R:Row) (i:Fin 193) (j:ℕ) (hj:j≤96) (reverse:Bool):
    let v:=if reverse then 384-i.val else i.val
    profile (R.w/100000:ℝ) (R.a/100000:ℝ) (R.b/100000:ℝ) (R.c/100000:ℝ) (R.k/100000:ℝ)
      (R.l/100000:ℝ) (R.r/100000:ℝ) ((j:ℝ)/96) (Real.pi*v/384)≤(folded R i:ℝ)/Faces.FullFaceGrid.unit:=by
  let v:Fin 385:=⟨if reverse then 384-i.val else i.val,by split <;> omega⟩
  have a:=original_node R v.val j (by omega) hj
  have b:= (fold_ge (corner R v.val) (List.range 97) (corner R v.val 0)).2 j (List.mem_range.mpr (by omega))
  have c:raised R v≤folded R i:=by
    cases rev:reverse <;> simp only [folded,degrees,Exact.Certificate.FiniteTable.vector_get_ofFn,v,rev,Bool.false_eq_true,ite_false,ite_true]
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact a.trans (div_le_div_of_nonneg_right (by exact_mod_cast b.trans c) (by norm_num [Faces.FullFaceGrid.unit,Faces.FullFaceGrid.precision]))

end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordSlabs
