module

public import DiskCovering.N30.Lower.B15.PositiveCells.Gaps
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (InTriangle cross vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
variable (s : State D) {w : Leg D → ℝ} (H : Balanced s w)

def vertexLabel (f : D.Face) : Fin 3 ≃ Vertex f := (f.val.orderIsoOfFin f.card).toEquiv

include H in
/-- The three original membership labels are used even if one leg has zero
weight. A loaded face point is in its own limiting physical triangle, with
its stress fractions as the actual barycentric coordinates. -/
theorem face_coordinates (f : D.Face) (loaded : ∃ j : Vertex f,0<faceWeight w f j) :
    ∃ b : Fin 3 → ℝ,
      (∀ i,0≤b i ∧ (0<b i ↔ 0<faceWeight w f (vertexLabel f i))) ∧
      (∑ i,b i)=1 ∧
      (∑ i,b i*(s.c (f.labels i)).1)=(s.w f).1 ∧
      (∑ i,b i*(s.c (f.labels i)).2)=(s.w f).2 := by
  let e:=vertexLabel f
  let v (i : Fin 3):=faceWeight w f (e i)
  let W:=∑ i,v i
  have ev (i : Fin 3) : (e i).val=f.labels i := rfl
  have non (i : Fin 3) : 0≤v i := H.nonnegative _
  obtain ⟨j,hj⟩:=loaded
  have hn : 0<W := Finset.sum_pos' (s:=Finset.univ) (fun i _ => non i)
    ⟨e.symm j,Finset.mem_univ _,by simpa [v] using hj⟩
  have coord (k : Bool) : (∑ i,v i*part k (s.c (f.labels i)))=W*part k (s.w f) := by
    have he : (∑ i : Fin 3,faceWeight w f (e i) * part k (vsub (s.w f) (s.c (e i).val)))=0 :=
      (e.sum_comp (fun j : Vertex f => faceWeight w f j*part k (vsub (s.w f) (s.c j.val)))).trans (H.face f k)
    have diff (p q : Point) : part k (vsub p q)=part k p-part k q := by cases k <;> rfl
    simp only [ev,diff,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at he
    dsimp only [v,W]
    linarith only [he]
  refine ⟨fun i => v i/W,fun i => ⟨div_nonneg (non i) hn.le,div_pos_iff_of_pos_right hn⟩,?_,?_,?_⟩
  · rw [←Finset.sum_div,div_self hn.ne']
  · have h:=coord false
    simp only [part,Bool.false_eq_true,ite_false] at h
    simp_rw [div_mul_eq_mul_div]
    rw [←Finset.sum_div,h,mul_div_cancel_left₀ _ hn.ne']
  · have h:=coord true
    simp [part] at h
    simp_rw [div_mul_eq_mul_div]
    rw [←Finset.sum_div,h,mul_div_cancel_left₀ _ hn.ne']

include H in
/-- The side areas of the actual elementary subdivision are proportional to
the three original leg weights. In particular a positive leg produces the
original orientation on its opposite subtriangle. -/
theorem same_face_subdivision (f : D.Face) (loaded : ∃ j : Vertex f,0<faceWeight w f j) :
    let a:=s.c (f.labels 0)
    let b:=s.c (f.labels 1)
    let c:=s.c (f.labels 2)
    let z:=s.w f
    InTriangle a b c z ∧ ∃ t : Fin 3 → ℝ,
      (∀ k,0≤t k ∧ (0<t k ↔ 0<faceWeight w f (vertexLabel f k))) ∧
      orient b c z=t 0*orient a b c ∧ orient c a z=t 1*orient a b c ∧
      orient a b z=t 2*orient a b c := by
  obtain ⟨t,pt,hm,hx,hy⟩:=face_coordinates s H f loaded
  let A (i : Fin 3):=s.c (f.labels i)
  have chart : (![A 0,A 1,A 2] : Fin 3 → Point)=A := by funext i; fin_cases i <;> rfl
  refine ⟨⟨t,fun k => (pt k).1,hm,?_,?_⟩,t,pt,?_,?_,?_⟩
  · change (∑ i,t i*(![A 0,A 1,A 2] i).1)=_
    simpa only [chart] using hx
  · change (∑ i,t i*(![A 0,A 1,A 2] i).2)=_
    simpa only [chart] using hy
  all_goals
    change (∑ i,t i*(A i).1)=_ at hx
    change (∑ i,t i*(A i).2)=_ at hy
    simp only [Fin.sum_univ_three] at hx hy hm
    dsimp only [A] at hx hy
    dsimp only [orient,cross,vsub]
    rw [←hx,←hy]
  all_goals
    first
    | linear_combination -((s.c (f.labels 1)).1*(s.c (f.labels 2)).2-(s.c (f.labels 1)).2*(s.c (f.labels 2)).1)*hm
    | linear_combination -((s.c (f.labels 2)).1*(s.c (f.labels 0)).2-(s.c (f.labels 2)).2*(s.c (f.labels 0)).1)*hm
    | linear_combination -((s.c (f.labels 0)).1*(s.c (f.labels 1)).2-(s.c (f.labels 0)).2*(s.c (f.labels 1)).1)*hm

end
end DiskCovering.N30.Lower.B15.PositiveCells
