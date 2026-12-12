module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordSlabs

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordEnvelope
open DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordSlabs DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace Real
open Set (Icc)
noncomputable section

def phi (R:Row):ℝ→ℝ→ℝ:=profile (R.w/100000:ℝ) (R.a/100000:ℝ) (R.b/100000:ℝ)
  (R.c/100000:ℝ) (R.k/100000:ℝ) (R.l/100000:ℝ) (R.r/100000:ℝ)
def node (n:ℕ):ℝ:=Real.pi*n/384
def side (rev:Bool) (x:ℝ):ℝ:=if rev then Real.pi-x else x

theorem locate {n:ℕ} (np:0<n) {x:ℝ} (range:x∈Icc (0:ℝ) n):
    ∃i:Fin n,∃a:ℝ,a∈Icc (0:ℝ) 1 ∧ x=i.val+a:=by
  by_cases endpt:x=(n:ℝ)
  · let i:Fin n:=⟨n-1,by omega⟩
    refine ⟨i,1,⟨by norm_num,le_rfl⟩,?_⟩
    rw [endpt]
    dsimp only [i]
    push_cast [Nat.cast_sub np]
    ring
  · have lt:x<(n:ℝ):=lt_of_le_of_ne range.2 endpt
    have l:=(Nat.floor_le range.1)
    have u:=Nat.lt_floor_add_one x
    have less:⌊x⌋₊<n:=by exact_mod_cast l.trans_lt lt
    exact ⟨⟨⌊x⌋₊,less⟩,x-⌊x⌋₊,⟨sub_nonneg.mpr l,by linarith only [u]⟩,by ring⟩

private theorem face_node (R:Row) (rev:Bool) (i:Fin 193) (j:ℕ) (hj:j≤96):
    phi R ((j:ℝ)/96) (side rev (node i.val))≤(folded R i:ℝ)/Faces.FullFaceGrid.unit:=by
  have p:=one_node R i j hj rev
  cases rev
  · exact p
  · have b:i.val≤384:=by omega
    change phi R _ (Real.pi-node i.val)≤_
    convert p using 1
    simp only [ite_true]
    unfold phi node
    rw [Nat.cast_sub b];push_cast;ring_nf

private theorem fees (R:Row) (sgn:Bool):
    DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid.hError (R.w/100000:ℝ) (R.k/100000:ℝ) (R.l/100000:ℝ) (R.r/100000:ℝ)
      (if sgn then -(Real.pi/384) else Real.pi/384)+
    DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid.tError (R.w/100000:ℝ) (R.l/100000:ℝ) (R.r/100000:ℝ) (1/96)≤
      (hPenalty R:ℝ)+(tPenalty R:ℝ):=by
  have piBound:=pow_le_pow_left₀ pi_pos.le Energy.Analytic.GapSimplex.pi_bounds.2.le 2
  have h:=mul_le_mul_of_nonneg_left piBound
    (show 0≤3*|(R.w:ℝ)|+4*(|(R.k:ℝ)|+|(R.l:ℝ)|+|(R.r:ℝ)|) by positivity)
  have k:=mul_le_mul_of_nonneg_left piBound
    (show 0≤2*|(R.w:ℝ)|+4*(|(R.l:ℝ)|+|(R.r:ℝ)|) by positivity)
  have h100 : |(100000:ℝ)|=100000:=by norm_num
  cases sgn <;> simp only [Bool.false_eq_true,ite_false,ite_true,DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid.hError,DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid.tError,
    hPenalty,tPenalty,abs_div,h100,neg_sq] <;> push_cast <;> nlinarith only [h,k]

/-- Bound both possible supplementary angles using only the two adjacent lower-arc ticks. -/
theorem from_interval (R:Row) (i:Fin 192) (rev:Bool) {t h:ℝ}
    (ht:t∈Icc (0:ℝ) 1) (hh:h∈Icc (node i.val) (node (i.val+1))):
    phi R t (side rev h)≤(max (quote R ⟨i.val,by omega⟩) (quote R ⟨i.val+1,by omega⟩):ℚ):=by
  let i0:Fin 193:=⟨i.val,by omega⟩;let i1:Fin 193:=⟨i.val+1,by omega⟩
  let K:=max (folded R i0) (folded R i1)
  let B:ℝ:=(K:ℝ)/Faces.FullFaceGrid.unit
  have hp:0<Real.pi/384:=by positivity
  let b:=(h-node i.val)/(Real.pi/384)
  have step:node (i.val+1)=node i.val+Real.pi/384:=by unfold node;push_cast;ring
  have hb:b∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr hh.1) hp.le,
    (div_le_one hp).mpr (by linarith only [hh.2,step])⟩
  let dh:=if rev then -(Real.pi/384) else Real.pi/384
  have pos (j:Fin 193):node j.val∈Icc 0 (Real.pi/2):=by
    have small:(j.val:ℝ)≤192:=by exact_mod_cast (show j.val≤192 by omega)
    have p:=mul_le_mul_of_nonneg_left small pi_pos.le
    exact ⟨by dsimp [node];positivity,by dsimp [node];linarith only [p]⟩
  have inside (j:Fin 193):side rev (node j.val)∈Icc 0 Real.pi:=by
    have a:=pos j
    cases rev <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [a.1,a.2,pi_pos]
  have p0 (j:ℕ) (hj:j≤96):phi R (j/96:ℝ) (side rev (node i0.val))≤B:=
    (face_node R rev i0 j hj).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (folded R i0) (folded R i1))
      (by norm_num [Faces.FullFaceGrid.unit,Faces.FullFaceGrid.precision]))
  have p1 (j:ℕ) (hj:j≤96):phi R (j/96:ℝ) (side rev (node i1.val))≤B:=
    (face_node R rev i1 j hj).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (folded R i0) (folded R i1))
      (by norm_num [Faces.FullFaceGrid.unit,Faces.FullFaceGrid.precision]))
  obtain ⟨j,a,ha,eq⟩:=locate (n:=96) (by decide) (x:=96*t) ⟨by linarith only [ht.1],by norm_num;linarith only [ht.2]⟩
  have ht':(j.val:ℝ)/96+a*(1/96)=t:=by linarith only [eq]
  have endT:(j.val:ℝ)/96+1/96=(j.val+1:ℕ)/96:=by push_cast;ring
  have endH:side rev (node i0.val)+dh=side rev (node i1.val):=by
    cases rev
    · simp only [dh,side,i0,i1,Bool.false_eq_true,ite_false,step]
    · simp only [dh,side,i0,i1,ite_true,step]; ring
  have midH:side rev (node i0.val)+b*dh=side rev h:=by
    cases rev <;> (simp only [side,i0,dh,b,Bool.false_eq_true,ite_false,ite_true]; field_simp [pi_ne_zero]; ring)
  have rect:=DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid.rectangle (R.w/100000:ℝ) (R.a/100000:ℝ) (R.b/100000:ℝ) (R.c/100000:ℝ)
    (R.k/100000:ℝ) (R.l/100000:ℝ) (R.r/100000:ℝ) ((j.val:ℝ)/96) (side rev (node i0.val)) (1/96) dh a b B
    (by rw [ht'];exact ht) (inside i0) (by rw [endH];exact inside i1) ha hb (p0 _ (by omega))
    (by rw [endT];exact p0 _ (by omega)) (by rw [endH];exact p1 _ (by omega)) (by rw [endH,endT];exact p1 _ (by omega))
  rw [ht',midH] at rect
  calc phi R t (side rev h)≤B+(hPenalty R:ℝ)+(tPenalty R:ℝ):=by
         dsimp only [phi,dh] at rect ⊢
         linarith only [rect,fees R rev]
       _=_:=by
         dsimp [B,K,quote,i0,i1]
         push_cast
         rw [←max_div_div_right (by norm_num [Faces.FullFaceGrid.unit,Faces.FullFaceGrid.precision])]
         rw [←max_add_add_right,←max_add_add_right]

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordEnvelope
