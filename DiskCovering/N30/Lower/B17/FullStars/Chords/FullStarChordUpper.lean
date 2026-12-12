module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordEnvelope

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordUpper
open DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordEnvelope DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordSlabs DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace
open Real
open Set (Icc)

/-- Squared half chord at an acute-arc grid node, from its double-angle cosine. -/
def coord (j:Fin 193):ℚ×ℚ:=
  let tick:=DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes.sample (nodeIndex (j.val*96))
  let p:=Faces.FullFaceGrid.precision
  (((p-tick.cosine.hi:ℤ):ℚ)/(2*p),((p-tick.cosine.lo:ℤ):ℚ)/(2*p))

def first (i:Fin 192):Fin 193:=⟨i.val,by omega⟩
def last (i:Fin 192):Fin 193:=⟨i.val+1,by omega⟩
def available (L U:ℚ) (i:Fin 192):Bool:=decide (L≤(coord (last i)).2 ∧ (coord (first i)).1≤U)
def fare (R:Row) (L U:ℚ):ℚ:=
  (List.finRange 192).foldl (fun a i=>if available L U i then max a
    (max (quote R (first i)) (quote R (last i))) else a) (-100)

noncomputable section
private theorem coord_bound (j:Fin 193):
    ((coord j).1:ℝ)≤(sin (node j.val))^2 ∧ (sin (node j.val))^2≤((coord j).2:ℝ):=by
  let ix:=nodeIndex (j.val*96)
  have B:=(DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes.enclosed ix).2.1
  have n:j.val*96≤36864:=by omega
  have pos:Faces.FullFace.node 36864 ix.val=node j.val:=by
    dsimp [Faces.FullFace.node,B18.K9.Shell.Ears.NinePath.Ring.node,ix,nodeIndex,node]
    rw [min_eq_left n]
    push_cast;ring
  dsimp only [Faces.FullFaceGrid.Encloses] at B
  rw [pos,Real.cos_two_mul_eq_one_sub] at B
  dsimp only [coord]
  push_cast
  norm_num only [Faces.FullFaceGrid.precision] at B ⊢
  constructor <;> linarith only [B.1,B.2]

private theorem uses (R:Row) (L U:ℚ) (i:Fin 192) (h:available L U i=true):
    max (quote R (first i)) (quote R (last i))≤fare R L U:=by
  let get (j:Fin 192):=max (quote R (first j)) (quote R (last j))
  let f (a:ℚ) (j:Fin 192):=if available L U j then max a (get j) else a
  have fold (xs:List (Fin 192)) (a:ℚ):a≤xs.foldl f a ∧ (i∈xs → get i≤xs.foldl f a):=by
    induction xs generalizing a with
    | nil=>simp
    | cons j xs ih=>
      obtain ⟨lo,keep⟩:=ih (f a j)
      have lift:a≤f a j:=by dsimp [f];split <;> first | exact le_max_left _ _ | exact le_rfl
      refine ⟨lift.trans lo,?_⟩
      intro m
      rcases List.mem_cons.mp m with e|m
      · subst j;change get i ≤ List.foldl f (f a i) xs;dsimp only [f] at lo ⊢;simp only [h,↓reduceIte] at lo ⊢;exact (le_max_right _ _).trans lo
      · exact keep m
  exact (fold (List.finRange 192) (-100)).2 (List.mem_finRange i)

theorem sum_bound (R:Row) {L U:ℚ} (i:Fin 192) (h:available L U i=true):
    max (quote R (first i)) (quote R (last i))≤fare R L U:=uses R L U i h

theorem bounds (R:Row) {d t:ℝ} (hd:d∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1)
    {L U:ℚ} (lo:(L:ℝ)≤d^2) (hi:d^2≤(U:ℝ)):
    max (phi R t (arcsin d)) (phi R t (Real.pi-arcsin d))≤(fare R L U:ℝ):=by
  let a:=arcsin d
  have low:0≤a:=arcsin_nonneg.mpr hd.1
  have high:a≤Real.pi/2:=arcsin_le_pi_div_two _
  have pi0:=pi_pos
  have range:384*a/Real.pi∈Icc (0:ℝ) 192:=⟨by positivity,(div_le_iff₀ pi0).mpr (by linarith only [high])⟩
  obtain ⟨i,v,hv,eq⟩:=locate (n:=192) (by decide) range
  have coordE:= (div_eq_iff pi_ne_zero).mp eq
  have lowN:node i.val≤a:=by
    dsimp only [node];nlinarith only [coordE,mul_nonneg hv.1 pi0.le]
  have highN:a≤node (i.val+1):=by
    dsimp only [node];push_cast;nlinarith only [coordE,mul_nonneg (sub_nonneg.mpr hv.2) pi0.le]
  have nodeR (j:Fin 193):node j.val∈Icc 0 (Real.pi/2):=by
    have p:=(mul_le_mul_of_nonneg_left (show (j.val:ℝ)≤192 by exact_mod_cast (show j.val≤192 by omega)) pi0.le)
    exact ⟨by dsimp [node];positivity,by dsimp [node];linarith only [p]⟩
  have root:sin a=d:=sin_arcsin (by linarith only [hd.1]) hd.2
  have s0:=sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [(nodeR (first i)).1,pi0]:-(Real.pi/2)≤node (first i).val) high lowN
  have s1:=sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi0,low]:-(Real.pi/2)≤a) (nodeR (last i)).2 highN
  rw [root] at s0 s1
  have p0:=sin_nonneg_of_nonneg_of_le_pi (nodeR (first i)).1 (by linarith only [(nodeR (first i)).2,pi0])
  have l:= lo.trans ((pow_le_pow_left₀ hd.1 s1 2).trans (coord_bound (last i)).2)
  have u:= (coord_bound (first i)).1.trans ((pow_le_pow_left₀ p0 s0 2).trans hi)
  have test:available L U i=true:=decide_eq_true ⟨Rat.cast_le.mp l,Rat.cast_le.mp u⟩
  have pay:((max (quote R (first i)) (quote R (last i)):ℚ):ℝ)≤(fare R L U:ℝ):=Rat.cast_le.mpr (uses R L U i test)
  exact max_le ((from_interval R i false ht ⟨lowN,highN⟩).trans pay)
    ((from_interval R i true ht ⟨lowN,highN⟩).trans pay)

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordUpper
