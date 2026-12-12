module

public import DiskCovering.N26.Lower.B16.K9.Graph
meta import DiskCovering.N26.Lower.B16.K9.Graph

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Classical BigOperators

private def boundTurn (n : Fin 4) : ℚ := (millis n:ℚ)/1000

private theorem turn_data : ∀ n : Fin 4,
    (0≤boundTurn n ∧ boundTurn n<1/2 ∧ 8*Candidate.Response.cap<1-boundTurn n) ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (boundTurn n/2) ((n.val+1:ℚ)*(234700091/1000000000)) 1=true := by native_decide

private theorem base_data : ∀ k : Anchor, (arc k).2 ≤ ((min 1000 (k.val*76) : Nat):ℚ)/1000 ∧
    (arc k).1≥0 ∧ (arc k).2≤1 ∧ (k.val≤8 → (arc k).2≤8*Candidate.Response.cap) := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

private theorem arc_from_path (hb : D.B=16) (cap : R≤workingUpper) (n : Fin 4) (a b : Anchor)
    (short : (relative a b).val≤8)
    (has : path (position A s9 hb) (code (actualFaces A s9)) n.val a b=true)
    {θ : Anchor → ℝ} (ordered : PhysicalGaps θ) (pins : ∀j,actualPin A s9 hb j=unitAt (θ j)) :
    turnBetween θ a b ≤ (boundTurn n:ℝ) := by
  let t := turnBetween θ a b
  have ct := turn_data n
  obtain ⟨interval,cosEq,_⟩ := physical_cut ordered a b
  have base := base_data (relative a b)
  have t₀ : 0≤t := (by exact_mod_cast base.2.1 : (0:ℝ)≤((arc (relative a b)).1:ℝ)).trans interval.1
  have t₁ : t≤1 := interval.2.trans (by exact_mod_cast base.2.2.1)
  have tcap : t≤8*(Candidate.Response.cap:ℝ) := interval.2.trans (by exact_mod_cast base.2.2.2 short)
  have tmax : t<1-(boundTurn n:ℝ) := tcap.trans_lt (by exact_mod_cast ct.1.2.2)
  have valid := DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ ct.2
  have lim : ((2*n.val+2:Nat):ℝ)*workingUpper≤2*Real.sin (Real.pi*(boundTurn n:ℝ)) := by
    have h := valid.1
    push_cast at h ⊢
    rw [show 2*Real.pi*((boundTurn n:ℝ)/2)=Real.pi*(boundTurn n:ℝ) by ring] at h
    norm_num [workingUpper] at h ⊢
    nlinarith only [h]
  have real := physical_path A s9 hb n.val a b has
  rw [pins,pins] at real
  have hρ := D.rho_lt.le.trans cap
  have upper := real.trans (mul_le_mul_of_nonneg_left hρ (by positivity))
  have sinpos : 0≤Real.sin (Real.pi*t) := Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le t₀,by nlinarith only [mul_le_mul_of_nonneg_left t₁ Real.pi_pos.le]⟩
  have f := chord_arc (θ a) (θ b) cosEq
  have sq := length_sq (vsub (unitAt (θ a)) (unitAt (θ b)))
  change _=sqDist _ _ at sq
  have eq : 2*Real.sin (Real.pi*t)=length (vsub (unitAt (θ a)) (unitAt (θ b))) := by
    nlinarith only [f,sq,sinpos,length_nonneg (vsub (unitAt (θ a)) (unitAt (θ b)))]
  have small : (boundTurn n:ℝ)<1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).2 ct.1.2.1
  apply arc_le (by exact_mod_cast ct.1.1) tmax.le _ small tmax
  linarith only [eq,upper,lim]

private theorem fold_bound (t : ℝ) (l : List (Fin 4)) (b : Nat) (hb : 1000*t≤b)
    (hl : ∀v∈l,1000*t≤millis v) : 1000*t≤l.foldl (fun init h => min init (millis h)) b := by
  induction l generalizing b with
  | nil => exact hb
  | cons h l ih =>
    apply ih (min b (millis h))
    · rw [Nat.cast_min]
      exact le_min hb (hl h (.head _))
    · exact fun i hi => hl i (.tail _ hi)

theorem actual_consistent (hb : D.B=16) (cap : R≤workingUpper) :
    consistent (position A s9 hb) (code (actualFaces A s9))=true := by
  obtain ⟨θ,ord,pts⟩ := physical_pin A s9 hb cap
  let p := position A s9 hb
  let c := code (actualFaces A s9)
  let X := fun i : Nat => 1000*(θ ⟨i%16,by omega⟩/(2*Real.pi))
  have val (i : Anchor) : X i.val=1000*(θ i/(2*Real.pi)) := by simp [X,Nat.mod_eq_of_lt i.isLt]
  have sound (i j : Anchor) : X j.val-X i.val ≤ (matrixGet (B:=16) 1000 (gapMatrix p c) i j : ℝ) := by
    let t := turnBetween θ i j
    have start : ((arc (relative i j)).2:ℝ)≤((min 1000 ((relative i j).val*76):Nat):ℝ)/1000 := by
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).2 (base_data (relative i j)).1
    have base := (physical_cut ord i j).1.2.trans start
    have raw : 1000*t≤(min 1000 ((relative i j).val*76) : Nat) := by linarith only [base]
    have per : 1000*t≤price p c i j := by
      by_cases span : (relative i j).val≤8
      · simp only [price,ite_eq_left span]
        apply fold_bound _ _ _ raw
        intro h hh
        have bound := arc_from_path A s9 hb cap h i j span (List.mem_filter.mp hh).2 ord pts
        change t≤(boundTurn h:ℝ) at bound
        simp only [boundTurn,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at bound
        linarith only [bound]
      · simpa [price,span] using raw
    rw [gapMatrix,matrixOfFn_get,val,val]
    push_cast
    dsimp only [t,turnBetween] at per
    split_ifs at per ⊢ <;> linarith only [per]
  have closure := closeFrom_sound 1000 (gapMatrix p c) X sound
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have h := closure i i
  rw [sub_self] at h
  exact_mod_cast h

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
