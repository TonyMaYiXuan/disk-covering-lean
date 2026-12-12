module

public import DiskCovering.N29.Lower.Classification.OriginalSmallStar
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N29.Lower.Classification.OriginalSmallStar

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SevenStar

def ceiling : ℚ := 9103/10000

def leaf (l u : ℚ) : Bool :=
  let m := (l+u)/2
  decide (|m| ≤ 7 ∧ |2*m| ≤ 7 ∧
    (Exact.Interval.RationalTrig.sinRadianBounds m).2 + (Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2/2 -
    (2*m/5) + 6*(u-l)/5 ≤ ceiling)

def replay : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf l u
  | depth+1,l,u => if leaf l u then true else
      let m := (l+u)/2
      replay depth l m && replay depth m u

theorem leaf_sound {l u : ℚ} (ok : leaf l u=true) {y:ℝ} (hy : (l:ℝ)≤y ∧ y≤u) :
    Real.sin y + Real.sin (2*y)/2-2*y/5 ≤ (ceiling:ℝ) := by
  let m := (l+u)/2
  obtain ⟨h1,h2,price⟩ := of_decide_eq_true ok
  have A := (Exact.Interval.RationalTrig.sinRadian_enclosed m h1).2
  have B := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*m) h2).2
  push_cast at A B
  have P : ((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+
      ((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)/2-2*(m:ℝ)/5+6*((u:ℝ)-l)/5≤(ceiling:ℝ) := by
    exact_mod_cast price
  have M : (m:ℝ)=((l:ℝ)+u)/2 := by dsimp [m]; push_cast; rfl
  have H : |y-(m:ℝ)|≤((u:ℝ)-l)/2 := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have H' : |2*y-2*(m:ℝ)|≤(u:ℝ)-l := by rw [abs_le,M]; constructor <;> linarith [hy.1,hy.2]
  have step := (le_abs_self _).trans (Real.abs_sin_sub_sin_le y m)
  have step' := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (2*y) (2*m))
  linarith [step.trans H,step'.trans H',hy.1]

theorem replay_sound {k:ℕ} {l u : ℚ} (ok : replay k l u=true) {y:ℝ}
    (hy : (l:ℝ)≤y ∧ y≤u) : Real.sin y+Real.sin (2*y)/2-2*y/5≤(ceiling:ℝ) := by
  induction k generalizing l u with
  | zero => exact leaf_sound ok hy
  | succ k ih =>
    cases test : leaf l u with
    | true => exact leaf_sound test hy
    | false =>
      have hh : replay k l ((l+u)/2)=true ∧ replay k ((l+u)/2) u=true := by
        simpa only [replay,test,Bool.false_eq_true,ite_false,Bool.and_eq_true] using ok
      by_cases pos : y ≤ (((l+u)/2:ℚ):ℝ)
      · exact ih hh.1 ⟨hy.1,pos⟩
      · exact ih hh.2 ⟨le_of_not_ge pos,hy.2⟩

theorem all_angles {y:ℝ} (hy : y∈Set.Icc (0:ℝ) Real.pi) :
    Real.sin y*(1+Real.cos y)-2*y/5 ≤ (ceiling:ℝ) := by
  have hp := replay_sound (k:=22) (l:=0) (u:=22/7) (by native_decide)
    (y:=y) (by
      constructor
      · simpa using hy.1
      · push_cast; linarith [hy.2,Real.pi_lt_d4])
  rw [Real.sin_two_mul] at hp
  linarith

open DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

private theorem single (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (positive : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (hf : f∈D.labels.1) {z : Fin n} (hz : z∈f) :
    raw T d f≤r^2*((ceiling:ℝ)+2*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z/5) := by
  have rp := cover_radius_pos M.covering
  have sz : (f.erase z).card=2 := by rw [Finset.card_erase_of_mem hz,(D.incidences.faces f hf).1]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp sz
  have aa := Finset.mem_erase.mp (show a∈f.erase z by rw [eq];simp)
  have bb := Finset.mem_erase.mp (show b∈f.erase z by rw [eq];simp)
  have apex := DiskCovering.N29.Lower.Classification.OriginalScaled.physical (inv_pos.mpr rp) (by simp [rp.ne']) M T positive hf hz aa.2 bb.2 aa.1.symm bb.1.symm ab
  obtain ⟨ang,R,lo,hi,_,pay⟩ := apex
  let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  have sq : R^2≤1 := by nlinarith only [lo,hi,mul_nonneg lo (sub_nonneg.mpr hi)]
  have bound := mul_le_mul_of_nonneg_right sq (DiskCovering.N29.Lower.Classification.FivePrice.f_nonneg ang)
  have theta := all_angles ang
  have sum : (r⁻¹)^2*raw T d f≤(ceiling:ℝ)+2*θ/5 := by
    change (r⁻¹)^2*raw T d f≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ at pay
    change R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ≤1*DiskCovering.N29.Lower.Classification.FivePrice.f θ at bound
    have id : DiskCovering.N29.Lower.Classification.FivePrice.f θ=Real.sin θ*(1+Real.cos θ) := by unfold DiskCovering.N29.Lower.Classification.FivePrice.f;rw [Real.sin_two_mul];ring
    rw [id] at pay bound
    change Real.sin θ*(1+Real.cos θ)-2*θ/5≤_ at theta
    linarith only [pay,bound,theta]
  calc
    raw T d f=r^2*((r⁻¹)^2*raw T d f) := by field_simp [rp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (sq_nonneg r)

/-- Universal original block bound at the seven-neighbour supporting line.
All inequalities use the original four to twelve (or more) physical faces. -/
theorem contained (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {z : Fin n} (no : z∉positiveOwners d)
    {F : FaceSet n} (sub : F⊆D.labels.1) (inner : D.labels.1.filter (fun f => z∈f)⊆F) :
    (∑ f∈F,raw T d f)≤((F.card:ℝ)*faceCap-((neighbors D.labels.1 z).card:ℝ)*((faceCap-ceiling:ℚ):ℝ)+
      4*Real.pi/5)*r^2 := by
  let S := D.labels.1.filter (fun f => z∈f)
  let k := (neighbors D.labels.1 z).card
  have count : S.card=k := (original_degree D no).2
  have angle := DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
  change (∑ f∈S,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi at angle
  have h := Finset.sum_le_sum (s:=S) (fun f hf => single M T pos (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  have agg : (∑ f∈S,raw T d f)≤r^2*((k:ℝ)*(ceiling:ℝ)+4*Real.pi/5) := by
    simpa only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_div,
      ←Finset.mul_sum,angle,count,show 2*(2*Real.pi)/5=4*Real.pi/5 by ring] using h
  have extra := Finset.sum_le_sum (s:=F \ S) (fun f hf => raw_cap T M.covering (sub (Finset.mem_sdiff.mp hf).1))
  simp only [Finset.sum_const,nsmul_eq_mul] at extra
  have total := Finset.sum_sdiff (f:=raw T d) inner
  have sizes := Finset.card_sdiff_add_card_eq_card inner
  have eq : ((F \ S).card:ℝ)+(k:ℝ)=F.card := by
    change (F \ S).card+S.card=F.card at sizes
    rw [count] at sizes
    exact_mod_cast sizes
  change (∑ f∈F \ S,raw T d f)+(∑ f∈S,raw T d f)=_ at total
  change (∑ f∈F,raw T d f)≤((F.card:ℝ)*faceCap-(k:ℝ)*((faceCap-ceiling:ℚ):ℝ)+4*Real.pi/5)*r^2
  rw [←eq]
  push_cast
  nlinarith only [extra,agg,total]
end
end DiskCovering.N29.Lower.Classification.SevenStar
