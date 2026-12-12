module

public import DiskCovering.N24.Lower.Candidate.GapChart
public import DiskCovering.N24.Lower.Candidate.Incidences
public import DiskCovering.Geometry.Rod.AngularHolonomy

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.AnchorChart
open Geometry.Basic (cross dot length sqNorm)
open scoped BigOperators
open DiskCovering.N24.Lower.Candidate.GapChart Geometry.Basic.VectorAngle
noncomputable section

def circle (t : ℝ) : Point := (Real.cos t,Real.sin t)
def initial (p : Point) := if p.2 < 0 then -Real.arccos p.1 else Real.arccos p.1

theorem initial_spec (p : Point) (hp : sqNorm p=1) : circle (initial p)=p := by
  have xx : -1≤p.1 := by dsimp [sqNorm] at hp; nlinarith [sq_nonneg p.2]
  have xx' : p.1≤1 := by dsimp [sqNorm] at hp; nlinarith [sq_nonneg p.2]
  have hy : Real.sin (Real.arccos p.1)=|p.2| := by
    rw [Real.sin_arccos,show 1-p.1^2=p.2^2 by dsimp [sqNorm] at hp; linarith,Real.sqrt_sq_eq_abs]
  by_cases h : p.2 < 0
  · apply Prod.ext <;> simp [circle,initial,h,Real.cos_arccos xx xx',hy,abs_of_neg h]
  · apply Prod.ext <;> simp [circle,initial,h,Real.cos_arccos xx xx',hy,abs_of_nonneg (le_of_not_gt h)]

def gap (p : Fin 15 → Point) (i : Fin 15) := angle (p i) (p (finRotate 15 i))

private theorem length_one (p : Point) (hp : sqNorm p=1) : length p = 1 := by simp [length,hp]

theorem gap_parameters (p : Fin 15 → Point) (hu : ∀ i, sqNorm (p i)=1)
    (hc : ∀ i, 0 < cross (p i) (p (finRotate 15 i)))
    (hd : ∀ i, Real.cos cap ≤ dot (p i) (p (finRotate 15 i))) :
    (∀ i, 0 < gap p i ∧ gap p i≤cap) ∧ ∑ i, gap p i=2*Real.pi := by
  have hlen i := length_one _ (hu i)
  have bounds (i : Fin 15) : 0 < gap p i ∧ gap p i≤cap := by
    refine ⟨(angle_pos_lt_pi_of_cross_pos (hc i)).1,?_⟩
    have h := Real.arccos_le_arccos (hd i)
    rw [Real.arccos_cos (by norm_num [cap]) (by dsimp [cap]; linarith [Real.pi_gt_three])] at h
    simpa [gap,angle,hlen] using h
  refine ⟨bounds,?_⟩
  obtain ⟨k,hk⟩ := Geometry.Rod.AngularHolonomy.angular_sum_integer p (fun i => by rw [hlen]; norm_num)
    (fun i h => ((hc i).ne' h).elim)
  simp only [fun i => Geometry.Rod.AngularHolonomy.signedAngle_of_pos (hc i)] at hk
  change ∑ i, gap p i = (k:ℝ)*(2*Real.pi) at hk
  have hpos := Finset.sum_pos (s:=Finset.univ) (fun i _ => (bounds i).1) (Finset.univ_nonempty)
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (bounds i).2)
  have hlt : ∑ i, gap p i < 4*Real.pi := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
    dsimp [cap] at hle
    linarith [Real.pi_gt_three]
  have hpi : 0 < 2*Real.pi := by positivity
  have hprod : 0<(k:ℝ)*(2*Real.pi) := hk ▸ hpos
  have h0 : (0:ℝ)<k := pos_of_mul_pos_left hprod hpi.le
  have h2 : (k:ℝ)<2 := by
    apply (mul_lt_mul_iff_left₀ hpi).mp
    rw [← hk]
    linarith
  have k0 : (0:ℤ)<k := by exact_mod_cast h0
  have k2 : k < 2 := by exact_mod_cast h2
  have one : k=1 := by omega
  simpa [one] using hk

private theorem circle_step {a : ℝ} {p q : Point} (hp : sqNorm p=1) (hq : sqNorm q=1)
    (hc : 0 < cross p q) (ha : circle a=p) : circle (a+angle p q)=q := by
  have hd := gram p q
  have hs := cross_eq_of_nonneg hc.le
  rw [length_one _ hp,length_one _ hq,one_mul,one_mul] at hd hs
  have hax := congrArg Prod.fst ha
  have hay := congrArg Prod.snd ha
  dsimp [circle] at hax hay
  apply Prod.ext <;> dsimp [circle]
  · rw [Real.cos_add,hax,hay,←hd,←hs]
    dsimp [dot,cross,sqNorm] at hp ⊢
    linear_combination q.1*hp
  · rw [Real.sin_add,hax,hay,←hd,←hs]
    dsimp [dot,cross,sqNorm] at hp ⊢
    linear_combination q.2*hp

theorem lift_values (p : Fin 15 → Point) (hu : ∀ i, sqNorm (p i)=1)
    (hc : ∀ i, 0 < cross (p i) (p (finRotate 15 i))) (a : ℝ) (ha : circle a=p 0) :
    ∀ i, circle (lift a (gap p) i) = p i := by
  apply Fin.induction
  · simpa [lift] using ha
  · intro i ih
    have he : finRotate 15 i.castSucc = i.succ := finRotate_of_lt i.isLt
    have increment : lift a (gap p) i.succ = lift a (gap p) i.castSucc + gap p i.castSucc := by
      have h (j : Fin 15) : (if j < i.succ then gap p j else 0) =
          (if j < i.castSucc then gap p j else 0)+(if i.castSucc=j then gap p j else 0) := by
        by_cases h₁ : j < i.castSucc
        · have h₂ : j < i.succ := by
            change j.val < i.val at h₁
            change j.val < i.val + 1
            omega
          have hn : i.castSucc ≠ j := by exact ne_of_gt h₁
          simp [h₁,h₂,hn]
        · by_cases hh : i.castSucc = j
          · subst j; simp
          · have hn : ¬j < i.succ := by
              have hne : i.val ≠j.val := fun e => hh (Fin.ext e)
              change ¬j.val < i.val at h₁
              change ¬j.val < i.val + 1
              omega
            simp [h₁,hh,hn]
      simp only [lift,h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      ring
    rw [increment]
    simpa [gap,he] using circle_step (hu i.castSucc) (hu (finRotate 15 i.castSucc)) (hc i.castSucc) ih

def rootAnchor (i : Anchor) : Point := (contacts (boundarySource i)).witness

private def pairSource (i : Anchor) : Fin 24 × Fin 24 :=
  match contacts (boundarySource i) with
  | .boundary a b => (a,b)
  | .triangle _ _ _ => (0,0)

private theorem pairSource_eq (i : Anchor) :
    contacts (boundarySource i) = .boundary (pairSource i).1 (pairSource i).2 := by
  revert i
  decide +kernel

theorem root_unit (i : Anchor) : sqNorm (rootAnchor i) = 1 := by
  have hd := determinant_nonzero (boundarySource i)
  have he := residual_zero (boundarySource i)
  rw [pairSource_eq] at hd he
  change sqNorm (contacts (boundarySource i)).witness = _
  rw [pairSource_eq]
  exact (Upper.anchor_incidences hd he).1

private def rawBox (i : Anchor) : Upper.PointBounds :=
  Upper.anchorB (Upper.centerBox (pairSource i).1) (Upper.centerBox (pairSource i).2) Upper.radiusBox

private theorem pair_nonzero (i : Anchor) :
    Upper.NonzeroB (Upper.denomB (Upper.centerBox (pairSource i).1) (Upper.centerBox (pairSource i).2)) := by
  revert i
  decide +kernel

private theorem anchor_bound (i : Anchor) : (rawBox i).Holds (rootAnchor i) := by
  change (rawBox i).Holds (contacts (boundarySource i)).witness
  rw [pairSource_eq]
  exact Upper.anchorB_sound (Upper.center_mem _) (Upper.center_mem _) Upper.radius_mem (pair_nonzero i)

private def dotB (a b : Upper.PointBounds) : Exact.Interval.Bounds :=
  Exact.Interval.addBounds (Exact.Interval.mulBounds a.1 b.1) (Exact.Interval.mulBounds a.2 b.2)

private theorem box_check (i : Anchor) :
    0 < (Upper.detB (rawBox i) (rawBox (finRotate 15 i))).lo ∧
      (881/1000 : ℚ) ≤ (dotB (rawBox i) (rawBox (finRotate 15 i))).lo := by
  revert i
  decide +kernel

theorem root_cross (i : Anchor) : 0 < cross (rootAnchor i) (rootAnchor (finRotate 15 i)) :=
  Upper.pos_sound (Upper.detB_sound (anchor_bound i) (anchor_bound _)) (box_check i).1

private theorem cos_cap : Real.cos cap ≤ 881/1000 := by
  have h := (abs_le.mp (Energy.Analytic.AnchoredTaylorSeventh.cosine_error cap)).2
  norm_num [cap,Energy.Analytic.AnchoredTaylorSeventh.cosinePolynomial] at h ⊢
  linarith

theorem root_gaps : (∀ i, 0 < gap rootAnchor i ∧ gap rootAnchor i ≤ cap) ∧
    ∑ i, gap rootAnchor i = 2*Real.pi := by
  apply gap_parameters rootAnchor root_unit root_cross
  intro i
  have := Exact.Interval.addBounds_contains
    (Exact.Interval.mulBounds_contains (anchor_bound i).1 (anchor_bound (finRotate 15 i)).1)
    (Exact.Interval.mulBounds_contains (anchor_bound i).2 (anchor_bound (finRotate 15 i)).2)
  have h : ((dotB (rawBox i) (rawBox (finRotate 15 i))).lo : ℝ) ≤
      dot (rootAnchor i) (rootAnchor (finRotate 15 i)) := this.1
  exact cos_cap.trans ((show (881/1000 : ℝ) ≤ _ by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (box_check i).2).trans h)

def rootAngle := lift (initial (rootAnchor 0)) (gap rootAnchor)

theorem actual_angles (i : Anchor) : circle (rootAngle i) = rootAnchor i :=
  lift_values _ root_unit root_cross _ (initial_spec _ (root_unit 0)) i

end
end DiskCovering.N24.Lower.Candidate.AnchorChart
