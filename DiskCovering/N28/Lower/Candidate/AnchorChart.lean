module

public import DiskCovering.N28.Lower.Candidate.GapChart
public import DiskCovering.N28.Lower.Candidate.ChordBudget
public import DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
public import DiskCovering.Geometry.Rod.AngularHolonomy
meta import DiskCovering.N28.Lower.Candidate.GapChart
meta import DiskCovering.N28.Lower.Candidate.ChordBudget
meta import DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
meta import DiskCovering.Geometry.Rod.AngularHolonomy

@[expose] public section

/-! The angles used as the start of the Hessian segment parametrize the
sixteen actual root witnesses in source order. The same construction works
for any cyclically ordered unit anchors with bounded adjacent arccosine. -/
namespace DiskCovering.N28.Lower.Candidate.AnchorChart
open Geometry.Basic (cross dot length sqNorm)
open scoped BigOperators
open DiskCovering.N28.Lower.Candidate.GapChart DiskCovering.N28.Lower.Candidate.ChordBudget DiskCovering.N28.Lower.Candidate.Response Root Root.Expr
open Geometry.Basic.VectorAngle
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

def gap (p : Fin 16 → Point) (i : Fin 16) := angle (p i) (p (finRotate 16 i))

private theorem length_one (p : Point) (hp : sqNorm p=1) : length p = 1 := by simp [length,hp]

theorem gap_parameters (p : Fin 16 → Point) (hu : ∀ i, sqNorm (p i)=1)
    (hc : ∀ i, 0 < cross (p i) (p (finRotate 16 i)))
    (hd : ∀ i, Real.cos cap ≤ dot (p i) (p (finRotate 16 i))) :
    (∀ i, 0 < gap p i ∧ gap p i≤cap) ∧ ∑ i, gap p i=2*Real.pi := by
  have hlen i := length_one _ (hu i)
  have bounds (i : Fin 16) : 0 < gap p i ∧ gap p i≤cap := by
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

theorem lift_values (p : Fin 16 → Point) (hu : ∀ i, sqNorm (p i)=1)
    (hc : ∀ i, 0 < cross (p i) (p (finRotate 16 i))) (a : ℝ) (ha : circle a=p 0) :
    ∀ i, circle (lift a (gap p) i) = p i := by
  apply Fin.induction
  · simpa [lift] using ha
  · intro i ih
    have he : finRotate 16 i.castSucc = i.succ := finRotate_of_lt i.isLt
    have increment : lift a (gap p) i.succ = lift a (gap p) i.castSucc + gap p i.castSucc := by
      have h (j : Fin 16) : (if j < i.succ then gap p j else 0) =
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
    simpa [gap,he] using circle_step (hu i.castSucc) (hu (finRotate 16 i.castSucc)) (hc i.castSucc) ih

def rootLabel (j : Fin 16) : Fin 71 := ⟨55+j.val,by omega⟩
def rootAnchor (j : Fin 16) := criticalNodes (rootLabel j)
def rootAngle := lift (initial (rootAnchor 0)) (gap rootAnchor)

private def dotE (a b : EPoint) := plus (prod a.1 b.1) (prod a.2 b.2)
private theorem geometry_checked : ∀ i : Fin 16,
    let a := vertexExpr (rootLabel i)
    let b := vertexExpr (rootLabel (finRotate 16 i))
    Upper.positive (determinant a b) = true ∧ fits inputBox (dotE a b) ⟨899/1000,1⟩ = true := by
  native_decide

theorem root_unit (i : Fin 16) : sqNorm (rootAnchor i)=1 :=
  critical_anchors_unit (rootLabel i) (by simp [rootLabel,boundaryNodes])

theorem root_cross (i : Fin 16) : 0 < cross (rootAnchor i) (rootAnchor (finRotate 16 i)) := by
  simpa [rootAnchor,criticalNodes] using Upper.positive_sound exactRoot_isRoot.1 (geometry_checked i).1

private theorem cos_cap : Real.cos cap ≤ 899/1000 := by
  have ht := (abs_le.mp (Bernstein.Chebyshev.taylor_error 0 cap)).2
  norm_num [Bernstein.Chebyshev.cosTaylor,Bernstein.Chebyshev.sinTaylor,cap] at ht ⊢
  linarith

theorem root_gaps : (∀ i, 0 < gap rootAnchor i ∧ gap rootAnchor i≤cap) ∧ ∑ i,gap rootAnchor i=2*Real.pi := by
  apply gap_parameters rootAnchor root_unit root_cross
  intro i
  apply cos_cap.trans
  have h := (fits_sound exactRoot_isRoot.1 (geometry_checked i).2).2.1
  simpa [rootAnchor,criticalNodes,dotE,dot,pointAt] using h

theorem root_anchor_lift (i : Fin 16) : circle (rootAngle i)=rootAnchor i :=
  lift_values _ root_unit root_cross _ (initial_spec _ (root_unit 0)) i

theorem root_anchor_match (v : Fin 71) (hv : v∈boundaryNodes) :
    harmonicNodes rootAngle v = criticalNodes v := by
  have hn : 55≤v.val := by simpa [boundaryNodes] using hv
  let j : Fin 16 := ⟨v.val-55,by omega⟩
  have he : DiskCovering.N28.Lower.Candidate.Response.index v = Fin.castAdd 55 j := by
    apply Fin.ext; simp [j,DiskCovering.N28.Lower.Candidate.Response.index,show ¬v.val < 55 by omega]
  have hl : rootLabel j=v := by apply Fin.ext; dsimp [rootLabel,j]; omega
  simpa only [harmonicNodes,he,DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor,rootAnchor,hl,circle] using root_anchor_lift j

end
end DiskCovering.N28.Lower.Candidate.AnchorChart
