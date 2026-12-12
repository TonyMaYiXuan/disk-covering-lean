module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

/-! A two-branch C1 concavity lemma. The switching set need not be
convex, have finitely many components, or cross a segment only once.
At a switching point both possible derivatives of the first derivative
are nonpositive. The right-slope fencing theorem therefore proves its
antitonicity without differentiating the switch itself.
-/
namespace DiskCovering.N23.Lower.Energy.TwoBranchConcavity

open Filter Set
open scoped Topology
noncomputable section

def choose (q f g : ℝ→ℝ) (x : ℝ) : ℝ := if 0≤q x then f x else g x

private theorem choose_eq_f_at {q f g : ℝ→ℝ} {x : ℝ}
    (h : f x=g x) : choose q f g x=f x := by
  unfold choose
  split_ifs <;> simp_all

private theorem choose_eq_g_at {q f g : ℝ→ℝ} {x : ℝ}
    (h : f x=g x) : choose q f g x=g x := by
  rw [choose_eq_f_at h,h]

theorem continuousAt_choose_of_eq {q f g : ℝ→ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (he : f x=g x) :
    ContinuousAt (choose q f g) x := by
  let s : Set ℝ := {y | 0≤q y}
  have hs : ContinuousWithinAt (choose q f g) s x :=
    hf.continuousWithinAt.congr
      (fun y hy=>by simp only [choose,ite_eq_left (show 0 ≤ q y from hy)]) (choose_eq_f_at he)
  have ht : ContinuousWithinAt (choose q f g) sᶜ x :=
    hg.continuousWithinAt.congr
      (fun y hy=>by simp only [choose,ite_eq_right (show ¬ 0 ≤ q y from hy)]) (choose_eq_g_at he)
  have h := hs.union ht
  simpa only [union_compl_self,continuousWithinAt_univ] using h

theorem hasDerivAt_choose_of_eq {q f g : ℝ→ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hg : HasDerivAt g d x) (he : f x=g x) :
    HasDerivAt (choose q f g) d x := by
  let s : Set ℝ := {y | 0≤q y}
  have hs : HasDerivWithinAt (choose q f g) d s x :=
    hf.hasDerivWithinAt.congr
      (fun y hy=>by simp only [choose,ite_eq_left (show 0 ≤ q y from hy)]) (choose_eq_f_at he)
  have ht : HasDerivWithinAt (choose q f g) d sᶜ x :=
    hg.hasDerivWithinAt.congr
      (fun y hy=>by simp only [choose,ite_eq_right (show ¬ 0 ≤ q y from hy)]) (choose_eq_g_at he)
  have h := hs.union ht
  simpa only [union_compl_self,hasDerivWithinAt_univ] using h

private theorem eventually_choose_left {q f g : ℝ→ℝ} {x : ℝ}
    (hq : ContinuousAt q x) (hx : 0<q x) :
    choose q f g =ᶠ[𝓝 x] f := by
  filter_upwards [hq.eventually_mem (Ioi_mem_nhds hx)] with y hy
  exact ite_eq_left hy.le

private theorem eventually_choose_right {q f g : ℝ→ℝ} {x : ℝ}
    (hq : ContinuousAt q x) (hx : q x<0) :
    choose q f g =ᶠ[𝓝 x] g := by
  filter_upwards [hq.eventually_mem (Iio_mem_nhds hx)] with y hy
  exact ite_eq_right (not_le.mpr hy)

theorem continuousAt_choose {q f g : ℝ→ℝ} {x : ℝ}
    (hq : ContinuousAt q x) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : q x=0→f x=g x) : ContinuousAt (choose q f g) x := by
  rcases lt_trichotomy (q x) 0 with hn|hz|hp
  · exact hg.congr_of_eventuallyEq (eventually_choose_right hq hn)
  · exact continuousAt_choose_of_eq hf hg (he hz)
  · exact hf.congr_of_eventuallyEq (eventually_choose_left hq hp)

theorem hasDerivAt_choose {q f g df dg : ℝ→ℝ} {x : ℝ}
    (hq : ContinuousAt q x) (hf : HasDerivAt f (df x) x)
    (hg : HasDerivAt g (dg x) x)
    (he : q x=0→f x=g x) (hd : q x=0→df x=dg x) :
    HasDerivAt (choose q f g) (choose q df dg x) x := by
  rcases lt_trichotomy (q x) 0 with hn|hz|hp
  · simpa only [choose,ite_eq_right (not_le.mpr hn)] using
      hg.congr_of_eventuallyEq (eventually_choose_right hq hn)
  · have hg' : HasDerivAt g (df x) x := by rw [hd hz];exact hg
    simpa only [choose,hz,le_refl,ite_true] using hasDerivAt_choose_of_eq hf hg' (he hz)
  · simpa only [choose,ite_eq_left hp.le] using
      hf.congr_of_eventuallyEq (eventually_choose_left hq hp)

/-- At a join even infinitely many switches preserve a nonpositive
upper right slope: either of the two smooth slopes is eventually small.
-/
theorem right_slope_of_eq {q f g : ℝ→ℝ} {x df dg r : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (he : f x=g x) (hdf : df≤0) (hdg : dg≤0) (hr : 0<r) :
    ∀ᶠ y in 𝓝[>] x,slope (choose q f g) x y<r := by
  have hf' : ∀ᶠ y in 𝓝[>] x,slope f x y<r :=
    hf.hasDerivWithinAt.limsup_slope_le' (by simp) (hdf.trans_lt hr)
  have hg' : ∀ᶠ y in 𝓝[>] x,slope g x y<r :=
    hg.hasDerivWithinAt.limsup_slope_le' (by simp) (hdg.trans_lt hr)
  filter_upwards [hf',hg'] with y hyf hyg
  by_cases hy : 0≤q y
  · rw [slope_def_field, choose_eq_f_at (q := q) he]
    simpa only [slope_def_field, choose, ite_eq_left hy] using hyf
  · rw [slope_def_field, choose_eq_g_at (q := q) he]
    simpa only [slope_def_field, choose, ite_eq_right hy] using hyg

theorem right_slope_nonpos {q f g : ℝ→ℝ} {x df dg r : ℝ}
    (hq : ContinuousAt q x) (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (he : q x=0→f x=g x)
    (hdf : 0≤q x→df≤0) (hdg : q x≤0→dg≤0) (hr : 0<r) :
    ∃ᶠ y in 𝓝[>] x,slope (choose q f g) x y<r := by
  rcases lt_trichotomy (q x) 0 with hn|hz|hp
  · exact (hg.congr_of_eventuallyEq (eventually_choose_right hq hn)).hasDerivWithinAt.liminf_right_slope_le
      ((hdg hn.le).trans_lt hr)
  · exact (right_slope_of_eq hf hg (he hz)
      (hdf (by rw [hz])) (hdg (by rw [hz])) hr).frequently
  · exact (hf.congr_of_eventuallyEq (eventually_choose_left hq hp)).hasDerivWithinAt.liminf_right_slope_le
      ((hdf hp.le).trans_lt hr)

/-- A complete C1 two-branch criterion. The second derivatives are
required only on their own closed branch. Continuity at interval
endpoints is separate, so an endpoint square-root singularity is not
silently assigned a finite second derivative.
-/
theorem concaveOn_choose {q f g df dg ddf ddg : ℝ→ℝ} {l r : ℝ}
    (hc : ContinuousOn (choose q f g) (Icc l r))
    (hq : ∀ x∈Ioo l r,ContinuousAt q x)
    (hf : ∀ x∈Ioo l r,HasDerivAt f (df x) x)
    (hg : ∀ x∈Ioo l r,HasDerivAt g (dg x) x)
    (hdf : ∀ x∈Ioo l r,HasDerivAt df (ddf x) x)
    (hdg : ∀ x∈Ioo l r,HasDerivAt dg (ddg x) x)
    (he : ∀ x∈Ioo l r,q x=0→f x=g x)
    (hde : ∀ x∈Ioo l r,q x=0→df x=dg x)
    (hddf : ∀ x∈Ioo l r,0≤q x→ddf x≤0)
    (hddg : ∀ x∈Ioo l r,q x≤0→ddg x≤0) :
    ConcaveOn ℝ (Icc l r) (choose q f g) := by
  have hder (x : ℝ) (hx : x∈Ioo l r) :
      HasDerivAt (choose q f g) (choose q df dg x) x :=
    hasDerivAt_choose (hq x hx) (hf x hx) (hg x hx) (he x hx) (hde x hx)
  have hcont (x : ℝ) (hx : x∈Ioo l r) : ContinuousAt (choose q df dg) x :=
    continuousAt_choose (hq x hx) (hdf x hx).continuousAt
      (hdg x hx).continuousAt (hde x hx)
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc
  · intro x hx
    exact (hder x (by simpa only [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x∈Ioo l r := by simpa only [interior_Icc] using hx
    have hy' : y∈Ioo l r := by simpa only [interior_Icc] using hy
    rw [(hder x hx').deriv,(hder y hy').deriv]
    have hins (z : ℝ) (hz : z∈Icc x y) : z∈Ioo l r :=
      ⟨hx'.1.trans_le hz.1,hz.2.trans_lt hy'.2⟩
    have hcc : ContinuousOn (choose q df dg) (Icc x y) :=
      fun z hz=>(hcont z (hins z hz)).continuousWithinAt
    apply image_le_of_liminf_slope_right_le_deriv_boundary hcc
      (B:=fun _=>choose q df dg x) (B':=fun _=>0) le_rfl continuousOn_const
      (fun z _=>(hasDerivAt_const z (choose q df dg x)).hasDerivWithinAt)
    · intro z hz e he0
      have hz' := hins z ⟨hz.1,hz.2.le⟩
      exact right_slope_nonpos (hq z hz') (hdf z hz') (hdg z hz')
        (hde z hz') (hddf z hz') (hddg z hz') he0
    · exact ⟨hxy,le_rfl⟩

end
end DiskCovering.N23.Lower.Energy.TwoBranchConcavity
