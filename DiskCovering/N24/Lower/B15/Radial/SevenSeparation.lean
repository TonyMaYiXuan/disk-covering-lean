module

public import DiskCovering.N24.Lower.B15.Radial.OriginalPatch
public import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.N24.Lower.B15.Radial.OriginalPatch

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length length_nonneg length_sq vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Wheel.PolarChordDistance Geometry.Basic.SignedAngle
open Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

def phases (a : ℝ) (g : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![a,a+g 0,a+g 0+g 1,a+g 0+g 1+g 2,a+g 0+g 1+g 2+g 3,a+g 0+g 1+g 2+g 3+g 4,a+g 0+g 1+g 2+g 3+g 4+g 5]

/-- The phase at each original shell label is lifted from the first label
using its real principal signed edge angles. -/
theorem lift_shell (S : Fin 7 → Point) (hp : ∀ i,0<length (S i))
    (g : Fin 7 → ℝ) (hg : ∀ i,g i=value (S i) (S (finRotate 7 i))) :
    ∃ a, ∀ i,S i=polarPoint (length (S i)) (phases a g i) := by
  obtain ⟨φ,_,hφ⟩ := Geometry.Radial.DiskRadialShadow.polar_turn (hp 0)
  let a := 2*Real.pi*φ
  have h0 : S 0=polarPoint (length (S 0)) (phases a g 0) := by
    simpa only [a,phases,polarPoint,boundaryPoint,vsmul,Matrix.cons_val_zero] using hφ
  have h1 : S 1=polarPoint (length (S 1)) (phases a g 1) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 0)) (hp 0) h0
    rw [← hg] at hv
    exact hv
  have h2 : S 2=polarPoint (length (S 2)) (phases a g 2) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 1)) (hp 1) h1
    rw [← hg] at hv
    exact hv
  have h3 : S 3=polarPoint (length (S 3)) (phases a g 3) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 2)) (hp 2) h2
    rw [← hg] at hv
    exact hv
  have h4 : S 4=polarPoint (length (S 4)) (phases a g 4) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 3)) (hp 3) h3
    rw [← hg] at hv
    exact hv
  have h5 : S 5=polarPoint (length (S 5)) (phases a g 5) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 4)) (hp 4) h4
    rw [← hg] at hv
    exact hv
  have h6 : S 6=polarPoint (length (S 6)) (phases a g 6) := by
    have hv := second_endpoint_phase (q:=S (finRotate 7 5)) (hp 5) h5
    rw [← hg] at hv
    exact hv
  exact ⟨a,fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6⟩

private theorem phases_separated (a : ℝ) (g : Fin 7 → ℝ) (hg : ∀ i,92/125 ≤ g i)
    (hs : ∑ i,g i=2*Real.pi) (i j : Fin 7) (hij : i<j)
    (hn : j ≠ finRotate 7 i) (hn' : i ≠ finRotate 7 j) :
    184/125 ≤ phases a g j-phases a g i ∧
    phases a g j-phases a g i ≤ 2*Real.pi-184/125 := by
  have hh : 2*Real.pi=g 0+g 1+g 2+g 3+g 4+g 5+g 6 := by
    rw [← hs]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) = _
    abel
  rw [hh]
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  have h4 := hg 4
  have h5 := hg 5
  have h6 := hg 6
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _) hij)
    | exact False.elim (hn rfl)
    | exact False.elim (hn' rfl)
    | constructor <;> norm_num [phases] <;> linarith only [h0,h1,h2,h3,h4,h5,h6]

private theorem cast_next {m k : ℕ} (e : m=k) (i : Fin m) :
    Fin.cast e (finRotate m i)=finRotate k (Fin.cast e i) := by subst k; rfl

/-- For a genuine seven-shell rim, the radial and angular gaps rule out
every nonconsecutive Voronoi adjacency, including wrap-around pairs. -/
theorem seven_chordless {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))
    (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (ho : deepSites D.center ⊆ originalBlock root)
    (hrad : ∀ i,3*D.rho/2≤length (shell D P i))
    (hgap : ∀ i,92/125≤value (shell D P i) (shell D P (finRotate P.size i))) :
    ∀ {i j : Fin P.size}, VoronoiAdjacent D.center (P.vertex i) (P.vertex j) →
      j=finRotate P.size i ∨ i=finRotate P.size j := by
  let e := finCongr h7.symm
  let S (i : Fin 7) := shell D P (e i)
  let g (i : Fin 7) := value (S i) (S (finRotate 7 i))
  have he (i : Fin 7) : e (finRotate 7 i)=finRotate P.size (e i) := cast_next h7.symm i
  have hs0 (i) : 92/125≤g i := by simpa only [g,S,he] using hgap (e i)
  have pos : 0<D.rho := by
    let u : Fin D.B := ⟨0,D.boundary.count_pos⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos u)
      ((D.halfArc_lt_pi_div_six u).trans (by linarith [Real.pi_pos]))).trans_le (D.halfArc_sine_le u)
  have sp (i) : 0<length (S i) := by dsimp [S]; linarith [hrad (e i)]
  obtain ⟨a,rep⟩ := lift_shell S sp g (fun _ => rfl)
  have hsum : ∑ i,g i=2*Real.pi := by
    have ht := rim_sum D P hu ho
    have heq : (∑ i, g i/(2*Real.pi))=1 := by
      dsimp only [g,S]
      simp_rw [he]
      exact (Equiv.sum_comp e (fun i => turn (shell D P i) (shell D P (finRotate P.size i)))).trans ht
    rw [← Finset.sum_div,div_eq_iff (by positivity : 2*Real.pi≠0)] at heq
    simpa using heq
  have ss : (67/100:ℝ) ≤ Real.sin (92/125) := by
    have h : Exact.Interval.RationalTrig.checkSinRadian (92/125) (67/100) 1=true := by native_decide
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ h).1
  have ordered (i j : Fin 7) (hij : i<j) (hn : j≠finRotate 7 i) (hn' : i≠finRotate 7 j)
      (had : VoronoiAdjacent D.center (P.vertex (e i)) (P.vertex (e j))) : False := by
    obtain ⟨_,w,hi,hj⟩ := had
    have upper := edgeLength_le_of_common_disk D.radius_nonneg (cell_distance_le D.covering hi)
      (cell_distance_le D.covering hj)
    change edgeLength (S i) (S j)≤2*D.rho at upper
    have lb := sqDist_gt_of_radial_sum (rep i) (rep j) rfl D.radius_nonneg
      (by positivity : 0≤3*D.rho/2)
      (by dsimp only [S]; linarith [hrad (e i),hrad (e j)] : 2*(3*D.rho/2)≤length (S i)+length (S j))
      (by norm_num : 0≤(184/125:ℝ)) (by linarith [Real.pi_gt_three] : (184/125:ℝ)≤Real.pi)
      (phases_separated a g hs0 hsum i j hij hn hn') (by
        rw [show (184/125:ℝ)/2=92/125 by norm_num]
        nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ss)])
    have u := pow_le_pow_left₀ (length_nonneg _) upper 2
    have sq : edgeLength (S i) (S j)^2=sqDist (S i) (S j) := by
      rw [edgeLength,length_sq]; rfl
    change edgeLength (S i) (S j)^2 ≤ _ at u
    rw [sq] at u
    nlinarith
  intro i j had
  by_contra! hn
  let x := e.symm i
  let y := e.symm j
  have hx : e x=i := e.apply_symm_apply _
  have hy : e y=j := e.apply_symm_apply _
  have xy : x≠y := fun t => had.1 (congrArg P.vertex (hx.symm.trans ((congrArg e t).trans hy)))
  have hn1 : y ≠ finRotate 7 x := by
    intro h
    exact hn.1 (hy.symm.trans ((congrArg e h).trans ((he x).trans (congrArg (finRotate P.size) hx))))
  have hn2 : x ≠ finRotate 7 y := by
    intro h
    exact hn.2 (hx.symm.trans ((congrArg e h).trans ((he y).trans (congrArg (finRotate P.size) hy))))
  rcases lt_or_gt_of_ne xy with lt|gt
  · exact ordered x y lt hn1 hn2 (by simpa only [hx,hy] using had)
  · exact ordered y x gt hn2 hn1 (by simpa only [hx,hy] using had.symm)

end
end DiskCovering.N24.Lower.B15.Radial
