module

public import DiskCovering.N25.Lower.Classification.B14AnnularForm
public import DiskCovering.N25.Lower.Classification.B14FacePrice
public import DiskCovering.N25.Lower.Classification.B14FaceBudget

@[expose] public section

/-! Interpret the signed rational annular rows at the original Voronoi faces. -/

namespace DiskCovering.N25.Lower.Classification.B14AnnularForm
open Root (radius_lt_upper)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N25.Lower.Classification.B14OrientedForm DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

noncomputable section
theorem radiusCap {ρ : ℝ} (C : Prepared25 ρ) : ρ^2≤(U:ℝ)^2 := by
  have hr : ρ≤(U:ℝ) := C.radius_lt.le.trans (by simpa [U] using radius_lt_upper.le)
  simpa only [pow_two] using mul_self_le_mul_self C.cover.1 hr

theorem areaCap {ρ : ℝ} (C : Prepared25 ρ) : 3*Real.sqrt 3/4*ρ^2 ≤ (cap:ℝ) := by
  have hroot : Real.sqrt 3 ≤ 173205081/100000000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have c0 : 3*Real.sqrt 3/4 ≤ (129903811/100000000:ℝ) := by linarith
  dsimp [cap]
  push_cast
  exact mul_le_mul c0 (radiusCap C) (sq_nonneg _) (by norm_num)

theorem Face.realized {ρ : ℝ} (C : Prepared25 ρ) (f : Face) (ok : f.check=true)
    (z : V → Point) (site : V → Fin C.m) (F : VoronoiFace C.center)
    (pos : ∀ v∈[f.a,f.b,f.c],z v=C.center (site v))
    (members : ∀ v∈[f.a,f.b,f.c],site v ∈ F.val) : B14OrientedForm.Item.Realized z f.item := by
  let u : ℝ := (price f.u:ℝ)
  let v : ℝ := (price f.v:ℝ)
  let w : ℝ := (price f.w:ℝ)
  change decide (_ ∧ _ ∧ _ ∧ _)=true at ok
  have H := of_decide_eq_true ok
  have H' : 0<u+v+w ∧ (clipped f.uv:ℝ)*(u+v+w)≤u*v ∧
      (clipped f.vw:ℝ)*(u+v+w)≤v*w ∧ (clipped f.uw:ℝ)*(u+v+w)≤u*w := by
    dsimp only [u,v,w]
    dsimp only [Face.total] at H
    exact_mod_cast H
  let leg : Fin 3 → Fin C.m := ![site f.a,site f.b,site f.c]
  have hI (i : Fin 3) : leg i∈F.val := by
    fin_cases i <;> exact members _ (by simp)
  let p : Fin 3 → ℝ := ![u,v,w]
  have hp := DiskCovering.N25.Lower.Classification.B14Exclusion.face_pair_budget C F leg hI p (by simpa [p] using H'.1)
  change (u*v*sqDist (C.center (site f.a)) (C.center (site f.b)) +
    v*w*sqDist (C.center (site f.b)) (C.center (site f.c)) +
    u*w*sqDist (C.center (site f.a)) (C.center (site f.c)))/(u+v+w) ≤ (u+v+w)*ρ^2 at hp
  have q {a b : ℝ} (h : a*(u+v+w)≤b) {x : ℝ} (hx : 0≤x) : a*x≤b*x/(u+v+w) := by
    apply (le_div_iff₀ H'.1).2
    calc
      _ = (a*(u+v+w))*x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hx
  have nonneg (x y : Point) : 0≤sqDist x y := by dsimp [sqDist]; positivity
  have hA := q H'.2.1 (nonneg (C.center (site f.a)) (C.center (site f.b)))
  have hB := q H'.2.2.1 (nonneg (C.center (site f.b)) (C.center (site f.c)))
  have hD := q H'.2.2.2 (nonneg (C.center (site f.a)) (C.center (site f.c)))
  have hU := mul_le_mul_of_nonneg_left (radiusCap C) H'.1.le
  simp only [B14OrientedForm.Item.Realized,Face.item,Bool.false_eq_true,ite_false,eval,B14OrientedForm.Atom.eval,Rat.cast_mul,
    Rat.cast_pow,Face.total,Rat.cast_add,add_zero,pos _ (by simp : f.a∈[f.a,f.b,f.c]),
    pos _ (by simp : f.b∈[f.a,f.b,f.c]),pos _ (by simp : f.c∈[f.a,f.b,f.c])]
  change _≤(u+v+w)*(U:ℝ)^2
  rw [add_div,add_div] at hp
  linarith only [hA,hB,hD,hp,hU]

theorem Face.area_eval (f : Face) (z : V → Point) :
    eval z f.area=DiskCovering.N25.Lower.Classification.B14FaceBudget.triple (z f.a) (z f.b) (z f.c) := by
  simp [Face.area,eval,B14OrientedForm.Atom.eval,DiskCovering.N25.Lower.Classification.B14FaceBudget.triple]; ring

theorem cycle_eval (v : I → V) (z : V → Point) :
    eval z (cycle v)=DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i:I => i+1) (fun i => z (v i)) := by
  have sum_rule (l : List I) : eval z (l.map (fun i:I => ((1/2:ℚ),B14OrientedForm.Atom.cross (v i) (v (i+1)))))=
      (l.map (fun i => (1/2:ℝ)*cross (z (v i)) (z (v (i+1))))).sum := by
    induction l with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, eval, B14OrientedForm.Atom.eval, ih,
          Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [cycle,sum_rule,List.sum_map_mul_left,DiskCovering.Energy.Analytic.CircleAnchorArea.area]
  rw [←List.toFinset_finRange,←List.sum_toFinset _ (List.nodup_finRange 14)]

theorem chords_eval (z : V → Point) :
    eval z chords=(1/5:ℝ)*∑i:I,sqDist (z (Z i)) (z (Z (i+1))) := by
  have h (l : List I) : eval z (l.map (fun i:I=>((1/5:ℚ),B14OrientedForm.Atom.rod (Z i) (Z (i+1)))))=
      (1/5:ℝ)*(l.map (fun i => sqDist (z (Z i)) (z (Z (i+1))))).sum := by
    induction l with
    | nil => simp [eval]
    | cons i tail ih =>
        simp only [List.map_cons, List.sum_cons, eval, B14OrientedForm.Atom.eval, ih,
          Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mul_add]
  rw [chords,h,←List.toFinset_finRange,←List.sum_toFinset _ (List.nodup_finRange 14)]

end
end DiskCovering.N25.Lower.Classification.B14AnnularForm
