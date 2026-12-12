module

public import DiskCovering.N29.Lower.B18.K9.Cycle
meta import DiskCovering.N29.Lower.B18.K9.Cycle

@[expose] public section

namespace DiskCovering.N29.Lower.B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord (face_step fixed_angles q reduced reduced_mem stepHalf)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length neighbors shell shell_lower)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm)
open Set Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

def slot {m : ℕ} [NeZero m] (i : Fin m) (k : ℕ) : Fin m := ⟨(i.val+k)%m,Nat.mod_lt _ (NeZero.pos _)⟩

theorem slot_zero {m : ℕ} [NeZero m] (i : Fin m) : slot i 0=i := by apply Fin.ext; simp [slot,Nat.mod_eq_of_lt]
theorem slot_succ {m : ℕ} [NeZero m] (i : Fin m) (k : ℕ) : slot i (k+1)=finRotate m (slot i k) := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (i.val + (k + 1)) % m = (((i.val + k) % m) + 1) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem lift_angle {n m : ℕ} {d : Fin n→Point} {v : Fin m→Fin n} {a : Lifts m}
    (H : NineGeometry d v a) (hpos : ∀ i,0<length (d (v i))) (i : Fin m) :
    |(a i).val|=Geometry.Basic.VectorAngle.angle (d (v i)) (d (v (finRotate m i))) := by
  unfold Geometry.Basic.VectorAngle.angle
  rw [H.2.2 i,mul_div_cancel_left₀ _ (mul_pos (hpos i) (hpos _)).ne',
    ← Real.cos_abs (a i).val,Real.arccos_cos (abs_nonneg _) (abs_le.mpr (a i).property)]

theorem step_limit {n m : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels S (positiveOwners d) D.labels.1 v o) (H : NineGeometry d v a)
    (hpos : ∀ i,0<length (d (v i))) (i : Fin m) : |(a i).val| ≤ 82/100 := by
  rw [lift_angle H hpos]
  have hv := (reduced_mem L W (⟨o i,P.2.2.1 i⟩)).1
  have hl : (2:ℝ)<q := by norm_num [q]
  have hs := Exact.Interval.InverseTrigUpper.asin_sound fixed_angles.1 (x:=1/(reduced r (d (o i))-1)) (by
    push_cast; apply one_div_le_one_div_of_le (by linarith) (by linarith))
  have hh := face_step D L W hu (P.2.2.1 i) (P.2.2.2 i)
  rw [one_div] at hh
  norm_num [stepHalf] at hs
  linarith

private theorem phase_edge {p q : Point} {φ δ : ℝ} (hp : 0<length p)
    (hrep : p=polarPoint (length p) φ)
    (hc : cross p q=length p*length q*Real.sin δ)
    (hd : dot p q=length p*length q*Real.cos δ) :
    q=polarPoint (length q) (φ+δ) := by
  have hx : sqNorm p*q.1=dot p q*p.1-cross p q*p.2 := by dsimp [sqNorm,dot,cross]; ring
  have hy : sqNorm p*q.2=dot p q*p.2+cross p q*p.1 := by dsimp [sqNorm,dot,cross]; ring
  have hpx : p.1=length p*Real.cos φ := congrArg Prod.fst hrep
  have hpy : p.2=length p*Real.sin φ := congrArg Prod.snd hrep
  apply Prod.ext
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = dot p q*p.1-cross p q*p.2 := by simpa only [length_sq] using hx
      _ = _ := by rw [hd,hc,hpx,hpy]; simp only [polarPoint,Real.cos_add]; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = dot p q*p.2+cross p q*p.1 := by simpa only [length_sq] using hy
      _ = _ := by rw [hd,hc,hpx,hpy]; simp only [polarPoint,Real.sin_add]; ring

def span {m : ℕ} [NeZero m] (a : Lifts m) (i : Fin m) (k : ℕ) := ∑ j∈Finset.range k,(a (slot i j)).val

theorem endpoint {n m : ℕ} [NeZero m] {d : Fin n→Point} {v : Fin m→Fin n} {a : Lifts m}
    (H : NineGeometry d v a) (hpos : ∀ i,0<length (d (v i))) (i : Fin m) (k : ℕ) :
    let p := d (v (slot i k))
    p=polarPoint (length p) (Geometry.CentralPatch.DiskRayCone.phase (d (v i))+span a i k) := by
  induction k with
  | zero => simpa [span,slot_zero] using Geometry.CentralPatch.DiskRayCone.phase_rep _ (hpos i)
  | succ k ih =>
    simpa only [slot_succ,span,Finset.sum_range_succ,← add_assoc] using
      phase_edge (hpos (slot i k)) ih (H.2.1 (slot i k)) (H.2.2 (slot i k))

theorem span_nine (a : Lifts 9) (i : Fin 9) : span a i 9 = ∑ j,(a j).val := by
  rw [span, ← Fin.sum_univ_eq_sum_range]
  have rotated (j : Fin 9) : slot i j.val = i + j := Fin.ext rfl
  simpa only [rotated, Equiv.coe_addLeft] using
    Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin 9 => (a j).val)

private theorem span_upper (a : Lifts 9) (i : Fin 9) (off k : ℕ)
    (h : ∀ j,|(a j).val|≤82/100) :
    (∑ j∈Finset.range k,(a (slot i (off+j))).val) ≤ (k:ℝ)*(82/100) := by
  calc
    _ ≤ ∑ _j∈Finset.range k,(82/100 : ℝ) := Finset.sum_le_sum
      (fun j _ => (le_abs_self _).trans (h _))
    _ = _ := by simp [nsmul_eq_mul]

/-- The diagonal spanning four (hence also five in reverse) of the nine
consecutive shell edges has length strictly greater than 2r on the original
unperturbed configuration. This resolves every rotation in one statement. -/
theorem four_five_impossible {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) (i : Fin 9) :
    v (slot i 4) ∉ neighbors D.labels.1 (v i) := by
  let Hrad := 1-3*r
  have hr := cover_radius_pos L.covering
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have hlen (j) : Hrad≤length (d (v j)) := shell_lower D L.covering W
    (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j))
  have pos (j) : 0<length (d (v j)) := by dsimp [Hrad] at hlen; linarith [hlen j]
  have top := step_limit (D:=D) L W hu P H pos
  have ht : span a i 4≤4*(82/100) := by simpa [span] using span_upper a i 0 4 top
  have hh := span_upper a i 4 5 top
  have full : span a i 4+(∑ j∈Finset.range 5,(a (slot i (4+j))).val) = 2*Real.pi := by
    calc
      _ = span a i (4+5) := by unfold span; rw [Finset.sum_range_add]
      _ = 2*Real.pi := (span_nine a i).trans H.1
  have he : 2≤span a i 4 ∧ span a i 4≤2*Real.pi-2 := by
    constructor <;> linarith [Real.pi_gt_d2]
  have hsin : (4/5 : ℝ)≤Real.sin 1 := by
    simpa only [Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using
      (Exact.Interval.RationalTrig.sinRadianBounds_sound 1 (4/5) 1 (by native_decide)).1
  have hm : 2*r<2*Hrad*Real.sin (2/2) := by
    norm_num
    have hnon : 0≤2*Hrad := by dsimp [Hrad]; linarith
    have h := mul_le_mul_of_nonneg_left hsin hnon
    dsimp [Hrad] at h ⊢; linarith
  have far := Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum (Geometry.CentralPatch.DiskRayCone.phase_rep _ (pos i))
    (endpoint H pos i 4) (eta:=span a i 4) (by congr 1; ring) hr.le
    (show 0≤Hrad by dsimp [Hrad]; linarith) (by linarith [hlen i,hlen (slot i 4)])
    (by norm_num : (0:ℝ)≤2) (by linarith [Real.pi_gt_three]) he hm
  intro hadj
  have step := edge_length D L.covering hadj
  have hs := pow_le_pow_left₀ (length_nonneg _) step 2
  rw [length_sq] at hs
  change _ < sqNorm (Geometry.Basic.vsub _ _) at far
  nlinarith only [hs,far]

end
end DiskCovering.N29.Lower.B18.K9.Classification.Eighteen.Chord
