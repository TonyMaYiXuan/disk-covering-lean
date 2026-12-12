module

public import DiskCovering.N29.Lower.B18.K9.Chord
meta import DiskCovering.N29.Lower.B18.K9.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (Lifts NineGeometry NineLabels endpoint slot slot_succ span span_nine step_limit)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.PolarChordDistance Set
open scoped BigOperators Classical
noncomputable section

theorem slot_add {m : ℕ} [NeZero m] (i : Fin m) (k l : ℕ) : slot (slot i k) l=slot i (k+l) := by
  apply Fin.ext
  simp [slot,Nat.add_assoc]

theorem span_add {m : ℕ} [NeZero m] (a : Lifts m) (i : Fin m) (k l : ℕ) :
    span a i (k+l)=span a i k+span a (slot i k) l := by
  simp only [span,Finset.sum_range_add,slot_add]

theorem span_abs {m : ℕ} [NeZero m] (a : Lifts m) (top : ∀ j,|(a j).val|≤82/100) (i : Fin m) (k : ℕ) :
    |span a i k|≤(k:ℝ)*(82/100) := by
  unfold span
  calc _ ≤ ∑ j∈Finset.range k,|(a (slot i j)).val| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j∈Finset.range k,(82/100:ℝ) := Finset.sum_le_sum (fun _ _ => top _)
       _ = _ := by simp [nsmul_eq_mul]

theorem cos_span {n m : ℕ} [NeZero m] {d : Fin n→Point} {v : Fin m→Fin n} {a : Lifts m}
    (H : NineGeometry d v a) (hpos : ∀ j,0<length (d (v j))) (i : Fin m) (k : ℕ) :
    Real.cos (span a i k) = Real.cos (Geometry.Basic.VectorAngle.angle (d (v i)) (d (v (slot i k)))) := by
  let p := d (v i)
  let z := d (v (slot i k))
  let φ := Geometry.CentralPatch.DiskRayCone.phase p
  have hp : p=polarPoint (length p) φ := Geometry.CentralPatch.DiskRayCone.phase_rep _ (hpos i)
  have hz : z=polarPoint (length z) (φ+span a i k) := endpoint H hpos i k
  have he := congrArg₂ dot hp hz
  rw [dot_polarPoint,add_sub_cancel_left] at he
  apply mul_left_cancel₀ (mul_pos (hpos i) (hpos _)).ne'
  exact he.symm.trans (Geometry.Basic.VectorAngle.gram p z)

/-- In the ±2π window the indicated cosine selects the principal branch.
The strict endpoint condition rules out both wrapped branches. -/
theorem unwrap {u θ b : ℝ} (hu : |u|<2*Real.pi-b) (hθ : θ∈Icc (0:ℝ) Real.pi)
    (ht : θ≤b) (hcos : Real.cos u=Real.cos θ) : |u|≤b := by
  have h : Real.arccos (Real.cos |u|)=θ := by rw [Real.cos_abs,hcos,Real.arccos_cos hθ.1 hθ.2]
  by_cases hπ : |u|≤Real.pi
  · rw [Real.arccos_cos (abs_nonneg _) hπ] at h
    exact h.le.trans ht
  · let w := 2*Real.pi-|u|
    have hw : 0≤w := by dsimp [w]; linarith [hθ.1]
    have hw' : w≤Real.pi := by dsimp [w]; linarith
    have he : θ=w := by
      rw [← h,show Real.cos |u|=Real.cos w by simp [w,Real.cos_two_pi_sub]]
      exact Real.arccos_cos hw hw'
    dsimp [w] at he; linarith

private theorem to_support {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) {i j o : Fin n}
    (hf : ({i,j,o} : Finset (Fin n))∈D.labels.1) :
    sqDist (d i) (d o)≤(2*r)^2 ∧ sqDist (d j) (d o)≤(2*r)^2 := by
  obtain ⟨w,_,hw⟩ := D.face_rods hc hf
  have one (k) (hk : k∈({i,j,o}:Finset (Fin n))) : sqDist (d k) (d o)≤(2*r)^2 := by
    have h₁ := length_le_radius_of_sqDist_le hc.1 (hw k hk).1
    have h₂ := length_le_radius_of_sqDist_le hc.1 (hw o (by simp)).1
    have h₃ := length_vsub_triangle (d k) w (d o)
    rw [length_vsub_swap w (d o)] at h₃
    have h := pow_le_pow_left₀ (length_nonneg _) (show length (Geometry.Basic.vsub (d k) (d o))≤2*r by linarith) 2
    change sqNorm (Geometry.Basic.vsub (d k) (d o)) ≤ (2*r)^2
    rwa [← length_sq]
  exact ⟨one _ (by simp),one _ (by simp)⟩

/-- The complete signed span from the beginning of one edge to the end
of another is paid by their common real owner. Intermediate nonmatching
labels are allowed. The wider six-edge window is needed for the 3/6 cut. -/
theorem same_support_span {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels S (positiveOwners d) D.labels.1 v o) (H : NineGeometry d v a)
    (hpos : ∀ j,0<length (d (v j))) (i : Fin m) (k : ℕ) (hk : k≤5)
    (same : o (slot i k)=o i) :
    |span a i (k+1)|≤2*Real.arcsin (2*r/length (d (o i))) ∧
    2*Real.arcsin (2*r/length (d (o i)))≤122/100 := by
  have hr := cover_radius_pos L.covering
  have scale := scaled_target hr hu
  have far := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le (o i) (W.positive_touch (P.2.2.1 i))
  have hq : (q:ℝ)*r<1 := (lt_div_iff₀ hr).mp scale
  have hfar : 2*r<length (d (o i)) := by norm_num [q] at hq; linarith
  have lower : 0<length (d (o i)) := by linarith
  have ratio : 2*r/length (d (o i))≤((2/(q-1):ℚ):ℝ) := by
    push_cast
    apply (div_le_div_iff₀ lower (by norm_num [q])).mpr
    nlinarith only [far,hq]
  have bound : 2*Real.arcsin (2*r/length (d (o i)))≤122/100 := by
    have h := Exact.Interval.InverseTrigUpper.asin_sound fixed_angles.2.2 ratio
    norm_num [repeatHalf] at h; linarith
  have first := (to_support D L.covering (P.2.2.2 i)).1
  have last := (to_support D L.covering (P.2.2.2 (slot i k))).2
  rw [same,← slot_succ] at last
  have hθ := Geometry.Rod.AngularWitness.common_witness_angle (by linarith : 0≤2*r) hfar first last
  have hsum := span_abs a (step_limit (D:=D) L W hu P H hpos) i (k+1)
  have hkr : ((k+1 : ℕ):ℝ)≤6 := by exact_mod_cast (show k+1≤6 by omega)
  exact ⟨unwrap (by linarith [Real.pi_gt_d4]) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) hθ (cos_span H hpos i (k+1)),bound⟩

/-- Every repeated support of this actual nine-cycle consists of adjacent
edges. No assumption on how the supports appear around the annulus. -/
theorem same_support_adjacent {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels S (positiveOwners d) D.labels.1 v o) (H : NineGeometry d v a)
    (hpos : ∀ j,0<length (d (v j))) {i j : Fin 9} (same : o j=o i) :
    i=j ∨ j=slot i 1 ∨ i=slot j 1 := by
  have exclude (x : Fin 9) (k : ℕ) (hl : 2≤k) (hh : k≤4) (h : o (slot x k)=o x) : False := by
    obtain ⟨ha,hb⟩ := same_support_span (D:=D) L W hu P H hpos x k (by omega) h
    let m := 9-(k+1)
    have hm : k+1+m=9 := by dsimp [m]; omega
    have hmr : (m:ℝ)≤6 := by exact_mod_cast (show m≤6 by dsimp [m]; omega)
    have full := span_add a x (k+1) m
    rw [hm,span_nine,H.1] at full
    have tail := span_abs a (step_limit (D:=D) L W hu P H hpos) (slot x (k+1)) m
    linarith only [full,ha,hb,le_abs_self (span a x (k+1)),le_abs_self (span a (slot x (k+1)) m),
      tail,hmr,Real.pi_gt_d4]
  have finite : ∀ x y : Fin 9, x=y ∨ y=slot x 1 ∨ x=slot y 1 ∨
      (∃ k : Fin 5, 2≤k.val ∧ y=slot x k.val) ∨ (∃ k : Fin 5, 2≤k.val ∧ x=slot y k.val) := by
    native_decide
  rcases finite i j with h | h | h | ⟨k,hk,h⟩ | ⟨k,hk,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (exclude i k.val hk (by omega) (h ▸ same)).elim
  · exact (exclude j k.val hk (by omega) (h ▸ same.symm)).elim

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
