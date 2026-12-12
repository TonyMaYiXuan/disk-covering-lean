module

public import DiskCovering.N29.Lower.B15.CutPrice
public import DiskCovering.N29.Lower.B15.ChordOwnerPrice
public import DiskCovering.N29.Lower.B15.K11.ChordWinding

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Eleven
open K11.Classification.OwnerAnnulus.Fifteen.Eleven (closedShellArc complementary_chord_walks)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch diskEdges positiveOwners)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)

open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.CentralPatch.DiskRayCone Energy.SupportCapacity.SupportCapacityGeometry Geometry.FiniteComplex.FiniteDirectedCycles
open Ten.Four.Chord (seven_cut_no_turn small radiusDom footprint face_carrier_price sharp)
open scoped Classical BigOperators

noncomputable section

private theorem midpoint_carrier {x y : Point} (hx : 0 < length x) (hy : 0 < length y)
    (acute : Geometry.Basic.VectorAngle.angle x y ≤ 139/100) :
    edgeLength x y / 2 < length (edgeMidpoint x y) ∧
      sqDist x (edgeMidpoint x y) = (edgeLength x y / 2)^2 ∧
      sqDist y (edgeMidpoint x y) = (edgeLength x y / 2)^2 := by
  have angle : Geometry.Basic.VectorAngle.angle x y < Real.pi/2 := by
    linarith only [acute, Real.pi_gt_d4]
  have cos := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(Geometry.Basic.VectorAngle.angle_mem_Icc x y).1,Real.pi_pos],angle⟩
  have dotPos := calc
    0 < length x * length y * Real.cos (Geometry.Basic.VectorAngle.angle x y) := mul_pos (mul_pos hx hy) cos
    _ = dot x y := (Geometry.Basic.VectorAngle.gram x y).symm
  rw [midpoint_dot] at dotPos
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    linarith only [dotPos, pow_le_pow_left₀ (length_nonneg _) h 2]
  all_goals
    simp only [edgeLength, div_pow, length_sq]
    dsimp [edgeMidpoint, sqDist, sqNorm, vsub]
    ring

private theorem shell_far_original {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r ≤ (Root.cap : ℝ))
    (i : Fin P.size) : r < length (d (P.vertices i)) := by
  have mem := P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  have low := DiskCovering.N29.Lower.Classification.Eighteen.shell_lower D M.covering W (Q := Q) mem
  norm_num [Root.cap] at cap
  linarith only [cap,low]

/-- Price the actual exterior faces of the arc and close it with the
midpoint disk of its own chord. The shell edges keep their original owners,
including repeated owners and negative angular increments. -/
theorem actual_closed_arc_no_turn {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r ≤ (Root.cap : ℝ))
    (owners : (positiveOwners d).card = 15) (start : Fin P.size) (steps : ℕ) (few : steps ≤ 7)
    (acute : Geometry.Basic.VectorAngle.angle (d (P.vertices start))
      (d (P.vertices (((finRotate P.size : Fin P.size → Fin P.size)^[steps]) start))) ≤ 139/100) :
    (∑ j ∈ Finset.range (steps+1), signedIncrement (closedShellArc d P start steps j)
      (closedShellArc d P start steps (j+1))) < 2*Real.pi := by
  let O := ↥(positiveOwners d)
  let x (i : Fin P.size) := d (P.vertices i)
  let slot (j : ℕ) := ((finRotate P.size : Fin P.size → Fin P.size)^[j]) start
  let z := closedShellArc d P start steps
  let label (i : Fin P.size) : O := ⟨P.supporter i,P.genuine_owner i⟩
  let tag (j : Fin (steps+1)) : O ⊕ Unit :=
    if j.val < steps then Sum.inl (label (slot j.val)) else Sum.inr ()
  let c : O ⊕ Unit → Point := Sum.elim (fun o => d o.val) (fun _ => edgeMidpoint (x start) (x (slot steps)))
  let R : O ⊕ Unit → ℝ := Sum.elim (fun _ => 2*r) (fun _ => edgeLength (x start) (x (slot steps))/2)
  let radial (o : O) : ℝ := Ten.Four.Chord.t d o.val
  have count : Fintype.card O = 15 := (Fintype.card_coe _).trans owners
  have dom (o : O) := radiusDom M cap o.property
  have circ : Real.pi ≤ ∑ o : O, DiskCovering.N29.Lower.Classification.ShellPrice.beta (radial o) := by
    have h := footprint M cap
    rw [← Finset.sum_coe_sort] at h
    exact h
  have shellPos (i : Fin P.size) : 0 < length (x i) :=
    M.covering.1.trans_lt (shell_far_original D P M W cap i)
  have chord := midpoint_carrier (shellPos start) (shellPos (slot steps)) acute
  have ownerFar (o : O) : 2*r < length (d o.val) := by
    have lo := (dom o).1
    have qr := small cap
    norm_num [radial,Ten.Four.Chord.t,DiskCovering.N29.Lower.Classification.EightPrice.radialAt,DiskCovering.N29.Lower.Classification.ShellPrice.q] at lo qr ⊢
    linarith only [lo,qr]
  have near (u : O ⊕ Unit) : 0 ≤ R u := by
    cases u with
    | inl o => exact mul_nonneg (by norm_num) M.covering.1
    | inr u => exact div_nonneg (length_nonneg _) (by norm_num)
  have far (u : O ⊕ Unit) : R u < length (c u) := by
    cases u with
    | inl o => exact ownerFar o
    | inr u => exact chord.1
  have positive (j : ℕ) (_ : j ≤ steps+1) : 0 < length (z j) := by
    unfold z closedShellArc
    split <;> exact shellPos _
  have step (j : ℕ) (h : j < steps) :
      z j = x (slot j) ∧ z (j+1) = x (finRotate P.size (slot j)) := by
    simp [z, closedShellArc, h.le, Nat.succ_le_of_lt h, x, slot, Function.iterate_succ_apply']
  have close : z steps = x (slot steps) ∧ z (steps+1) = x start := by
    simp [z,closedShellArc,x,slot]
  have air (i : Fin P.size) := face_carrier_price D M cap (P.genuine_owner i) (P.outside i)
  have angle (j : ℕ) (hj : j < steps+1) : signedIncrement (z j) (z (j+1)) < Real.pi := by
    by_cases h : j < steps
    · rw [(step j h).1,(step j h).2]
      apply (le_abs_self _).trans_lt
      rw [abs_signedIncrement (shellPos _) (shellPos _)]
      exact (air (slot j)).2.2.2
    · have eq : j = steps := by omega
      rw [eq,close.1,close.2]
      apply (le_abs_self _).trans_lt
      rw [abs_signedIncrement (shellPos _) (shellPos _), Geometry.Basic.VectorAngle.angle_symm]
      linarith only [acute, Real.pi_gt_d4]
  have pay (j : Fin (steps+1)) : sqDist (z j.val) (c (tag j)) ≤ (R (tag j))^2 ∧
      sqDist (z (j.val+1)) (c (tag j)) ≤ (R (tag j))^2 := by
    by_cases h : j.val < steps
    · rw [(step _ h).1,(step _ h).2]
      simpa only [tag,h,ite_true,c,R,Sum.elim_inl,label,x] using
        And.intro (air (slot j.val)).1 (air (slot j.val)).2.1
    · have eq : j.val = steps := by have := j.isLt; omega
      rw [eq,close.1,close.2]
      simp [tag,h,c,R,chord.2.1,chord.2.2]
  have singlePrice (j : Fin (steps+1)) (o : O) (known : tag j = Sum.inl o) :
      max (signedIncrement (z j.val) (z (j.val+1))) 0 / 2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (radial o) := by
    have h : j.val < steps := by
      by_contra h
      simp [tag,h] at known
    have same : label (slot j.val) = o := by simpa [tag,h] using known
    rw [(step _ h).1,(step _ h).2]
    have bound := (air (slot j.val)).2.2.1
    change Geometry.Basic.VectorAngle.angle (x (slot j.val)) (x (finRotate P.size (slot j.val)))/2 ≤
      DiskCovering.N29.Lower.Classification.ShellPrice.h (radial (label (slot j.val))) at bound
    rw [same] at bound
    apply le_trans _ bound
    rw [← abs_signedIncrement (shellPos _) (shellPos _)]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  have cone (o : O) : Real.pi * width (c (.inl o)) (R (.inl o)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (radial o) := by
    have pos := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) M.covering.1).trans_lt (ownerFar o)
    have qpos : 0 < (DiskCovering.N29.Lower.Classification.ShellPrice.q : ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]
    change Real.pi * (Real.arcsin ((2*r)/length (d o.val))/Real.pi) ≤
      Real.arcsin (2/((DiskCovering.N29.Lower.Classification.ShellPrice.q : ℝ)*length (d o.val)))
    rw [mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
    apply Real.arcsin_le_arcsin
    apply (div_le_div_iff₀ pos (mul_pos qpos pos)).mpr
    have scale := mul_le_mul_of_nonneg_right (small cap) pos.le
    nlinarith only [scale]
  have countOne (j : Fin (steps+1)) :
      (∑ o : O, if tag j = Sum.inl o then (1:ℕ) else 0) = if j.val < steps then 1 else 0 := by
    by_cases h : j.val < steps
    · simp only [tag,h,ite_true,Sum.inl.injEq]
      rw [Finset.sum_eq_single (label (slot j.val))]
      · simp
      · intro o _ ne
        simp [Ne.symm ne]
      · simp
    · simp [tag,h]
  have countEdges :
      (∑ o : O, (Finset.univ.filter (fun j => tag j = Sum.inl o)).card) = steps := by
    calc
      _ = ∑ o : O,∑ j : Fin (steps+1), if tag j = Sum.inl o then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_boole]
        apply congrArg Finset.card
        ext j
        simp only [Finset.mem_filter]
      _ = ∑ j : Fin (steps+1),∑ o : O, if tag j = Sum.inl o then (1:ℕ) else 0 := Finset.sum_comm
      _ = steps := by
        simp_rw [countOne]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ite_false, add_zero]
        simp
  have fewEdges : (∑ o : O, (Finset.univ.filter (fun j => tag j = Sum.inl o)).card) ≤ 7 := by
    rw [countEdges]
    exact few
  have chordIndex : Finset.univ.filter (fun j => tag j = Sum.inr ()) = {Fin.last steps} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases h : j.val < steps
    · have different : j ≠ Fin.last steps := fun eq => by simp [eq] at h
      simp [tag,h,different]
    · have eq : j = Fin.last steps := Fin.ext (by have := j.isLt; simpa using (show j.val = steps by omega))
      simp [tag,eq]
  have closing : (∑ j ∈ Finset.univ.filter (fun j => tag j = Sum.inr ()),
      max (signedIncrement (z j.val) (z (j.val+1))) 0 / 2) ≤ 139/200 := by
    rw [chordIndex,Finset.sum_singleton,Fin.val_last,close.1,close.2]
    have bound : |signedIncrement (x (slot steps)) (x start)| ≤ 139/100 := by
      rw [abs_signedIncrement (shellPos _) (shellPos _), Geometry.Basic.VectorAngle.angle_symm]
      exact acute
    have cut := max_le ((le_abs_self _).trans bound) (by norm_num : (0:ℝ) ≤ 139/100)
    linarith only [cut]
  exact seven_cut_no_turn count z tag c R radial dom circ near far positive angle pay
    fewEdges singlePrice cone closing

/-- A chord splitting an eleven-shell into two arcs of at most seven original
edges is impossible at fifteen owners. Both payments consume the same
shell and the very same original chord. -/
theorem no_four_or_five_chord {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r ≤ (Root.cap : ℝ))
    (owners : (positiveOwners d).card = 15) (size : P.size = 11)
    (winding : (∑ i, signedIncrement (d (P.vertices i))
      (d (P.vertices (finRotate P.size i)))) = 2*Real.pi)
    (start : Fin P.size) (steps : ℕ) (span : steps = 4 ∨ steps = 5) :
    ({P.vertices start,
      P.vertices (((finRotate P.size : Fin P.size → Fin P.size)^[steps]) start)} : Finset (Fin n)) ∉
      diskEdges D.labels.1 := by
  intro edge
  let next : Fin P.size → Fin P.size := finRotate P.size
  let finish := next^[steps] start
  have bound : steps ≤ P.size := by omega
  have reverse : next^[P.size-steps] finish = start := by
    dsimp only [finish]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel bound]
    apply Fin.ext
    simp [next, finRotate_iterate_val, Nat.mod_eq_of_lt start.isLt]
  have mem (i : Fin P.size) : P.vertices i ∈ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by
    unfold DiskCovering.N29.Lower.Classification.Eighteen.shell
    rw [← P.vertex_set]
    exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  have acute := sharp M W cap owners (mem start) (mem finish) (DiskCovering.N29.Lower.Classification.Eighteen.mem_neighbors.mpr edge)
  have acute' : Geometry.Basic.VectorAngle.angle (d (P.vertices finish))
      (d (P.vertices (next^[P.size-steps] finish))) ≤ 139/100 := by
    rw [reverse, Geometry.Basic.VectorAngle.angle_symm]
    exact acute
  have walks := (complementary_chord_walks D P M.covering (shell_far_original D P M W cap)
    winding start steps bound edge).2
  have first := actual_closed_arc_no_turn D P M W cap owners start steps (by omega) acute
  have second := actual_closed_arc_no_turn D P M W cap owners finish (P.size-steps) (by omega) acute'
  exact walks.elim (not_le_of_gt first) (not_le_of_gt second)

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Eleven
