module

public import DiskCovering.N12.Lower.Energy.ActualRows
public import DiskCovering.N12.Lower.Classification.OrbitRealization

@[expose] public section

/-! The catalog's short-path and Farkas semantics for an actual transported
realization. Every face path uses its one stored common witness. Chord
comparison is derived from the full circle-step semantics, so no global
choice of polar arguments is supplied as an extra hypothesis. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Root (angleCap squaredThreshold)
open Geometry.Basic (length)
open scoped BigOperators
open DiskCovering.N12.Lower.Classification
open Exact.Interval.GapAngleBox

theorem short_arc_lt_alpha_of_chord {d : ℕ} {r η : ℝ}
    (hd : 2 ≤ d ∧ d ≤ 5) (hr : r^2 < (squaredThreshold : ℝ))
    (hη : 0 ≤ η ∧ η ≤ Real.pi)
    (hchord : 2*(1-Real.cos η) ≤ (d : ℝ)^2*r^2) :
    η < (alpha d : ℝ) := by
  have hid : sqDist (Geometry.Wheel.PolarChordDistance.polarPoint 1 0)
      (Geometry.Wheel.PolarChordDistance.polarPoint 1 η) = 2*(1-Real.cos η) := by
    simp only [Geometry.Wheel.PolarChordDistance.polarPoint,one_mul,Real.cos_zero,Real.sin_zero,sqDist]
    nlinarith [Real.sin_sq_add_cos_sq η]
  apply short_arc_lt_alpha (u:=0) (v:=η) hd hr hη (by simp)
  rw [hid]
  exact hchord

namespace RealizedRows
open Root (angleCap squaredThreshold)
open Geometry.Basic (length)
noncomputable section
variable {B I : ℕ} {fs : List Face} {r : ℝ} (R : Realization B I fs r)

private theorem sqDist_symm' (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

private theorem shared_face_witness (fs : List Face) (u v : ℕ)
    (h : shareFace fs u v = true) :
    ∃ k : Fin fs.length, containsVertex fs k u ∧ containsVertex fs k v := by
  obtain ⟨f,hf,hfv⟩ := List.any_eq_true.mp h
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hf
  have hu : u = f.a ∨ u = f.b ∨ u = f.c := by
    have h' := (Bool.and_eq_true_iff.mp hfv).1
    simpa only [DiskCovering.N12.Lower.Energy.Metric.Face.has,Bool.or_eq_true,beq_iff_eq,or_assoc] using h'
  have hv : v = f.a ∨ v = f.b ∨ v = f.c := by
    have h' := (Bool.and_eq_true_iff.mp hfv).2
    simpa only [DiskCovering.N12.Lower.Energy.Metric.Face.has,Bool.or_eq_true,beq_iff_eq,or_assoc] using h'
  refine ⟨k,?_,?_⟩
  · unfold containsVertex
    rw [hk]
    simpa only [faceVertices,Finset.mem_insert,Finset.mem_singleton] using hu
  · unfold containsVertex
    rw [hk]
    simpa only [faceVertices,Finset.mem_insert,Finset.mem_singleton] using hv

theorem endpoint_rod (i : Fin B) (u : Fin (B+I))
    (hu : EndOf B i.val u.val) :
    sqDist (R.anchor i) (R.center u) ≤ r^2 := by
  rcases hu with hu | hu
  · have he : u = boundarySite i := Fin.ext hu
    rw [he]
    exact (R.boundary_rods i).1
  · have he : u = boundarySite (cyclicNext i) := Fin.ext hu
    rw [he]
    exact (R.boundary_rods i).2

private theorem length_two_path (i j : Fin B) (u : ℕ)
    (hi : EndOf B i.val u) (hj : EndOf B j.val u) :
    ∃ p : ℕ → Point, p 0 = R.anchor i ∧ p 2 = R.anchor j ∧
      ∀ k < 2, sqDist (p k) (p (k+1)) ≤ r^2 := by
  have hB : 0 < B := R.boundary_pos
  have hu : u < B+I := by
    rcases hi with rfl | rfl
    · have h := i.isLt; omega
    · have h := Nat.mod_lt (i.val+1) hB; omega
  let v : Fin (B+I) := ⟨u,hu⟩
  let p : ℕ → Point := fun k => if k=0 then R.anchor i else
    if k=1 then R.center v else R.anchor j
  refine ⟨p,by simp [p],by simp [p],?_⟩
  intro k hk
  interval_cases k
  · simpa [p,v] using endpoint_rod R i v hi
  · simpa [p,sqDist_symm'] using endpoint_rod R j v hj

private theorem length_four_path (i j : Fin B) (u v : ℕ)
    (hi : EndOf B i.val u) (hj : EndOf B j.val v)
    (hf : shareFace fs u v = true) :
    ∃ p : ℕ → Point, p 0 = R.anchor i ∧ p 4 = R.anchor j ∧
      ∀ k < 4, sqDist (p k) (p (k+1)) ≤ r^2 := by
  have hB : 0 < B := R.boundary_pos
  have hu : u < B+I := by
    rcases hi with rfl | rfl
    · have h := i.isLt; omega
    · have h := Nat.mod_lt (i.val+1) hB; omega
  have hv : v < B+I := by
    rcases hj with rfl | rfl
    · have h := j.isLt; omega
    · have h := Nat.mod_lt (j.val+1) hB; omega
  let u' : Fin (B+I) := ⟨u,hu⟩
  let v' : Fin (B+I) := ⟨v,hv⟩
  obtain ⟨f,hfu,hfv⟩ := shared_face_witness fs u v hf
  let p : ℕ → Point := fun k =>
    if k=0 then R.anchor i else if k=1 then R.center u' else
    if k=2 then R.witness f else if k=3 then R.center v' else R.anchor j
  refine ⟨p,by simp [p],by simp [p],?_⟩
  intro k hk
  interval_cases k
  · simpa [p] using endpoint_rod R i u' hi
  · simpa [p,sqDist_symm'] using R.face_rods f (v:=u') hfu
  · simpa [p] using R.face_rods f (v:=v') hfv
  · simpa [p,sqDist_symm'] using endpoint_rod R j v' hj

/-- The executable distance used in `rawRows` denotes an actual two- or
four-rod path, with the same endpoint anchors as the gap mask. -/
theorem shortDistance_path (i j : Fin B)
    (hd : 2 ≤ shortDistance B fs i.val j.val ∧
      shortDistance B fs i.val j.val ≤ 5) :
    ∃ p : ℕ → Point, p 0 = R.anchor i ∧
      p (shortDistance B fs i.val j.val) = R.anchor j ∧
      ∀ k < shortDistance B fs i.val j.val,
        sqDist (p k) (p (k+1)) ≤ r^2 := by
  dsimp only [shortDistance] at hd ⊢
  split_ifs at hd ⊢ with hsame htwo hfour
  · omega
  · have ht : i.val = (j.val+1)%B ∨
        (i.val+1)%B = j.val ∨ (i.val+1)%B = (j.val+1)%B := by
      simpa only [Bool.or_eq_true,beq_iff_eq,or_assoc] using htwo
    rcases ht with ht | ht | ht
    · exact length_two_path R i j i.val (Or.inl rfl) (Or.inr ht)
    · exact length_two_path R i j j.val (Or.inr ht.symm) (Or.inl rfl)
    · exact length_two_path R i j ((i.val+1)%B) (Or.inr rfl) (Or.inr ht)
  · have hf : shareFace fs i.val j.val = true ∨
        shareFace fs i.val ((j.val+1)%B) = true ∨
        shareFace fs ((i.val+1)%B) j.val = true ∨
        shareFace fs ((i.val+1)%B) ((j.val+1)%B) = true := by
      simpa only [Bool.or_eq_true,or_assoc] using hfour
    rcases hf with hf | hf | hf | hf
    · exact length_four_path R i j i.val j.val (Or.inl rfl) (Or.inl rfl) hf
    · exact length_four_path R i j i.val ((j.val+1)%B) (Or.inl rfl) (Or.inr rfl) hf
    · exact length_four_path R i j ((i.val+1)%B) j.val (Or.inr rfl) (Or.inl rfl) hf
    · exact length_four_path R i j ((i.val+1)%B) ((j.val+1)%B)
        (Or.inr rfl) (Or.inr rfl) hf
  · omega

theorem rawRows_sound (hB : 9 ≤ B ∧ B < 12)
    (hr : r^2 < (squaredThreshold : ℝ))
    (row : GapRow) (hrow : row ∈ rawRows B fs) :
    (∑ k : Fin B, (row.coeff k.val : ℝ)*R.gap k) ≤
      (alpha row.distance : ℝ) := by
  obtain ⟨i,hi,hrest⟩ := List.mem_flatMap.mp hrow
  obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hrest
  dsimp only at he
  have hiB : i < B := List.mem_range.mp hi
  have hjB : j < B := List.mem_range.mp hj
  by_cases hpair : i < j ∧ 2*(j-i) ≠ B
  · by_cases hcap : ((min (j-i) (B-(j-i)) : ℕ) : ℚ)*angleCap < piLower ∧
        2 ≤ shortDistance B fs i j ∧ shortDistance B fs i j ≤ 5
    · have herow : DiskCovering.N12.Lower.Energy.Metric.GapRow.mk (gapMask B i j) (shortDistance B fs i j) = row := by
        rw [ite_eq_left hpair,ite_eq_left hcap] at he
        exact Option.some.inj he
      subst row
      let i' : Fin B := ⟨i,hiB⟩
      let j' : Fin B := ⟨j,hjB⟩
      have hij : i' < j' := hpair.1
      have hdom := maskArc_bounds hB i' j' hij R.gap
        (fun k => ⟨(R.gap_pos k).le,R.gap_le k⟩)
      have hη : 0 ≤ maskArc i' j' R.gap ∧ maskArc i' j' R.gap ≤ Real.pi := by
        have hc : ((min (j-i) (B-(j-i)) : ℕ) : ℝ)*(angleCap : ℝ) < (piLower : ℝ) := by
          exact_mod_cast hcap.1
        exact ⟨hdom.1,hdom.2.trans (hc.trans piLower_lt_pi).le⟩
      have hcos : Real.cos (maskArc i' j' R.gap) =
          Real.cos (segmentSumR R.gap i j) := by
        rw [maskArc_formula hB i' j' hij R.gap R.gap_sum]
        split_ifs
        · rfl
        · rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
          ring
      obtain ⟨p,hp,hq,hedges⟩ := shortDistance_path R i' j' hcap.2
      have hpath := path_sqDist_le p r R.radius_nonneg (shortDistance B fs i j) hedges
      rw [hp,hq] at hpath
      have hchord : 2*(1-Real.cos (maskArc i' j' R.gap)) ≤
          (shortDistance B fs i j : ℝ)^2*r^2 := by
        rw [hcos]
        rw [← R.arcs i' j' hij.le]
        exact hpath
      have h := short_arc_lt_alpha_of_chord hcap.2 hr hη hchord
      simpa only [maskArc,maskCoefficient,DiskCovering.N12.Lower.Energy.Metric.GapRow.coeff,i',j'] using h.le
    · rw [ite_eq_left hpair,ite_eq_right hcap] at he
      contradiction
  · rw [ite_eq_right hpair] at he
    contradiction


end
end RealizedRows

/-- The literal checked catalog row excludes the same transported geometric
realization.  The two bindings connect it to its actual boundary and faces. -/
theorem realizationFarkas_excludes {B I : ℕ} {fs : List Face} {r : ℝ}
    (R : Realization B I fs r) (hB : 9 ≤ B ∧ B < 12)
    (hr : r^2 < (squaredThreshold : ℝ)) (c : FarkasInput)
    (hbound : c.boundary = B) (hrows : c.rows = rawRows B fs)
    (hc : c.check = true) : False := by
  cases c with
  | mk boundary rows numerators =>
      dsimp only at hbound hrows
      subst boundary
      subst rows
      apply FarkasInput.check_sound ⟨B,rawRows B fs,numerators⟩ hc R.gap
        (fun i => (R.gap_pos i).le) R.gap_sum
      intro i
      exact RealizedRows.rawRows_sound R hB hr _ (List.get_mem _ i)

theorem familyFarkas_excludes (f : Family) {fs : List Face} {r : ℝ}
    (R : Realization f.boundary f.interior fs r)
    (hr : r^2 < (squaredThreshold : ℝ)) (c : FarkasInput)
    (hbound : c.boundary = f.boundary) (hrows : c.rows = rawRows f.boundary fs)
    (hc : c.check = true) : False :=
  realizationFarkas_excludes R
    ⟨f.boundary_ge_nine,by cases f <;> decide⟩ hr c hbound hrows hc

end DiskCovering.N12.Lower.Energy.Metric
