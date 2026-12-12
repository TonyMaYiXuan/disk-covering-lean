module

public import DiskCovering.N15.Lower.Residual.ForceCertificate

@[expose] public section

namespace DiskCovering.N15.Lower.Residual.Forest
open Geometry.Basic (dot dot_le_length_mul length length_nonneg vsub)
open scoped BigOperators

def rodDivergence (rods : List RodForce) (v : ℕ) : IntPoint :=
  (ForceCertificate.mk 11 rods []).div v

theorem rodDivergence_cons_dot (e : RodForce) (rods : List RodForce)
    (i : ℕ) (p : Point) :
    dot (rodDivergence (e::rods) i).real p =
      (if e.source = i then dot e.force.real p else 0) -
      (if e.target = i then dot e.force.real p else 0) +
      dot (rodDivergence rods i).real p := by
  dsimp [rodDivergence, ForceCertificate.div, IntPoint.real, dot]
  simp only [List.map_cons, List.sum_cons]
  split_ifs <;> push_cast <;> ring

/-- Connect the literal integer forces to work on the actual auxiliary graph.
Every endpoint is checked to lie among the 43 model vertices. -/
theorem integer_force_work_identity (rods : List RodForce) (z : ℕ → Point)
    (hendpoints : ∀ e ∈ rods, e.source < 43 ∧ e.target < 43) :
    (∑ i ∈ Finset.range 43, dot (rodDivergence rods i).real (z i)) =
      (rods.map (fun e => dot e.force.real (vsub (z e.source) (z e.target)))).sum := by
  induction rods with
  | nil => simp [rodDivergence, ForceCertificate.div, IntPoint.real, dot]
  | cons e rods ih =>
    have he := hendpoints e (by simp)
    have ht : ∀ a ∈ rods, a.source < 43 ∧ a.target < 43 :=
      fun a ha => hendpoints a (by simp [ha])
    simp_rw [rodDivergence_cons_dot, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs : (∑ i ∈ Finset.range 43,
        if e.source = i then dot e.force.real (z i) else 0) =
        dot e.force.real (z e.source) := by simp [he.1]
    have hd : (∑ i ∈ Finset.range 43,
        if e.target = i then dot e.force.real (z i) else 0) =
        dot e.force.real (z e.target) := by simp [he.2]
    rw [hs, hd, ih ht]
    simp only [List.map_cons, List.sum_cons]
    dsimp [dot, vsub]
    ring

theorem integer_force_work_upper (rods : List RodForce) (z : ℕ → Point) {r : ℝ}
    (hr : 0 ≤ r)
    (hnorm : ∀ e ∈ rods, e.force.sq ≤ (e.normBound : ℤ)^2)
    (hrods : ∀ e ∈ rods, length (vsub (z e.source) (z e.target)) ≤ r) :
    (rods.map (fun e => dot e.force.real (vsub (z e.source) (z e.target)))).sum ≤
      r * ((rods.map (·.normBound)).sum : ℝ) := by
  induction rods with
  | nil => simp
  | cons e rods ih =>
    have hn := intPoint_length_le e.force e.normBound (hnorm e (by simp))
    have hb := hrods e (by simp)
    have he : dot e.force.real (vsub (z e.source) (z e.target)) ≤ r*e.normBound := by
      calc
        _ ≤ length e.force.real * length (vsub (z e.source) (z e.target)) :=
          dot_le_length_mul _ _
        _ ≤ length e.force.real * r :=
          mul_le_mul_of_nonneg_left hb (length_nonneg _)
        _ ≤ (e.normBound : ℝ) * r := mul_le_mul_of_nonneg_right hn hr
        _ = r * e.normBound := mul_comm _ _
    have ht := ih (fun a ha => hnorm a (by simp [ha]))
      (fun a ha => hrods a (by simp [ha]))
    simpa only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add] using add_le_add he ht

theorem norm_sum_cast (rods : List RodForce) :
    ((((rods.map (·.normBound)).sum) : ℕ) : ℝ) =
      (rods.map (fun e => (e.normBound : ℝ))).sum := by
  induction rods with
  | nil => simp
  | cons e rods ih => simpa using congrArg (fun x : ℝ => (e.normBound : ℝ) + x) ih

theorem ForceCertificate.real_work_upper (c : ForceCertificate) (h : c.Valid)
    (z : ℕ → Point) {r : ℝ} (hr : 0 ≤ r)
    (hrods : ∀ e ∈ c.rods, length (vsub (z e.source) (z e.target)) ≤ r) :
    (∑ i ∈ Finset.range 43, dot (c.div i).real (z i)) ≤ r * (c.totalNorm : ℝ) := by
  obtain ⟨_, _, _, _, he, _, _, _, _⟩ := h
  have hid' := integer_force_work_identity c.rods z
    (fun e he' => ⟨(he e he').1, (he e he').2.1⟩)
  rw [show (∑ i ∈ Finset.range 43, dot (c.div i).real (z i)) =
    (c.rods.map (fun e => dot e.force.real (vsub (z e.source) (z e.target)))).sum
      from hid']
  change _ ≤ r * ((((c.rods.map (·.normBound)).sum) : ℕ) : ℝ)
  rw [norm_sum_cast]
  exact integer_force_work_upper c.rods z hr (fun e he' => (he e he').2.2) hrods

theorem int_list_sum_cast (l : List ℤ) : ((l.sum : ℤ) : ℝ) =
    (l.map (fun x : ℤ => (x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem zipIdx_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ → ℝ) :
    (l.zipIdx.map (fun p => f p.1 p.2)).sum =
      ∑ i : Fin l.length, f (l.get i) i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.get_eq_getElem]

theorem ForceCertificate.lowerNumerator_real (c : ForceCertificate) :
    (c.lowerNumerator : ℝ) = (c.div 0).x * (10^18 : ℝ) +
      ∑ i : Fin c.caps.length,
        (((c.caps.get i).lam : ℝ) * ((c.caps.get i).offset : ℝ) -
          ((c.caps.get i).residualBound : ℝ)*1000) := by
  unfold ForceCertificate.lowerNumerator
  rw [Int.cast_add, Int.cast_mul, int_list_sum_cast]
  simp only [List.map_map, Function.comp_def]
  rw [zipIdx_sum_eq_fin_sum c.caps
    (fun a _ => (((a.lam : ℤ)*a.offset-(a.residualBound : ℤ)*1000 : ℤ) : ℝ))]
  push_cast
  norm_num

theorem ForceCertificate.work_decomposition (c : ForceCertificate) (h : c.Valid)
    (z : ℕ → Point) :
    (∑ i ∈ Finset.range 43, dot (c.div i).real (z i)) =
      dot (c.div 0).real (z 0) +
        ∑ i : Fin c.caps.length, dot (c.div (i.val+1)).real (z (i.val+1)) := by
  obtain ⟨_, hb, _, hc, _, hf, _, _, _⟩ := h
  let g i := dot (c.div i).real (z i)
  have hsize : c.caps.length+1 ≤ 43 := by omega
  have hz : ∑ i ∈ Finset.range (43-(c.caps.length+1)), g (c.caps.length+1+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hin : c.caps.length+1+i < 43 := by
      have := Finset.mem_range.mp hi
      omega
    have hh := hf (c.caps.length+1+i) (List.mem_range.mpr hin) (by omega)
    simp [g, hh, IntPoint.real, dot]
  have hdecomp := Finset.sum_range_add g (c.caps.length+1) (43-(c.caps.length+1))
  rw [Nat.add_sub_of_le hsize, hz, add_zero] at hdecomp
  change (∑ i ∈ Finset.range 43, g i) = g 0 + ∑ i : Fin c.caps.length, g (i.val+1)
  rw [hdecomp, Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun i => g (i+1)) c.caps.length]
  exact add_comm _ _

theorem ForceCertificate.real_work_lower (c : ForceCertificate) (h : c.Valid)
    (z : ℕ → Point) (hbase : z 0 = (1,0))
    (hunit : ∀ i : Fin c.caps.length, length (z (i.val+1)) = 1)
    (hcap : ∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤ 1000 * dot (c.caps.get i).normal.real (z (i.val+1))) :
    (c.lowerNumerator : ℝ) ≤
      (10^18 : ℝ) * ∑ i ∈ Finset.range 43, dot (c.div i).real (z i) := by
  have hd := c.work_decomposition h z
  obtain ⟨_, _, _, _, _, _, hn, _, _⟩ := h
  rw [c.lowerNumerator_real, hd]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cap_integer_lower c i.val (c.caps.get i) (z (i.val+1))
      (hunit i) (hcap i) (hn i))
  have hzero : dot (c.div 0).real (z 0) = ((c.div 0).x : ℝ) := by
    simp [hbase, dot, IntPoint.real]
  rw [hzero, mul_add, Finset.mul_sum]
  simpa only [mul_comm] using
    add_le_add (le_refl (((c.div 0).x : ℝ) * (10^18 : ℝ))) hs

/-- Soundness of the actual integer force certificate. Once the cap halfplanes
are shown to contain their whole arcs, this excludes every planar realization
in the box. There is no assumption that free centers are near the candidate. -/
theorem ForceCertificate.excludes (c : ForceCertificate) (h : c.Valid)
    (z : ℕ → Point) (hbase : z 0 = (1,0))
    (hunit : ∀ i : Fin c.caps.length, length (z (i.val+1)) = 1)
    (hcap : ∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤ 1000 * dot (c.caps.get i).normal.real (z (i.val+1)))
    (hrods : ∀ e ∈ c.rods, length (vsub (z e.source) (z e.target)) ≤
      (318142930859264 : ℝ)/10^15) : False := by
  have hl := c.real_work_lower h z hbase hunit hcap
  have hu := c.real_work_upper h z (by norm_num) hrods
  obtain ⟨_, _, _, _, _, _, _, _, hm⟩ := h
  have hm' : (0 : ℝ) < (c.margin : ℝ) := by exact_mod_cast hm
  unfold ForceCertificate.margin at hm'
  push_cast at hm'
  have hgap : (318142930859264 : ℝ) * (c.totalNorm : ℝ) * 1000 <
      (c.lowerNumerator : ℝ) := by linarith
  have hscaled : (c.lowerNumerator : ℝ) ≤
      (318142930859264 : ℝ) * (c.totalNorm : ℝ) * 1000 := by
    calc
      _ ≤ (10^18 : ℝ) * ∑ i ∈ Finset.range 43, dot (c.div i).real (z i) := hl
      _ ≤ (10^18 : ℝ) * ((318142930859264 : ℝ)/10^15 * (c.totalNorm : ℝ)) :=
        mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = _ := by ring
  exact (not_lt_of_ge hscaled) hgap

end DiskCovering.N15.Lower.Residual.Forest
