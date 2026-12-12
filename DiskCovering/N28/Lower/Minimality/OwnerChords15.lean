module

public import DiskCovering.N28.Lower.Minimality.PairTurns
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerChords15
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.Radial (sqDist_swap)
open Classification.OwnerJensen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryCenterWinding Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

def chain {n : Nat} (a b : Fin n) := Finset.univ.filter (fun k => a ≤ k ∧ k < b)
def pref {k : Nat} (g : Fin k → ℝ) (n : Nat) := ∑ j, if j.val < n then g j else 0

theorem step {n : Nat} (g : Fin n → ℝ) (i : Fin n) : pref g (i.val + 1) = pref g i.val + g i := by
  have entry (j : Fin n) : (if j.val < i.val + 1 then g j else 0) =
      (if j.val < i.val then g j else 0) + (if j = i then g j else 0) := by
    by_cases h : j = i
    · simp [h]
    · have hn : j.val ≠ i.val := fun hh => h (Fin.ext hh)
      have ht : (j.val < i.val + 1) ↔ j.val < i.val := by omega
      simp only [ht, ite_eq_right h, add_zero]
  unfold pref
  simp_rw [entry]
  simp [Finset.sum_add_distrib]

theorem interval_sum {n : Nat} (g : Fin n → ℝ) (a b : Fin n) (hab : a ≤ b) :
    pref g b.val-pref g a.val=∑ j ∈ chain a b, g j := by
  simp only [chain,Finset.sum_filter]
  unfold pref
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all <;> omega

private theorem size2 : ∀ a b : Fin 15, a.val+2 ≤ b.val → b.val ≤ a.val+13 →
    1 < (chain a b).card ∧ 1 < (chain a b)ᶜ.card := by decide +kernel

/-- The lifted actual boundary phases, for any positive number of owner labels. -/
theorem far_of_separated_chains {n k : Nat} {c : Fin n → Point} (C : BoundaryCycle c)
    (hc : NormalizedCover c upperRadius) (hB : C.count=k+1) (a b : Fin (k+1)) (hab : a≤b)
    (hlo : 12/125 < ∑ j ∈ chain a b,edgeTurn C (finCongr hB.symm j))
    (hhi : 12/125 < ∑ j ∈ (chain a b)ᶜ,edgeTurn C (finCongr hB.symm j)) :
    4*upperRadius^2 < sqDist (c (C.owner (finCongr hB.symm a))) (c (C.owner (finCongr hB.symm b))) := by
  let e := finCongr hB.symm
  let g := fun i : Fin (k+1) => edgeTurn C (e i)
  let p := fun i : Fin (k+1) => c (C.owner (e i))
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hpos (i) : 0 < length (p i) := (owner_bounds C hc hu hh (e i)).1
  obtain ⟨t,_,h0⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (hpos 0)
  let angle := fun i : Fin (k+1) => t + (2*Real.pi)*pref g i.val
  have hphase (i : Fin (k+1)) : p i=polarPoint (length (p i)) (angle i) := by
    induction i using Fin.induction with
    | zero => simpa [angle,pref] using h0
    | succ k ih =>
      have he : e k.succ=C.next (e k.castSucc) := by
        apply Fin.ext
        rw [C.next_val_of_lt _ (by change k.val+1<C.count; omega)]
        rfl
      have hed := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p k.succ) (hpos k.castSucc) ih
      have hturn : Geometry.Basic.SignedAngle.value (p k.castSucc) (p k.succ) = 2*Real.pi*g k.castSucc := by
        change Geometry.Basic.SignedAngle.value (c (C.owner (e k.castSucc))) (c (C.owner (e k.succ))) = _
        rw [he]
        dsimp [g,edgeTurn,Geometry.Basic.SignedAngle.turn]
        field_simp [Real.pi_ne_zero]
      rw [hturn] at hed
      calc
        p k.succ = polarPoint (length (p k.succ)) (angle k.castSucc+2*Real.pi*g k.castSucc) := hed
        _ = _ := by
          congr 1
          change _ = t + 2*Real.pi*pref g (k.castSucc.val+1)
          rw [step]; dsimp [angle]; ring
  let S := chain a b
  have H := hlo
  have J := hhi
  have hw : (∑ j ∈ S, g j)+(∑ j ∈ Sᶜ,g j)=1 :=
    (Finset.sum_add_sum_compl S g).trans ((e.sum_comp (edgeTurn C)).trans (boundary_centers_turn_one C hc hh))
  let η := angle b-angle a
  have hd : η=(2*Real.pi)*(∑ j ∈ S,g j) := by
    rw [←interval_sum g a b hab]
    dsimp [η,angle]; ring
  have hangle : 3/5 ≤ η ∧ η ≤ 2*Real.pi-3/5 := by
    rw [hd]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left H.le (by positivity : 0 ≤ 2*Real.pi),Real.pi_gt_d2]
    · nlinarith only [mul_le_mul_of_nonneg_left (show (∑ j ∈ S,g j) ≤ 1-12/125 by linarith)
        (by positivity : 0 ≤ 2*Real.pi),Real.pi_gt_d2]
  have hsum (i) := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hc.covering (C.owner_boundary (e i))
  have hsine := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 3/10)
  apply sqDist_gt_of_radial_sum (hphase a) (hphase b) (eta:=η) rfl hu.le
    (by norm_num [upperRadius,upperRadiusQ] : 0 ≤ 1-upperRadius)
    (by simpa only [two_mul] using add_le_add (hsum a) (hsum b))
    (by norm_num) (by linarith [Real.pi_gt_three]) hangle
  norm_num [upperRadius,upperRadiusQ] at hsine ⊢
  linarith only [hsine]

def port {c : Fin 27 → Point} {C : BoundaryCycle c} (h15 : C.count=15) :
    Fin 15 ≃ Fin C.count := finCongr h15.symm

/-- Nonadjacent owners are more than two nominal radii apart, using only
the original normalized cover and its own oriented boundary. -/
theorem far {c : Fin 27 → Point} (C : BoundaryCycle c) (hc : NormalizedCover c upperRadius)
    (h15 : C.count=15) (a b : Fin 15) (hab : a.val+2 ≤ b.val) (hba : b.val ≤ a.val+13) :
    4*upperRadius^2 < sqDist (c (C.owner (port h15 a))) (c (C.owner (port h15 b))) := by
  let e := port h15
  let g := fun i : Fin 15 => edgeTurn C (e i)
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have minsum (s : Finset (Fin 15)) (hs : 1<s.card) : 12/125 < ∑ j ∈ s,g j := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    have H := DiskCovering.N28.Lower.Minimality.PairTurns.pair_lower C hc h15 (e x) (e y) (e.injective.ne hxy)
    have subset : ({x,y} : Finset (Fin 15)) ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have leq := Finset.sum_le_sum_of_subset_of_nonneg subset
      (fun k _ _ => show 0 ≤ g k from (Classification.OwnerPositive.turn_pos C hc hh (e k)).le)
    exact H.trans_le (by simpa [g,hxy] using leq)
  obtain ⟨hn,hc'⟩ := size2 a b hab hba
  exact far_of_separated_chains (k:=14) C hc h15 a b (by omega)
    (minsum _ hn) (minsum _ hc')

/-- No original Voronoi triangle contains two separated, nonconsecutive owner labels. -/
def NoChord {c : Fin 27 → Point} (C : BoundaryCycle c) (h15 : C.count=15) : Prop :=
  ∀ (a b : Fin 15), a.val+2 ≤ b.val → b.val ≤ a.val+13 → ∀ F : VoronoiFace c,
    ¬ (C.owner (port h15 a) ∈ F.val ∧ C.owner (port h15 b) ∈ F.val)

theorem chordless {c : Fin 27 → Point} (C : BoundaryCycle c) (hc : NormalizedCover c upperRadius)
    (h15 : C.count=15) : NoChord C h15 := by
  intro a b hab hba F hp
  have leg {i : Fin 27} (hi : i ∈ F.val) : sqDist (c i) F.witness ≤ upperRadius^2 := by
    rw [sqDist_swap]
    exact cell_distance_le hc.covering (F.witness_mem hc.no_three_collinear _ hi)
  exact (not_lt_of_ge (Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (leg hp.1) (leg hp.2))) (far C hc h15 a b hab hba)

private theorem separated_or_next : ∀ a b : Fin 15, a ≠ b →
    (b = a+1 ∨ a = b+1) ∨ (a.val+2 ≤ b.val ∧ b.val ≤ a.val+13) ∨
      (b.val+2 ≤ a.val ∧ a.val ≤ b.val+13) := by decide +kernel

theorem consecutive {c : Fin 27 → Point} {C : BoundaryCycle c} {h15 : C.count = 15}
    (h : NoChord C h15) {a b : Fin C.count} (hne : a ≠ b) (f : VoronoiFace c)
    (ha : C.owner a ∈ f.val) (hb : C.owner b ∈ f.val) : b = C.next a ∨ a = C.next b := by
  let e := port (C := C) h15
  let i := e.symm a
  let j := e.symm b
  have aeq : e i = a := e.apply_symm_apply a
  have beq : e j = b := e.apply_symm_apply b
  have he (k : Fin 15) : e (k+1) = C.next (e k) := by
    apply Fin.ext
    change (k.val+1)%15 = (k.val+1)%C.count
    rw [h15]
  have hne' : i ≠ j := fun hh => hne (aeq.symm.trans ((congrArg e hh).trans beq))
  rcases separated_or_next i j hne' with (hh | hh) | ⟨hl, hh⟩ | ⟨hl, hh⟩
  · exact Or.inl (beq.symm.trans ((congrArg e hh).trans ((he i).trans (congrArg C.next aeq))))
  · exact Or.inr (aeq.symm.trans ((congrArg e hh).trans ((he j).trans (congrArg C.next beq))))
  · exact (h i j hl hh f ⟨aeq.symm ▸ ha, beq.symm ▸ hb⟩).elim
  · exact (h j i hl hh f ⟨beq.symm ▸ hb, aeq.symm ▸ ha⟩).elim

private theorem cyclic_triangle_free : ∀ a b c : Fin 15,
    (b=a+1 ∨ a=b+1) → (c=a+1 ∨ a=c+1) → (c=b+1 ∨ b=c+1) → False := by decide +kernel

/-- Three actual boundary owners cannot be the vertices of one original
face in the 27-site fifteen-owner layer. -/
theorem no_owner_face {c : Fin 27 → Point} {C : BoundaryCycle c} {h15 : C.count = 15}
    (h : NoChord C h15) (f : VoronoiFace c) (hf : f.val ⊆ unitBoundaryCells c) : False := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,hface⟩ := Finset.card_eq_three.mp f.card
  have mx : x ∈ f.val := by rw [hface]; simp
  have my : y ∈ f.val := by rw [hface]; simp
  have mz : z ∈ f.val := by rw [hface]; simp
  obtain ⟨a, ha⟩ := (C.owner_range x).mp (hf mx)
  obtain ⟨b, hb⟩ := (C.owner_range y).mp (hf my)
  obtain ⟨d, hd⟩ := (C.owner_range z).mp (hf mz)
  let e := port (C := C) h15
  have he (k : Fin C.count) : e.symm (C.next k) = e.symm k + 1 := by
    apply Fin.ext
    change (k.val+1)%C.count = (k.val+1)%15
    exact congrArg (fun n => (k.val+1)%n) h15
  have near {u v : Fin C.count} (hv : v = C.next u ∨ u = C.next v) :
      e.symm v = e.symm u + 1 ∨ e.symm u = e.symm v + 1 := by
    rcases hv with h | h
    · rw [h]; exact Or.inl (he _)
    · rw [h]; exact Or.inr (he _)
  have H₁ := consecutive h (a := a) (b := b) (by intro q; exact hxy (ha.symm.trans ((congrArg C.owner q).trans hb)))
    f (ha.symm ▸ mx) (hb.symm ▸ my)
  have H₂ := consecutive h (a := a) (b := d) (by intro q; exact hxz (ha.symm.trans ((congrArg C.owner q).trans hd)))
    f (ha.symm ▸ mx) (hd.symm ▸ mz)
  have H₃ := consecutive h (a := b) (b := d) (by intro q; exact hyz (hb.symm.trans ((congrArg C.owner q).trans hd)))
    f (hb.symm ▸ my) (hd.symm ▸ mz)
  exact cyclic_triangle_free _ _ _ (near H₁) (near H₂) (near H₃)

end
end DiskCovering.N28.Lower.Minimality.OwnerChords15
