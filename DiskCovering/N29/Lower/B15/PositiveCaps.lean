module

public import DiskCovering.Energy.SupportCapacity.PolygonRayCover
public import DiskCovering.Geometry.Radial.BoundaryTurn

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps
open Geometry.Basic (blend cross length vadd vsmul)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteCircularCaps Geometry.FiniteComplex.FiniteSectorPacking Geometry.Wheel.PolarChordDistance
open Energy.SupportCapacity.PolygonRayCover Geometry.CentralPatch.DiskRayCone Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped BigOperators Classical
noncomputable section

/-- Every direction has an upwards crossing in a positive-winding closed
list of lifts. This crossing gives both its actual short angular interval
and an actual point of its straight edge on that same ray. -/
theorem upcross_ray (z : ℕ → Point) (a : ℝ) (n : ℕ)
    (hz : ∀ k ≤ n,0 < length (z k))
    (start : z 0 = polarPoint (length (z 0)) a)
    (full : 2*Real.pi ≤ ∑ k ∈ Finset.range n,signedIncrement (z k) (z (k+1)))
    (short : ∀ k < n,signedIncrement (z k) (z (k+1)) < Real.pi) (t : ℝ) :
    ∃ i < n, ∃ j : ℤ,
      lift z a i < 2*Real.pi*(t+(j:ℝ)) ∧ 2*Real.pi*(t+(j:ℝ)) ≤ lift z a (i+1) ∧
      ∃ b ∈ Set.Icc (0:ℝ) 1, ∃ s : ℝ,0<s ∧
        blend b (z i) (z (i+1)) = vsmul s (boundaryPoint t) := by
  let p := 2*Real.pi
  have pp : 0<p := by dsimp [p]; positivity
  let j : ℤ := ⌊a/p-t⌋+1
  let u := t+(j:ℝ)
  have lo : a < p*u := by
    have H := Int.lt_floor_add_one (a/p-t)
    rw [mul_comm p u]
    apply (div_lt_iff₀ pp).mp
    dsimp [u,j]; push_cast; linarith
  have hi : p*u ≤ a+p := by
    have H := Int.floor_le (a/p-t)
    have H' : u≤a/p+1 := by dsimp [u,j]; push_cast; linarith
    calc p*u ≤ p*(a/p+1) := mul_le_mul_of_nonneg_left H' pp.le
         _ = a+p := by field_simp [pp.ne']
  have H0 : lift z a 0 < p*u := by simpa only [lift_zero] using lo
  have Hn : p*u ≤ lift z a n := by dsimp [lift]; change p ≤ _ at full; linarith
  obtain ⟨i,hiN,hL,hH⟩ := upcross _ _ _ H0 Hn
  have hs := lift_succ z a i
  have hp : 0 < signedIncrement (z i) (z (i+1)) := by linarith
  have rep := lift_rep z a n hz start
  have repL := rep i hiN.le
  have repR := rep (i+1) (by omega)
  have periodic : boundaryPoint u = boundaryPoint t := boundaryPoint_int_shift t j
  refine ⟨i,hiN,j,hL,hH,?_⟩
  by_cases hit : p*u=lift z a (i+1)
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,length (z (i+1)),hz _ (by omega),?_⟩
    have endEq : z (i+1)=vsmul (length (z (i+1))) (boundaryPoint t) := by
      rw [←periodic]
      change z (i+1) = polarPoint (length (z (i+1))) (p*u)
      rwa [hit]
    simpa [blend,vadd,vsmul] using endEq
  · have hang : Geometry.Basic.VectorAngle.angle (z i) (z (i+1))=signedIncrement (z i) (z (i+1)) := by
      rw [←abs_signedIncrement (hz _ hiN.le) (hz _ (by omega)),abs_of_pos hp]
    have cross := positive_cross_of_increment (hz _ hiN.le) (hz _ (by omega)) hp (short _ hiN)
    have cone := unit_mem_positiveCone cross repL
      (show p*u ∈ Set.Ioo (lift z a i) (lift z a i+Geometry.Basic.VectorAngle.angle (z i) (z (i+1))) from
        ⟨hL,by rw [hang,←hs]; exact lt_of_le_of_ne hH hit⟩)
    obtain ⟨b,s,hb,hs',eq⟩ := positiveCone_as_open_segment cone
    have ray : unit (p*u) = boundaryPoint t := by
      rw [←periodic]; simp [p,unit,polarPoint,boundaryPoint]
    rw [ray] at eq
    change boundaryPoint t = vsmul s (blend b (z i) (z (i+1))) at eq
    refine ⟨b,⟨hb.1.le,hb.2.le⟩,1/s,by positivity,?_⟩
    rw [eq]
    apply Prod.ext <;> dsimp [vsmul] <;> field_simp [hs'.ne']

/-- A repeated owner may be paid once with the angle of its physical
carrier, or separately by just the positive increments of its edges. -/
theorem grouped {O : Type*} [Fintype O] {n : ℕ}
    (z : ℕ → Point) (owner : Fin n → O) (c : O → Point) (R : O → ℝ)
    (hR : ∀ o,0≤R o) (hfar : ∀ o,R o < length (c o))
    (hz : ∀ k ≤ n,0 < length (z k))
    (full : 2*Real.pi ≤ ∑ k ∈ Finset.range n,signedIncrement (z k) (z (k+1)))
    (short : ∀ k < n,signedIncrement (z k) (z (k+1)) < Real.pi)
    (rods : ∀ i : Fin n,sqDist (z i.val) (c (owner i)) ≤ (R (owner i))^2 ∧
      sqDist (z (i.val+1)) (c (owner i)) ≤ (R (owner i))^2) :
    1 ≤ ∑ o,min (∑ i ∈ Finset.univ.filter (fun i => owner i=o),
      max (signedIncrement (z i.val) (z (i.val+1))) 0/(2*Real.pi)) (width (c o) (R o)) := by
  let p := 2*Real.pi
  have pp : 0<p := by dsimp [p]; positivity
  let edge := fun i : Fin n => max (signedIncrement (z i.val) (z (i.val+1))) 0/p
  let pay := fun o => ∑ i ∈ Finset.univ.filter (fun i => owner i=o),edge i
  let useEdge := fun o => pay o ≤ width (c o) (R o)
  obtain ⟨a,_,repr⟩ := exists_phase (hz 0 (by omega))
  let mid := fun i : Fin n => (lift z a i.val+lift z a (i.val+1))/(2*p)
  let center : O ⊕ Fin n → ℝ := Sum.elim (fun o => Geometry.CentralPatch.DiskRayCone.center (c o))
    (fun i => normalizeCenter (mid i))
  let wide : O ⊕ Fin n → ℝ := Sum.elim (fun o => if useEdge o then 0 else width (c o) (R o))
    (fun i => if useEdge (owner i) then edge i else 0)
  have W := Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (owners := O ⊕ Fin n) center wide (by
    intro j; cases j with
    | inl o => exact center_mem (c o)
    | inr i => exact normalizeCenter_mem _)
    (by
      intro j; cases j with
      | inl o => dsimp [wide]; split <;> first | exact width_mem (hR _) (hfar _) | exact ⟨le_rfl,zero_le_one⟩
      | inr i =>
        dsimp [wide]; split
        · refine ⟨div_nonneg (le_max_right _ _) pp.le,(div_le_one pp).mpr ?_⟩
          exact max_le ((short _ i.isLt).le.trans (by dsimp [p]; linarith [Real.pi_pos])) pp.le
        · exact ⟨le_rfl,zero_le_one⟩)
    (by
      intro t _
      obtain ⟨k,hk,j,hl,hh,b,hb,s,hs,he⟩ := upcross_ray z a n hz repr full short t
      let i : Fin n := ⟨k,hk⟩
      by_cases small : useEdge (owner i)
      · refine ⟨.inr i,?_⟩
        change PeriodicCap (normalizeCenter (mid i)) (if useEdge (owner i) then edge i else 0) t
        rw [ite_eq_left small,periodicCap_normalize_iff]
        refine ⟨-j,?_⟩
        have step := lift_succ z a k
        have pos : 0<signedIncrement (z k) (z (k+1)) := by linarith
        change |t-(lift z a k+lift z a (k+1))/(2*p)-((-j:ℤ):ℝ)|≤
          max (signedIncrement (z k) (z (k+1))) 0 /p/2
        rw [max_eq_left pos.le,abs_le,Int.cast_neg]
        change lift z a k<p*(t+(j:ℝ)) at hl
        change p*(t+(j:ℝ))≤lift z a (k+1) at hh
        constructor <;> field_simp [pp.ne'] <;> nlinarith
      · refine ⟨.inl (owner i),?_⟩
        change PeriodicCap (Geometry.CentralPatch.DiskRayCone.center (c (owner i)))
          (if useEdge (owner i) then 0 else width (c (owner i)) (R (owner i))) t
        rw [ite_eq_right small]
        apply ray_mem (hR _) (hfar _) hs
        rw [←he]
        exact blend_in_disk hb.1 hb.2 (rods i).1 (rods i).2)
  rw [Fintype.sum_sum_type] at W
  have fibers : (∑ i : Fin n, if useEdge (owner i) then edge i else 0) =
      ∑ o,if useEdge o then pay o else 0 := by
    calc
      _ = ∑ i : Fin n,∑ o : O,if owner i=o ∧ useEdge o then edge i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        classical
        by_cases h : useEdge (owner i) <;> simp [ite_and,h]
      _ = ∑ o : O,∑ i : Fin n,if owner i=o ∧ useEdge o then edge i else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro o _
        by_cases h : useEdge o <;> simp [h,pay,Finset.sum_filter]
  change 1 ≤ (∑ o,if useEdge o then 0 else width (c o) (R o))+
    (∑ i : Fin n,if useEdge (owner i) then edge i else 0) at W
  rw [fibers,←Finset.sum_add_distrib] at W
  apply W.trans_eq
  apply Finset.sum_congr rfl
  intro o _
  change (if useEdge o then 0 else width (c o) (R o))+(if useEdge o then pay o else 0)=min (pay o) _
  by_cases H : useEdge o
  · simp [H,min_eq_left (show pay o≤_ from H)]
  · simp [H,min_eq_right (le_of_not_ge H)]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps
