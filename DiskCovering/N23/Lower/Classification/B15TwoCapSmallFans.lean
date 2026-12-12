module

public import DiskCovering.N23.Lower.Classification.B15SevenWheelRemaining
public import DiskCovering.N23.Lower.Classification.B15FourFansCaps

@[expose] public section

/-! The actual two-cap, degree-seven residue has no four-edge fan.
An existing five-owner cluster theorem forces the starts of two short
ears meeting such a fan to have cyclic span six. Their original windows
would then be disjoint, contradicting the new complete-wheel cap price.
Only an existing small cyclic-label lemma is reused; there is no new
fan-word catalogue. Two different unit cap bases and the exact fan sum
then leave three possible frequency triples, without fixing a cyclic
placement or asserting that any remaining placement is realizable.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem short_window_subset_four (a : Fin D.B) :
    window a ⊆ DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 := by
  rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq]
  intro o ho
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp ho
  exact Finset.mem_image.mpr ⟨⟨k.val,by have h:=k.isLt;omega⟩,
    Finset.mem_univ _,hk⟩

/-- The cyclic span conclusion is fed back into the actual cap budget.
No assumption that a four-fan is adjacent to a chosen cap base is used. -/
theorem b15_seven_wheel_two_short_caps_fan_le_three
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts)
    (hab : a≠b) (i : Fin D.centralBoundary.size) : D.fanLength i≤3 := by
  let hq := (D.fifteen_owner_central_counts hB).2.2
  have hle := D.fanLength_bound hq i
  rw [hB] at hle
  by_contra hn
  have hi : D.fanLength i=4 := by omega
  have hspan := D.four_fan_two_ear_span hB hq i hi ha hb hab
  have hfour := DiskCovering.N23.Lower.Classification.B15FourFansCaps.long_disjoint_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b 0
    (by simpa only [DiskCovering.N23.Lower.Classification.B15FourFansCaps.longShortStart,ite_true] using hspan)
  have hdis : Disjoint (window a) (window b) := by
    apply Finset.disjoint_left.mpr
    intro o hoa hob
    exact Finset.disjoint_left.mp hfour (D.short_window_subset_four a hoa) hob
  exact D.b15_positive_caps_seven_wheel_short_caps_not_disjoint hB hc hd ha hb hdis

private theorem two_cap_short_count (hB : D.B=15)
    (hc : D.capCount=2) (hd : D.rootDegree=7) : D.shortEarStarts.card=2 := by
  have hl := D.b15_seven_wheel_no_long hB hd
  have h := D.b15_cap_count_eq hB
  rw [hc,hl,Nat.add_zero] at h
  exact h.symm

theorem b15_two_cap_seven_wheel_fan_le_three
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (i : Fin D.centralBoundary.size) : D.fanLength i≤3 := by
  let e : Fin 2 ↪o Fin D.B := D.shortEarStarts.orderEmbOfFin
    (D.two_cap_short_count hB hc hd)
  have he (j : Fin 2) : e j∈D.shortEarStarts :=
    D.shortEarStarts.orderEmbOfFin_mem (D.two_cap_short_count hB hc hd) j
  exact D.b15_seven_wheel_two_short_caps_fan_le_three hB (by omega) hd
    (he 0) (he 1) (e.injective.ne (by decide)) i

/-- Distinct actual short caps cannot use the same one-edge fan: that
would give two common owners, whereas true short-ear faces share at
most one original owner. -/
theorem b15_two_cap_seven_wheel_two_unit_fans
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7) :
    2≤((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card := by
  let hq := (D.fifteen_owner_central_counts hB).2.2
  let e : Fin 2 ↪o Fin D.B := D.shortEarStarts.orderEmbOfFin
    (D.two_cap_short_count hB hc hd)
  have he (j : Fin 2) : e j∈D.shortEarStarts :=
    D.shortEarStarts.orderEmbOfFin_mem (D.two_cap_short_count hB hc hd) j
  have hne : e 0≠e 1 := e.injective.ne (by decide)
  obtain ⟨i,k,hi,hki⟩ := D.b15_positive_caps_seven_wheel_short_cap_unit_fan
    hB (by omega) hd (he 0)
  obtain ⟨j,l,hj,hlj⟩ := D.b15_positive_caps_seven_wheel_short_cap_unit_fan
    hB (by omega) hd (he 1)
  have hij : i≠j := by
    intro h
    subst j
    have hkl : k=l := by
      apply Fin.ext
      have hk:=k.isLt
      have hl:=l.isLt
      omega
    subst l
    have hp : ({e 0,advance (e 0) 2} : Finset (Fin D.B))=
        {e 1,advance (e 1) 2} := hki.trans hlj.symm
    have hsub : ({e 0,advance (e 0) 2} : Finset (Fin D.B))⊆
        window (e 0)∩window (e 1) := by
      intro o ho
      apply Finset.mem_inter.mpr
      constructor
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
      · rw [hp] at ho
        simp only [Finset.mem_insert,Finset.mem_singleton] at ho
        rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
    have hpair : ({e 0,advance (e 0) 2} : Finset (Fin D.B)).card=2 := by
      have hn := (DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
        ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB (e 0)).1
      simp [hn]
    have hlo := Finset.card_le_card hsub
    have hhi := D.short_ear_inter_le_one hB (he 0) (he 1) hne
    omega
  have hsub : ({i,j} : Finset (Fin D.centralBoundary.size))⊆
      (Finset.univ.filter (fun t=>D.fanLength t=1)) := by
    intro t ht
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using ht :
        t=i ∨ t=j) with rfl | rfl <;> simp [hi,hj]
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_pair hij] using hcard

/-- Frequencies, not placements: all seven original fans remain in the
model and each length is still attached to its actual shallow vertex. -/
theorem b15_two_cap_seven_wheel_fan_frequencies
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7) :
    let n₁ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card
    let n₂ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=2)).card
    let n₃ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card
    (n₁=2 ∧ n₂=4 ∧ n₃=1) ∨
      (n₁=3 ∧ n₂=2 ∧ n₃=2) ∨
      (n₁=4 ∧ n₂=0 ∧ n₃=3) := by
  dsimp only
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum := D.b15_two_caps_fan_sum hB hc (D.fifteen_owner_central_counts hB).2.2
  have hpos (i : Fin D.centralBoundary.size) : 0<D.fanLength i :=
    D.b15_positive_caps_seven_wheel_fans_positive hB (by omega) hd i
  have hle (i : Fin D.centralBoundary.size) : D.fanLength i≤3 :=
    D.b15_two_cap_seven_wheel_fan_le_three hB hc hd i
  have hpart (i : Fin D.centralBoundary.size) :
      (if D.fanLength i=1 then 1 else 0)+(if D.fanLength i=2 then 1 else 0)+
        (if D.fanLength i=3 then 1 else 0)=1 := by
    have hp:=hpos i
    have hb:=hle i
    split_ifs <;> omega
  have hvalue (i : Fin D.centralBoundary.size) :
      (if D.fanLength i=1 then 1 else 0)+2*(if D.fanLength i=2 then 1 else 0)+
        3*(if D.fanLength i=3 then 1 else 0)=D.fanLength i := by
    have hp:=hpos i
    have hb:=hle i
    split_ifs <;> omega
  have hrefl : Finset.univ = (Finset.univ : Finset (Fin D.centralBoundary.size)) := rfl
  have hp := Finset.sum_congr hrefl (fun i _ => hpart i)
  have hv := Finset.sum_congr hrefl (fun i _ => hvalue i)
  have indicator_sum (k : ℕ) :
      (∑ i : Fin D.centralBoundary.size, if D.fanLength i = k then 1 else 0) =
        ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
          (fun i => D.fanLength i = k)).card := by simp
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, indicator_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, hsize] at hp hv
  rw [hsum] at hv
  have htwo := D.b15_two_cap_seven_wheel_two_unit_fans hB hc hd
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
