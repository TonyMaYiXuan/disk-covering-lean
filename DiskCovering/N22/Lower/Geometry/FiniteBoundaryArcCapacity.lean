module

public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-! A finite family of genuine disjoint boundary arcs in one actual disk.
Each arc is moved by its own polar lift of the same center.  Equality of
the physical center makes these translations compatible on the circle,
so the finite interval packing theorem applies to the original arc lengths. -/

namespace DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryArcCapacity
open scoped BigOperators
noncomputable section

private theorem unit_eq_of_polar {p : Point} {R a b : ℝ}
    (hR : R≠0) (ha : p=polarPoint R a) (hb : p=polarPoint R b) :
    unitPoint a=unitPoint b := by
  have h := ha.symm.trans hb
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change R*Real.cos a=R*Real.cos b at hx
  change R*Real.sin a=R*Real.sin b at hy
  have hx' := mul_left_cancel₀ hR hx
  have hy' := mul_left_cancel₀ hR hy
  apply Prod.ext
  · simpa [unitPoint,polarPoint] using hx'
  · simpa [unitPoint,polarPoint] using hy'

private theorem unit_add_eq {a b : ℝ} (h : unitPoint a=unitPoint b) (x : ℝ) :
    unitPoint (x+a)=unitPoint (x+b) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [unitPoint,polarPoint,one_mul] at hx hy
  apply Prod.ext <;>
    simp [unitPoint,polarPoint,Real.cos_add,Real.sin_add,hx,hy]

theorem arc_lengths_le_of_endpoint_window {ι : Type*}
    (S : Finset ι) (lo hi phi : ι → ℝ) {p : Point} {β : ℝ}
    (hp : 0<length p) (hβ : 0≤β)
    (horder : ∀ i∈S,lo i≤hi i)
    (hrep : ∀ i∈S,p=polarPoint (length p) (phi i))
    (hwindow : ∀ i∈S,-β≤lo i-phi i ∧ hi i-phi i≤β)
    (hdisjoint : ∀ i∈S,∀ j∈S,i≠j → CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ S, (hi i-lo i))≤2*β := by
  let l : ι → ℝ := fun i => lo i-phi i
  let h : ι → ℝ := fun i => hi i-phi i
  have hpacked := DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking.sum_lengths_le S l h
    (show -β≤β by linarith)
    (fun i hiS => ⟨(hwindow i hiS).1,by dsimp [l,h]; linarith [horder i hiS],
      (hwindow i hiS).2⟩) (by
      intro i hiS j hjS hij x hix hjx
      have hpEq := unit_add_eq (unit_eq_of_polar hp.ne' (hrep i hiS) (hrep j hjS)) x
      apply hdisjoint i hiS j hjS hij (x+phi i) ?_ (x+phi j) ?_ hpEq
      · rcases hix with ⟨hx0,hx1⟩
        constructor <;> dsimp [l,h] at hx0 hx1 <;> linarith
      · rcases hjx with ⟨hx0,hx1⟩
        constructor <;> dsimp [l,h] at hx0 hx1 <;> linarith)
  have heq : (∑ i ∈ S, (h i-l i))=∑ i ∈ S, (hi i-lo i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [l,h]
    ring
  rw [heq] at hpacked
  linarith

theorem finite_arc_lengths_le {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    {p : Point} {r : ℝ} (hp : 0<length p) (hr0 : 0≤r) (hrhalf : r<1/2)
    (horder : ∀ i∈S,lo i≤hi i) (hshort : ∀ i∈S,hi i-lo i≤Real.pi/3)
    (hlo : ∀ i∈S,sqDist p (unitPoint (lo i))≤4*r^2)
    (hhi : ∀ i∈S,sqDist p (unitPoint (hi i))≤4*r^2)
    (hdisjoint : ∀ i∈S,∀ j∈S,i≠j → CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ S, (hi i-lo i))≤2*Real.arcsin (2*r) := by
  apply arc_lengths_le_of_endpoint_window S lo hi (fun i => angleLift p (lo i)) hp
    (by
      have hnonneg : 0 ≤ 2*r := by linarith
      simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hnonneg) horder
  · intro i hiS
    exact angleLift_represents (projection_pos_of_close hr0 hrhalf (hlo i hiS))
  · intro i hiS
    exact endpoint_cap_same_lift hr0 hrhalf (horder i hiS) (hshort i hiS) (hlo i hiS) (hhi i hiS)
  · exact hdisjoint

theorem abs_le_of_cos_bound {a β : ℝ}
    (ha : |a|≤Real.pi) (hβ0 : 0≤β) (hβπ : β≤Real.pi)
    (hc : Real.cos β≤Real.cos a) : |a|≤β := by
  have hcos : Real.cos |a|=Real.cos a := by
    by_cases h : 0≤a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]
  have hh := Real.arccos_le_arccos hc
  rw [← hcos,Real.arccos_cos (abs_nonneg _) ha,Real.arccos_cos hβ0 hβπ] at hh
  exact hh

/-- A sharper cosine estimate may replace the disk's universal angular
cap while retaining the same compatible lifts and the same disjoint arcs. -/
theorem finite_arc_lengths_le_of_cos {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    {p : Point} {r β : ℝ} (hp : 0<length p) (hr0 : 0≤r) (hrhalf : r<1/2)
    (hβ0 : 0≤β) (hβπ : β≤Real.pi)
    (horder : ∀ i∈S,lo i≤hi i) (hshort : ∀ i∈S,hi i-lo i≤Real.pi/3)
    (hlo : ∀ i∈S,sqDist p (unitPoint (lo i))≤4*r^2)
    (hhi : ∀ i∈S,sqDist p (unitPoint (hi i))≤4*r^2)
    (hcoslo : ∀ i∈S,Real.cos β≤Real.cos (lo i-angleLift p (lo i)))
    (hcoshi : ∀ i∈S,Real.cos β≤Real.cos (hi i-angleLift p (lo i)))
    (hdisjoint : ∀ i∈S,∀ j∈S,i≠j → CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ S, (hi i-lo i))≤2*β := by
  apply arc_lengths_le_of_endpoint_window S lo hi (fun i => angleLift p (lo i)) hp hβ0 horder
  · intro i hiS
    exact angleLift_represents (projection_pos_of_close hr0 hrhalf (hlo i hiS))
  · intro i hiS
    have hbase := endpoint_cap_same_lift hr0 hrhalf (horder i hiS) (hshort i hiS)
      (hlo i hiS) (hhi i hiS)
    have horder' := horder i hiS
    have hβdisk := (Real.arcsin_mem_Icc (2*r)).2
    have hl : |lo i-angleLift p (lo i)|≤Real.pi := by
      apply abs_le.mpr
      constructor <;> linarith [hbase.1,hbase.2,Real.pi_pos]
    have hh : |hi i-angleLift p (lo i)|≤Real.pi := by
      apply abs_le.mpr
      constructor <;> linarith [hbase.1,hbase.2,Real.pi_pos]
    have hl' := abs_le_of_cos_bound hl hβ0 hβπ (hcoslo i hiS)
    have hh' := abs_le_of_cos_bound hh hβ0 hβπ (hcoshi i hiS)
    exact ⟨(abs_le.mp hl').1,(abs_le.mp hh').2⟩
  · exact hdisjoint

end
end DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity
