module

public import DiskCovering.N27.Root.Definition
public import DiskCovering.N27.Root.BoxGeometry

@[expose] public section

namespace DiskCovering.N27.Root

/-- Root existence and uniqueness from the preconditioned chart on the
original box. The actual circuit must supply its identity, its center
displacement, and the bound for every partial derivative on that box. -/
theorem exists_unique_of_preconditioned_bounds (Y : Matrix (Fin 8) (Fin 8) ℝ)
    (T : Vector → Vector) (D : Fin 8 → Fin 8 → Vector → ℝ)
    (hY : Function.Injective Y.mulVec)
    (hT : ∀ z, InBox z → T z = z - Y.mulVec (Chart.system z))
    (hc : ∀ i, |T center i - center i| ≤ (boxRadiusQ : ℝ) / 100)
    (hd : ∀ z, InBox z → ∀ i j, HasDerivAt
      (fun t => T (Function.update z j t) i) (D i j z) (z j))
    (hb : ∀ z, InBox z → ∀ i j, |D i j z| ≤ (1 : ℝ) / 800) :
    ∃! z : Vector, IsRoot z := by
  have hρ : 0 ≤ (boxRadiusQ : ℝ) := by exact_mod_cast boxRadiusQ_pos.le
  have hcenter : ∀ i, |Y.mulVec (Chart.system center) i| ≤ (boxRadiusQ : ℝ) / 100 := by
    intro i
    have hflip : T center i - center i = -(Y.mulVec (Chart.system center) i) := by
      rw [hT center center_mem, Pi.sub_apply]
      ring
    simpa only [hflip, abs_neg] using hc i
  have hcoordinate : ∀ p ∈ Exact.Root.BoxContraction.box center (boxRadiusQ : ℝ),
      ∀ q ∈ Exact.Root.BoxContraction.box center (boxRadiusQ : ℝ), ∀ i,
        |(p - Y.mulVec (Chart.system p)) i - (q - Y.mulVec (Chart.system q)) i|
          ≤ (1 / 100 : ℝ) * ‖p - q‖ := by
    intro p hp q hq i
    have hp' := (inBox_iff_mem_box p).mpr hp
    have hq' := (inBox_iff_mem_box q).mpr hq
    rw [← hT p hp', ← hT q hq']
    have hm := box_lipschitz (fun z => T z i) (D i) (by norm_num)
      (fun z hz j => hd z hz i j) (fun z hz j => hb z hz i j) hp' hq'
    convert hm using 1 ; ring
  obtain ⟨z, hz, hzero, hunique⟩ :=
    Exact.Root.BoxContraction.exists_zero_and_unique Chart.system Y center (boxRadiusQ : ℝ)
      ((boxRadiusQ : ℝ) / 100) (1 / 100)
      hρ (by positivity) (by norm_num) (by norm_num) (by linarith) hY hcenter hcoordinate
  refine ⟨z, ⟨(inBox_iff_mem_box z).mpr hz, hzero⟩, ?_⟩
  intro w hw
  exact hunique w ((inBox_iff_mem_box w).mp hw.1) hw.2

end DiskCovering.N27.Root
