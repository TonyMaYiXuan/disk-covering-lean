module

public import DiskCovering.N16.Lower.Classification.TwoCoreB11Fan
public import DiskCovering.N16.Lower.Classification.TwoCoreB11UnitBudget

@[expose] public section

/-! The actual eleven-owner fan belongs to the certified finite domain. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model

theorem b11_fan_source (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11) :
    ∃ (key : FanKey) (source : ℕ → ℕ) (start : ℕ),
      key ∈ fanDomain ∧ key.boundary = s.B ∧ start < s.B ∧
      (∀ i < s.B, source i =
        twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i false)) ∧
      (∀ e ∈ auxiliary key.boundary (fanFaces key),
        (source e.1,source e.2) ∈ auxiliary s.B s.faces ∨
        (source e.2,source e.1) ∈ auxiliary s.B s.faces) := by
  obtain ⟨key,source,start,hkb,hke,hlen,hbound,hsum,hstart,hanchor,hrod,hn,c,rev,hunit⟩ :=
    twoCore_B11_fan_source ρ s hB
  have hcount : key.fan.count 1 ≤ 1 := by
    apply b11Fan_count_one key.fan hlen
    intro i j hi hj
    apply b11UnitEdge_injective rev
    exact c.B11_unit_unique hB _ _ (hunit i hi) (hunit j hj)
  have hkey : key ∈ fanDomain := by
    have he : key = ⟨11,0,key.fan⟩ := by cases key; simp_all
    rw [he]
    exact fanDomain_b11_complete _ hlen hbound hsum hcount
  exact ⟨key,source,start,hkey,hkb.trans hB.symm,hstart,hanchor,hrod⟩

end DiskCovering.N16.Lower.Classification
