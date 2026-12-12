module

public import DiskCovering.N16.Lower.Classification.TwoCoreInnerWinding

@[expose] public section

/-! The input's actual four/five-site III fan has a common actual pivot,
and every actual inner site belongs to one of its genuine faces. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_inner_fan_pivot (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (hnpos : 0 < n)
    (f : VoronoiFace s.centers) (hf : f ∈ innerVoronoiFaces s.centers) :
    twoCoreInnerSite ρ s n hn ⟨0,hnpos⟩ ∈ f.val := by
  classical
  let site := twoCoreInnerSite ρ s n hn
  let v := fun j : ℕ => site ⟨j % n, Nat.mod_lt _ hnpos⟩
  have hp : v 0 = site ⟨0,hnpos⟩ := by simp [v]
  change site ⟨0,hnpos⟩ ∈ f.val
  rw [←hp]
  have hmem : f.val ∈ (innerVoronoiFaces s.centers).image Subtype.val :=
    Finset.mem_image.mpr ⟨f,hf,rfl⟩
  have hfan := twoCore_inner_sites_fan ρ s n hn hnpos
  change (innerVoronoiFaces s.centers).image Subtype.val =
    if n = 4 then
      ({ {v 0,v 1,v 2}, {v 0,v 2,v 3} } : Finset (Finset (Fin 16)))
    else
      ({ {v 0,v 1,v 2}, {v 0,v 2,v 3}, {v 0,v 3,v 4} } : Finset (Finset (Fin 16))) at hfan
  rw [hfan] at hmem
  split_ifs at hmem
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> rw [h] <;> simp
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> simp

theorem twoCore_inner_fan_covers (ρ : ℝ) (s : TwoCoreInput ρ)
    (n : ℕ) (hn : n = s.I) (hn45 : n = 4 ∨ n = 5) (i : Fin n) :
    ∃ f : VoronoiFace s.centers, f ∈ innerVoronoiFaces s.centers ∧
      twoCoreInnerSite ρ s n hn i ∈ f.val := by
  classical
  rcases hn45 with h | h
  · cases h
    let site := twoCoreInnerSite ρ s 4 hn
    let v := fun j : ℕ => site ⟨j % 4, by omega⟩
    have hfan := twoCore_inner_sites_fan ρ s 4 hn (by omega)
    change (innerVoronoiFaces s.centers).image Subtype.val =
      ({ {v 0,v 1,v 2}, {v 0,v 2,v 3} } : Finset (Finset (Fin 16))) at hfan
    have hm0 : ({v 0,v 1,v 2} : Finset (Fin 16)) ∈
        (innerVoronoiFaces s.centers).image Subtype.val := by rw [hfan]; simp
    have hm1 : ({v 0,v 2,v 3} : Finset (Fin 16)) ∈
        (innerVoronoiFaces s.centers).image Subtype.val := by rw [hfan]; simp
    obtain ⟨f0,hf0,hfv0⟩ := Finset.mem_image.mp hm0
    obtain ⟨f1,hf1,hfv1⟩ := Finset.mem_image.mp hm1
    fin_cases i
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f1,hf1,?_⟩; rw [hfv1]; simp [v,site]
  · cases h
    let site := twoCoreInnerSite ρ s 5 hn
    let v := fun j : ℕ => site ⟨j % 5, by omega⟩
    have hfan := twoCore_inner_sites_fan ρ s 5 hn (by omega)
    change (innerVoronoiFaces s.centers).image Subtype.val =
      ({ {v 0,v 1,v 2}, {v 0,v 2,v 3}, {v 0,v 3,v 4} } : Finset (Finset (Fin 16))) at hfan
    have hm0 : ({v 0,v 1,v 2} : Finset (Fin 16)) ∈
        (innerVoronoiFaces s.centers).image Subtype.val := by rw [hfan]; simp
    have hm1 : ({v 0,v 2,v 3} : Finset (Fin 16)) ∈
        (innerVoronoiFaces s.centers).image Subtype.val := by rw [hfan]; simp
    have hm2 : ({v 0,v 3,v 4} : Finset (Fin 16)) ∈
        (innerVoronoiFaces s.centers).image Subtype.val := by rw [hfan]; simp
    obtain ⟨f0,hf0,hfv0⟩ := Finset.mem_image.mp hm0
    obtain ⟨f1,hf1,hfv1⟩ := Finset.mem_image.mp hm1
    obtain ⟨f2,hf2,hfv2⟩ := Finset.mem_image.mp hm2
    fin_cases i
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f0,hf0,?_⟩; rw [hfv0]; simp [v,site]
    · refine ⟨f1,hf1,?_⟩; rw [hfv1]; simp [v,site]
    · refine ⟨f2,hf2,?_⟩; rw [hfv2]; simp [v,site]

end
end DiskCovering.N16.Lower.Classification
