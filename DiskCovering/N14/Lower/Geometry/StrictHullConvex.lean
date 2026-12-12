module

public import DiskCovering.N14.Lower.Geometry.StrictAffineSupport

@[expose] public section

/-! Convexity of the finite barycentric hull used by strict affine support.
This connects the actual closed-core carrier to the same hull representation
used by the real pair/face intersection theorem. -/
namespace DiskCovering.N14.Lower.Geometry.StrictAffineSupport
open DiskCovering.Geometry.Basic (blend)
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem hull_mono {c : V → Point} {s t : Finset V} {p : Point}
    (hst : s ⊆ t) (hp : Hull c s p) : Hull c t p := by
  obtain ⟨b⟩ := hp
  refine ⟨{b with supported := ?_}⟩
  exact fun i hi => b.supported i (fun his => hi (hst his))

theorem hull_vertex (c : V → Point) (s : Finset V) (i : V) (hi : i ∈ s) :
    Hull c s (c i) :=
  hull_mono (by simpa using hi) (hull_singleton_self c i)

omit [DecidableEq V] in
theorem hull_convex (c : V → Point) (s : Finset V) :
    Convex ℝ {p | Hull c s p} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  obtain ⟨u⟩ := hx
  obtain ⟨v⟩ := hy
  refine ⟨⟨fun i => a*u.weight i+b*v.weight i, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (u.nonneg i)) (mul_nonneg hb (v.nonneg i))
  · intro i hi
    simp only [u.supported i hi,v.supported i hi,mul_zero,add_zero]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,u.mass,v.mass]
    simpa only [mul_one] using hab
  · change (∑ i, (a*u.weight i+b*v.weight i)*(c i).1)=a*x.1+b*y.1
    simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [u.first,v.first]
  · change (∑ i, (a*u.weight i+b*v.weight i)*(c i).2)=a*x.2+b*y.2
    simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [u.second,v.second]

theorem hull_of_mem_convexHull {c : V → Point} {s : Finset V} {p : Point}
    (hp : p ∈ convexHull ℝ (↑(s.image c) : Set Point)) : Hull c s p := by
  have hsub : (↑(s.image c) : Set Point) ⊆ {q | Hull c s q} := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact hull_vertex c s i hi
  exact convexHull_min hsub (hull_convex c s) hp

omit [DecidableEq V] in
theorem hull_blend {c : V → Point} {s : Finset V} {p q : Point} {t : ℝ}
    (hp : Hull c s p) (hq : Hull c s q) (ht0 : 0≤t) (ht1 : t≤1) :
    Hull c s (blend t p q) := by
  have h := (hull_convex c s) hp hq ht0 (sub_nonneg.mpr ht1)
    (by ring : t+(1-t)=1)
  have he : t • p+(1-t) • q=blend t p q := by
    apply Prod.ext <;> simp [blend]
  change Hull c s (t • p+(1-t) • q) at h
  rwa [he] at h

end
end DiskCovering.N14.Lower.Geometry.StrictAffineSupport
