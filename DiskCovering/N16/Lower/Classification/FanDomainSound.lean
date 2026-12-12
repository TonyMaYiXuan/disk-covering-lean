module

public import DiskCovering.N16.Lower.Classification.FanFinite
public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! Completeness of the finite parameter enumeration, for the actual
positive fan lengths and ear position produced by geometry. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model

theorem fanDomain_face_vertices_lt (key : FanKey) (hkey : key ∈ fanDomain)
    (f : Face) (hf : f ∈ fanFaces key) (v : ℕ) (hv : v ∈ faceVertices f) : v < 16 := by
  have h :
      fanDomain.all (fun k => (fanFaces k).all fun g =>
        (Face.sites g).all fun w => decide (w < 16)) = true := by decide +kernel
  have hk := List.all_eq_true.mp h key hkey
  have hf' := List.all_eq_true.mp hk f hf
  have hv' : v ∈ Face.sites f := by
    rcases f with ⟨a,b,c⟩
    simpa [Face.sites, faceVertices, or_assoc] using hv
  exact of_decide_eq_true (List.all_eq_true.mp hf' v hv')

theorem fanVectors_complete (n lo hi : ℕ) (xs : List ℕ)
    (hlen : xs.length = n) (hlohi : lo ≤ hi)
    (hbound : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : xs ∈ fanVectors n lo hi := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [fanVectors]
      | cons x xs => simp at hlen
  | succ n ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have htail : xs.length = n := by simpa using hlen
          have hx : lo ≤ x ∧ x ≤ hi := hbound x (by simp)
          have htbound : ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi := by
            intro y hy
            exact hbound y (by simp [hy])
          have hrange : x-lo < hi-lo+1 := by omega
          have hxval : lo+(x-lo) = x := by omega
          simp only [fanVectors,List.mem_flatMap,List.mem_range,List.mem_map]
          refine ⟨x-lo,hrange,xs,ih xs htail htbound,?_⟩
          simp [hxval]

theorem fanDomain_b11_complete (fan : List ℕ)
    (hlen : fan.length = 5) (hbound : ∀ x ∈ fan, 1 ≤ x ∧ x ≤ 3)
    (hsum : fan.sum = 11) (hcount : fan.count 1 ≤ 1) :
    (⟨11,0,fan⟩ : FanKey) ∈ fanDomain := by
  have hv := fanVectors_complete 5 1 3 fan hlen (by omega) hbound
  have hf : fan ∈ (fanVectors 5 1 3).filter (fun f =>
      f.sum == 11 && decide (f.count 1 ≤ 1)) := by
    apply List.mem_filter.mpr
    exact ⟨hv,by simp [hsum,hcount]⟩
  simp only [fanDomain,List.mem_append,List.mem_map]
  exact Or.inl (Or.inl ⟨fan,hf,rfl⟩)

theorem fanDomain_b12_no_ear_complete (fan : List ℕ)
    (hlen : fan.length = 4) (hbound : ∀ x ∈ fan, 2 ≤ x ∧ x ≤ 4)
    (hsum : fan.sum = 12) : (⟨12,0,fan⟩ : FanKey) ∈ fanDomain := by
  have hv := fanVectors_complete 4 2 4 fan hlen (by omega) hbound
  have hf : fan ∈ (fanVectors 4 2 4).filter (fun f => f.sum == 12) := by
    apply List.mem_filter.mpr
    exact ⟨hv,by simp [hsum]⟩
  simp only [fanDomain,List.mem_append,List.mem_map]
  exact Or.inl (Or.inr ⟨fan,hf,rfl⟩)

theorem fanDomain_b12_ear_complete (fan : List ℕ) (guard : ℕ) (after : Bool)
    (hlen : fan.length = 4) (hbound : ∀ x ∈ fan, 2 ≤ x ∧ x ≤ 4)
    (hsum : fan.sum = 11) (hguard : guard < 4) :
    (⟨12,fanEarMask fan guard after,fan⟩ : FanKey) ∈ fanDomain := by
  have hv := fanVectors_complete 4 2 4 fan hlen (by omega) hbound
  have hf : fan ∈ (fanVectors 4 2 4).filter (fun f => f.sum == 11) := by
    apply List.mem_filter.mpr
    exact ⟨hv,by simp [hsum]⟩
  have hm : (⟨12,fanEarMask fan guard after,fan⟩ : FanKey) ∈
      ((fanVectors 4 2 4).filter fun f => f.sum == 11).flatMap (fun f =>
        (List.range 4).flatMap fun g =>
          [⟨12,fanEarMask f g false,f⟩,⟨12,fanEarMask f g true,f⟩]) := by
    apply List.mem_flatMap.mpr
    refine ⟨fan,hf,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨guard,List.mem_range.mpr hguard,?_⟩
    cases after <;> simp
  simp only [fanDomain,List.mem_append]
  exact Or.inr hm

end DiskCovering.N16.Lower.Classification
