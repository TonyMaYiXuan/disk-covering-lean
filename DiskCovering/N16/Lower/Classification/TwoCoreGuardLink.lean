module

public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryLinkGuard
public import DiskCovering.N16.Lower.Classification.TwoCoreSupportCapacity
public import DiskCovering.N16.Lower.Classification.TwoCoreActualEarExit

@[expose] public section

/-! The actual link at a guard contains exactly the two endpoints of its
actual supported inner edge.  No bound on the number of ears is assumed. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem TwoCoreSupportedCycle.inner_link_at_guard {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (i : Fin n) (x : Fin 16) (hx : s.B ≤ x.val)
    (hmem : x ∈ s.link (twoCoreBoundaryOwner ρ s (c.guardIndex i))) :
    x = twoCoreInnerSite ρ s n hn i ∨
      x = twoCoreInnerSite ρ s n hn (next i) := by
  classical
  let guard := c.guardIndex i
  let v := twoCoreBoundaryOwner ρ s guard
  let u := twoCoreInnerSite ρ s n hn i
  let w := twoCoreInnerSite ρ s n hn (next i)
  let xs := s.link v
  have hv : v.val < s.B := guard.isLt
  have hu : s.B ≤ u.val := (s.inner_order (Fin.cast hn i)).property
  have hw : s.B ≤ w.val := (s.inner_order (Fin.cast hn (next i))).property
  have hne : u ≠ w := by
    have hn45 : n = 4 ∨ n = 5 := by rcases s.counts with h | h <;> omega
    have hi : i ≠ next i := by rcases hn45 with rfl | rfl <;> fin_cases i <;> decide +kernel
    exact (twoCoreInnerSite_injective ρ s n hn).ne hi
  have hvu : v ≠ u := by intro h; have hh := congrArg Fin.val h; omega
  have hvw : v ≠ w := by intro h; have hh := congrArg Fin.val h; omega
  have hface : faceVertices (s.faces.get (c.face i)) = {v.val,u.val,w.val} := by
    simpa [v,u,w,guard,twoCoreBoundaryOwner,TwoCoreSupportedCycle.guardIndex] using c.face_eq i
  have hpair := twoCore_boundary_face_link_pair ρ s v u w hv hvu hvw hne (c.face i) hface
  have hlen : 2 ≤ xs.length := s.boundary_link_length v hv
  let previous : Fin 16 := ⟨(v.val+s.B-1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  let following : Fin 16 := ⟨(v.val+1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  have hp : previous.val < s.B := Nat.mod_lt _ (by omega)
  have hf : following.val < s.B := Nat.mod_lt _ (by omega)
  have hends := s.boundary_link_endpoints v hv
  change (xs.head? = some previous ∧ xs.getLast? = some following) ∨
    (xs.head? = some following ∧ xs.getLast? = some previous) at hends
  have hfirst : ¬ s.B ≤ (xs[0]'(by omega)).val := by
    rcases hends with ⟨h,_⟩ | ⟨h,_⟩
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
      have he := Option.some.inj h
      rw [he]; omega
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
      have he := Option.some.inj h
      rw [he]; omega
  have hlast : ¬ s.B ≤ (xs[xs.length-1]'(by omega)).val := by
    have hxs : xs ≠ [] := by intro he; simp [he] at hlen
    rcases hends with ⟨_,h⟩ | ⟨_,h⟩
    · rw [List.getLast?_eq_some_getLast hxs] at h
      have he : xs[xs.length-1]'(by omega) = following := by
        simpa [List.getLast_eq_getElem] using Option.some.inj h
      rw [he]; omega
    · rw [List.getLast?_eq_some_getLast hxs] at h
      have he : xs[xs.length-1]'(by omega) = previous := by
        simpa [List.getLast_eq_getElem] using Option.some.inj h
      rw [he]; omega
  have hmid : ∀ k (hk : k < xs.length), 2 ≤ k → k+2 < xs.length →
      s.B ≤ (xs[k]'hk).val := by
    intro k hk hk0 hk1
    exact twoCore_boundary_link_middle_inner ρ s (twoCore_no_three_step_chord ρ s)
      guard k hk hk0 hk1
  have hguard : v.val = (c.cycle.support i).val := by
    simp [v,guard,twoCoreBoundaryOwner,TwoCoreSupportedCycle.guardIndex]
  have hresult (a b : Fin 16)
      (hab : (a,b) ∈ xs.zip xs.tail) (ha : s.B ≤ a.val) (hb : s.B ≤ b.val)
      (hset : ({a,b} : Finset (Fin 16)) = {u,w}) : x = u ∨ x = w := by
    obtain ⟨p,hp,hpa,hpb⟩ := Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs a b hab
    have hsole : ∀ k (hk : k+1 < xs.length), s.B ≤ (xs[k]'(by omega)).val →
        s.B ≤ (xs[k+1]'hk).val → k = p := by
      intro k hk hka hkb
      let aa := xs[k]'(by omega)
      let bb := xs[k+1]'hk
      have hstep : (aa,bb) ∈ xs.zip xs.tail :=
        Geometry.FiniteComplex.FinitePathInner.consecutive_pair_at_index xs k hk
      obtain ⟨_,_,_,hcurrent⟩ := twoCore_guard_inner_link_pair ρ s n hn c
        c.support_injective i v aa bb hv hguard hka hkb hstep
      have hedge : s(aa,bb) = s(a,b) := by
        apply sym2SiteSet_injective
        simpa only [Sym2.toFinset_mk_eq] using hcurrent.trans hset.symm
      have hedge' : s(xs[k]'(by omega),xs[k+1]'hk) =
          s(xs[p]'(by omega),xs[p+1]'hp) := by
        simpa [aa,bb,hpa,hpb] using hedge
      exact Geometry.FiniteComplex.FinitePathInner.unique_consecutive_unordered_pair xs
        (s.link_nodup v) k p hk hp hedge'
    have hp0 : s.B ≤ (xs[p]'(by omega)).val := by rw [hpa]; exact ha
    have hp1 : s.B ≤ (xs[p+1]'hp).val := by rw [hpb]; exact hb
    obtain ⟨q,hq⟩ := List.get_of_mem hmem
    have hqx : xs[q.val]'q.isLt = x := hq
    have hqinner : s.B ≤ (xs[q.val]'q.isLt).val := by rw [hqx]; exact hx
    have hpos := Geometry.FiniteComplex.FinitePathInner.inner_vertices_of_unique_step xs
      (fun z => s.B ≤ z.val) p hp hfirst hlast hmid hp0 hp1 hsole q.val q.isLt hqinner
    rcases hpos with he | he
    · have : x = a := by
        have hi : (⟨q.val,q.isLt⟩ : Fin xs.length) = ⟨p,by omega⟩ := Fin.ext he
        have hv : xs[q.val]'q.isLt = xs[p]'(by omega) := congrArg xs.get hi
        exact hqx.symm.trans (hv.trans hpa)
      rw [this]
      have hm : a ∈ ({u,w} : Finset (Fin 16)) := by rw [←hset]; simp
      simpa using hm
    · have : x = b := by
        have hi : (⟨q.val,q.isLt⟩ : Fin xs.length) = ⟨p+1,hp⟩ := Fin.ext he
        have hv : xs[q.val]'q.isLt = xs[p+1]'hp := congrArg xs.get hi
        exact hqx.symm.trans (hv.trans hpb)
      rw [this]
      have hm : b ∈ ({u,w} : Finset (Fin 16)) := by rw [←hset]; simp
      simpa using hm
  rcases hpair with h | h
  · exact hresult u w h hu hw rfl
  · exact hresult w u h hw hu (by ext z; simp [or_comm])

end
end DiskCovering.N16.Lower.Classification
