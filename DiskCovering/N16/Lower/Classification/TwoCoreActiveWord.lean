module

public import DiskCovering.N16.Lower.Classification.TwoCoreLinkTransition
public import DiskCovering.N16.Lower.Classification.TwoCoreActualEarExit

@[expose] public section

/-! Local transitions of the actual boundary word are exactly the
supported inner edges. The two BBI rows may use an ear base. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

private theorem twoCore_boundary_link_has_inner_step (ρ : ℝ) (s : TwoCoreInput ρ)
    (a : Fin s.B) (x y : Fin 16) (hxy : x ≠ y)
    (hx : s.B ≤ x.val) (hy : s.B ≤ y.val)
    (hxm : x ∈ s.link (twoCoreBoundaryOwner ρ s a))
    (hym : y ∈ s.link (twoCoreBoundaryOwner ρ s a)) :
    ∃ u v : Fin 16, s.B ≤ u.val ∧ s.B ≤ v.val ∧
      (u,v) ∈ (s.link (twoCoreBoundaryOwner ρ s a)).zip
        (s.link (twoCoreBoundaryOwner ρ s a)).tail := by
  let owner := twoCoreBoundaryOwner ρ s a
  let xs := s.link owner
  have hlen : 2 ≤ xs.length := s.boundary_link_length owner a.isLt
  obtain ⟨p,hp⟩ := List.get_of_mem hxm
  obtain ⟨q,hq⟩ := List.get_of_mem hym
  change xs.get p = x at hp
  change xs.get q = y at hq
  have hends := s.boundary_link_endpoints owner a.isLt
  let prev : Fin 16 := ⟨(owner.val+s.B-1)%s.B, by
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)) s.boundary_le⟩
  let succ : Fin 16 := ⟨(owner.val+1)%s.B, by
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)) s.boundary_le⟩
  change (xs.head? = some prev ∧ xs.getLast? = some succ) ∨
    (xs.head? = some succ ∧ xs.getLast? = some prev) at hends
  have hpB : prev.val < s.B := Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)
  have hsB : succ.val < s.B := Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)
  have hins (k : Fin xs.length) (hk : s.B ≤ (xs.get k).val) :
      0 < k.val ∧ k.val+1 < xs.length := by
    have hfirst : k.val ≠ 0 := by
      intro hzero
      have he : xs.get k = xs[0]'(by omega) :=
        congrArg xs.get (Fin.ext hzero)
      rw [he] at hk
      rcases hends with ⟨h,_⟩ | ⟨h,_⟩
      · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
        rw [Option.some.inj h] at hk
        omega
      · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
        rw [Option.some.inj h] at hk
        omega
    have hlast : k.val+1 ≠ xs.length := by
      intro hlast
      have hne : xs ≠ [] := by intro he; simp [he] at hlen
      have he : xs.get k = xs[xs.length-1]'(by omega) :=
        congrArg xs.get (Fin.ext (show k.val = xs.length-1 by omega))
      rw [he] at hk
      rcases hends with ⟨_,h⟩ | ⟨_,h⟩
      · rw [List.getLast?_eq_some_getLast hne] at h
        have hlast' : xs[xs.length-1]'(by omega) = succ := by
          simpa [List.getLast_eq_getElem] using Option.some.inj h
        rw [hlast'] at hk
        omega
      · rw [List.getLast?_eq_some_getLast hne] at h
        have hlast' : xs[xs.length-1]'(by omega) = prev := by
          simpa [List.getLast_eq_getElem] using Option.some.inj h
        rw [hlast'] at hk
        omega
    exact ⟨by omega,by have := k.isLt; omega⟩
  have hpI : s.B ≤ (xs.get p).val := by rw [hp]; exact hx
  have hqI : s.B ≤ (xs.get q).val := by rw [hq]; exact hy
  have hne : p ≠ q := by intro h; exact hxy (hp.symm.trans (h ▸ hq))
  have make (k l : Fin xs.length) (hkl : k.val < l.val)
      (hk : s.B ≤ (xs.get k).val) (hl : s.B ≤ (xs.get l).val) :
      ∃ u v : Fin 16, s.B ≤ u.val ∧ s.B ≤ v.val ∧ (u,v) ∈ xs.zip xs.tail := by
    have hk' := hins k hk
    have hl' := hins l hl
    have hindex : k.val+1 < xs.length := by omega
    let v := xs[k.val+1]'hindex
    have hv : s.B ≤ v.val := by
      by_cases he : k.val+1 = l.val
      · have he' : v = xs.get l := congrArg xs.get (Fin.ext he)
        rw [he']
        exact hl
      · exact twoCore_boundary_link_middle_inner ρ s (twoCore_no_three_step_chord ρ s)
          a (k.val+1) hindex (by omega) (by change k.val+1+2 < xs.length; omega)
    exact ⟨xs.get k,v,hk,hv,
      Geometry.FiniteComplex.FinitePathInner.consecutive_pair_at_index xs k.val hindex⟩
  rcases lt_or_gt_of_ne hne with he | he
  · exact make p q he hpI hqI
  · exact make q p he hqI hpI

theorem TwoCoreSupportedCycle.active_word_change {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (a : Fin s.B) (x y : Fin n) (hne : x ≠ y)
    (h₁ h₂ : Fin s.faces.length)
    (ha₁ : a.val ∈ faceVertices (s.faces.get h₁))
    (ha₂ : a.val ∈ faceVertices (s.faces.get h₂))
    (hx : (twoCoreInnerSite ρ s n hn x).val ∈ faceVertices (s.faces.get h₁))
    (hy : (twoCoreInnerSite ρ s n hn y).val ∈ faceVertices (s.faces.get h₂)) :
    ∃ e : Fin n, c.guardIndex e = a ∧
      ((x = e ∧ y = next e) ∨ (y = e ∧ x = next e)) := by
  let v := twoCoreBoundaryOwner ρ s a
  let p := twoCoreInnerSite ρ s n hn x
  let q := twoCoreInnerSite ρ s n hn y
  have hp : s.B ≤ p.val := (s.inner_order (Fin.cast hn x)).property
  have hq : s.B ≤ q.val := (s.inner_order (Fin.cast hn y)).property
  have hv : v.val < s.B := a.isLt
  have hpv : p ≠ v := by intro he; have hh := congrArg Fin.val he; omega
  have hqv : q ≠ v := by intro he; have hh := congrArg Fin.val he; omega
  have hpq : p ≠ q := (twoCoreInnerSite_injective ρ s n hn).ne hne
  have hpm : p ∈ s.link v := (s.link_members v p).mpr
    ⟨hpv,s.faces.get h₁,List.get_mem s.faces h₁,ha₁,hx⟩
  have hqm : q ∈ s.link v := (s.link_members v q).mpr
    ⟨hqv,s.faces.get h₂,List.get_mem s.faces h₂,ha₂,hy⟩
  obtain ⟨u,w,hu,hw,hstep⟩ := twoCore_boundary_link_has_inner_step ρ s a p q hpq hp hq hpm hqm
  obtain ⟨e,he,_,_⟩ := c.inner_link_step_guard v u w hv hu hw hstep
  have he' : c.guardIndex e = a := Fin.ext he
  have hp' := c.inner_link_at_guard e p hp (by simpa [he',v] using hpm)
  have hq' := c.inner_link_at_guard e q hq (by simpa [he',v] using hqm)
  refine ⟨e,he',?_⟩
  rcases hp' with h | h <;> rcases hq' with g | g
  · exact False.elim (hpq (h.trans g.symm))
  · exact Or.inl ⟨twoCoreInnerSite_injective ρ s n hn h,twoCoreInnerSite_injective ρ s n hn g⟩
  · exact Or.inr ⟨twoCoreInnerSite_injective ρ s n hn g,twoCoreInnerSite_injective ρ s n hn h⟩
  · exact False.elim (hpq (h.trans g.symm))

/-- Three distinct neighbors of the same vertex cannot occur in a path link. -/
private theorem three_path_neighbors_impossible {α : Type*} (xs : List α)
    (hnodup : xs.Nodup) (x a b d : α) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hx : x ∈ xs) (ha : (x,a) ∈ xs.zip xs.tail ∨ (a,x) ∈ xs.zip xs.tail)
    (hb : (x,b) ∈ xs.zip xs.tail ∨ (b,x) ∈ xs.zip xs.tail)
    (hd : (x,d) ∈ xs.zip xs.tail ∨ (d,x) ∈ xs.zip xs.tail) : False := by
  obtain ⟨p,hp⟩ := List.get_of_mem hx
  have hpos (y : α) (hy : (x,y) ∈ xs.zip xs.tail ∨ (y,x) ∈ xs.zip xs.tail) :
      ∃ q : Fin xs.length, xs.get q = y ∧ (q.val = p.val+1 ∨ p.val = q.val+1) := by
    rcases hy with hy | hy
    · obtain ⟨j,hj,hxj,hyj⟩ :=
        Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs x y hy
      have hpj : p.val = j := hnodup.getElem_inj_iff.mp (hp.trans hxj.symm)
      exact ⟨⟨j+1,hj⟩,hyj,Or.inl (show j+1 = p.val+1 by omega)⟩
    · obtain ⟨j,hj,hyj,hxj⟩ :=
        Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs y x hy
      have hpj : p.val = j+1 := hnodup.getElem_inj_iff.mp (hp.trans hxj.symm)
      exact ⟨⟨j,by omega⟩,hyj,Or.inr hpj⟩
  obtain ⟨i,hi,hip⟩ := hpos a ha
  obtain ⟨j,hj,hjp⟩ := hpos b hb
  obtain ⟨k,hk,hkp⟩ := hpos d hd
  have hne (i j : Fin xs.length) {a b : α} (hi : xs.get i = a) (hj : xs.get j = b)
      (hab : a ≠ b) : i.val ≠ j.val := by
    intro he
    exact hab (hi.symm.trans ((congrArg xs.get (Fin.ext he)).trans hj))
  have := hne i j hi hj hab
  have := hne i k hi hk had
  have := hne j k hj hk hbd
  omega

/-- At a guard, the two actual active BBI rows must have different inner
sites. This applies at an ear base as well as at an ordinary boundary edge. -/
theorem TwoCoreSupportedCycle.active_guard_changes_word {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (e : Fin n) (a b : Fin s.B) (hab : a ≠ b)
    (hag : a ≠ c.guardIndex e) (hbg : b ≠ c.guardIndex e)
    (x y : Fin n) (ha hb : Fin s.faces.length)
    (hfaceA : faceVertices (s.faces.get ha) =
      {a.val,(c.guardIndex e).val,(twoCoreInnerSite ρ s n hn x).val})
    (hfaceB : faceVertices (s.faces.get hb) =
      {(c.guardIndex e).val,b.val,(twoCoreInnerSite ρ s n hn y).val}) : x ≠ y := by
  classical
  intro he
  subst y
  let owner := twoCoreBoundaryOwner ρ s
  let g := owner (c.guardIndex e)
  let z := twoCoreInnerSite ρ s n hn x
  let u := twoCoreInnerSite ρ s n hn e
  let w := twoCoreInnerSite ρ s n hn (next e)
  have hg : g.val < s.B := (c.guardIndex e).isLt
  have haB : (owner a).val < s.B := a.isLt
  have hbB : (owner b).val < s.B := b.isLt
  have hz : s.B ≤ z.val := (s.inner_order (Fin.cast hn x)).property
  have hu : s.B ≤ u.val := (s.inner_order (Fin.cast hn e)).property
  have hw : s.B ≤ w.val := (s.inner_order (Fin.cast hn (next e))).property
  have hdiff (p q : Fin 16) (hp : p.val < s.B) (hq : s.B ≤ q.val) : p ≠ q := by
    intro he
    have := congrArg Fin.val he
    omega
  have ho := twoCoreBoundaryOwner_injective ρ s
  have hA : faceVertices (s.faces.get ha) = {g.val,(owner a).val,z.val} := by
    rw [hfaceA]
    ext k
    simp [owner,g,z,twoCoreBoundaryOwner,or_comm,or_assoc]
  have hB : faceVertices (s.faces.get hb) = {g.val,(owner b).val,z.val} := hfaceB
  have hzu := (s.link_members g z).mpr
    ⟨(hdiff g z hg hz).symm,s.faces.get ha,List.get_mem s.faces ha,
      by rw [hA]; simp,by rw [hA]; simp⟩
  have hpa := twoCore_boundary_face_link_pair ρ s g z (owner a) hg
    (hdiff g z hg hz) (ho.ne hag.symm) (hdiff (owner a) z haB hz).symm ha (by
      rw [hA]; ext k; simp [or_comm])
  have hpb := twoCore_boundary_face_link_pair ρ s g z (owner b) hg
    (hdiff g z hg hz) (ho.ne hbg.symm) (hdiff (owner b) z hbB hz).symm hb (by
      rw [hB]; ext k; simp [or_comm])
  have hu_ne_w : u ≠ w := by
    have hn45 : n = 4 ∨ n = 5 := by rcases s.counts with h | h <;> omega
    apply (twoCoreInnerSite_injective ρ s n hn).ne
    rcases hn45 with rfl | rfl <;> fin_cases e <;> decide +kernel
  have hp := twoCore_boundary_face_link_pair ρ s g u w hg
    (hdiff g u hg hu) (hdiff g w hg hw) hu_ne_w (c.face e) (by
      simpa [g,owner,u,w,twoCoreBoundaryOwner,TwoCoreSupportedCycle.guardIndex] using c.face_eq e)
  rcases c.inner_link_at_guard e z hz hzu with he | he
  · have hp' : (z,w) ∈ (s.link g).zip (s.link g).tail ∨
        (w,z) ∈ (s.link g).zip (s.link g).tail := by simpa only [he] using hp
    exact three_path_neighbors_impossible _ (s.link_nodup g) z (owner a) (owner b) w
      (ho.ne hab) (hdiff _ _ haB hw) (hdiff _ _ hbB hw) hzu hpa hpb hp'
  · have hp' : (z,u) ∈ (s.link g).zip (s.link g).tail ∨
        (u,z) ∈ (s.link g).zip (s.link g).tail := by simpa only [he,or_comm] using hp
    exact three_path_neighbors_impossible _ (s.link_nodup g) z (owner a) (owner b) u
      (ho.ne hab) (hdiff _ _ haB hu) (hdiff _ _ hbB hu) hzu hpa hpb hp'

end
end DiskCovering.N16.Lower.Classification
