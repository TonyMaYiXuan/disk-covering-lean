module

public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryLinkPairs
public import DiskCovering.N16.Lower.Classification.TwoCoreOuterEars

@[expose] public section

/-! Local boundary-link identities used by ear and positive-fan arguments. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical

noncomputable section

/-- At an actual boundary owner, every boundary neighbor is either a path
endpoint or lies immediately next to one of those endpoints in the actual
link.  Any number of isolated ears is allowed. -/
theorem twoCore_outer_neighbor_at_link_end (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (i : Fin s.B) (x : Fin 16) (hxB : x.val < s.B)
    (hx : x ∈ s.link (twoCoreBoundaryOwner ρ s i)) :
    let v := twoCoreBoundaryOwner ρ s i
    let prev := twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i)
    let following := twoCoreBoundaryOwner ρ s (finRotate s.B i)
    x = prev ∨ x = following ∨
      (x,prev) ∈ (s.link v).zip (s.link v).tail ∨
      (prev,x) ∈ (s.link v).zip (s.link v).tail ∨
      (x,following) ∈ (s.link v).zip (s.link v).tail ∨
      (following,x) ∈ (s.link v).zip (s.link v).tail := by
  classical
  let owner := twoCoreBoundaryOwner ρ s
  let v := owner i
  let prev := owner ((finRotate s.B).symm i)
  let following := owner (finRotate s.B i)
  let k : Fin s.B := ⟨x.val,hxB⟩
  have hk : owner k = x := Fin.ext rfl
  have hvB : v.val < s.B := i.isLt
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  obtain ⟨hxne,row,hrow,hvrow,hxrow⟩ := (s.link_members v x).mp hx
  obtain ⟨h,hh⟩ := List.get_of_mem hrow
  have hadj : (actualLinkSkeleton s.centers).Adj v x :=
    twoCore_face_pair_actual_adj ρ s h v x (Ne.symm hxne) (by rw [hh]; exact hvrow)
      (by rw [hh]; exact hxrow)
  have hnear : outerNear2 i k := twoCore_actual_BB_near2 ρ s hno3 i k (by
    simpa [v,owner,hk] using hadj)
  rcases hnear with hnext | hprev | hnext2 | hprev2
  · right; left
    rw [←hk,hnext]
  · left
    have he : k = (finRotate s.B).symm i := by
      apply (finRotate s.B).injective
      rw [(finRotate s.B).apply_symm_apply]
      exact hprev.symm
    rw [←hk,he]
  · have h0 : twoCoreOwnerAfter ρ s i 0 = v := by simp [twoCoreOwnerAfter,v,owner]
    have h1 : twoCoreOwnerAfter ρ s i 1 = following := by
      simp [twoCoreOwnerAfter,following,owner]
    have h2 : twoCoreOwnerAfter ρ s i 2 = x := by
      change owner ((finRotate s.B)^[2] i) = x
      rw [←hnext2,hk]
    have chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
        (twoCoreOwnerAfter ρ s i 2) := by rw [h0,h2]; exact hadj
    obtain ⟨face,_,hshape⟩ := twoCoreShort_BBB_row2 ρ s i chord
    rw [h0,h1,h2] at hshape
    have h01 : v ≠ following := by
      have he := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 1) (by omega) (by omega) (by decide)
      simpa [h0,h1] using he
    have h12 : following ≠ x := by
      have he := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
      simpa [h1,h2] using he
    have hp := twoCore_boundary_face_link_pair ρ s v following x hvB h01 hadj.ne h12 face hshape
    rcases hp with hp | hp
    · right; right; right; right; right; exact hp
    · right; right; right; right; left; exact hp
  · have hmid : finRotate s.B k = (finRotate s.B).symm i := by
      apply (finRotate s.B).injective
      rw [(finRotate s.B).apply_symm_apply]
      simpa [Function.iterate_succ_apply'] using hprev2.symm
    have h0 : twoCoreOwnerAfter ρ s k 0 = x := by
      simpa [twoCoreOwnerAfter,owner] using hk
    have h1 : twoCoreOwnerAfter ρ s k 1 = prev := by
      simp [twoCoreOwnerAfter,prev,owner,hmid]
    have h2 : twoCoreOwnerAfter ρ s k 2 = v := by
      change owner ((finRotate s.B)^[2] k) = owner i
      rw [←hprev2]
    have chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s k 0)
        (twoCoreOwnerAfter ρ s k 2) := by rw [h0,h2]; exact hadj.symm
    obtain ⟨face,_,hshape⟩ := twoCoreShort_BBB_row2 ρ s k chord
    rw [h0,h1,h2] at hshape
    have hshape' : faceVertices (s.faces.get face) = {v.val,prev.val,x.val} := by
      rw [hshape]
      ext z
      simp [or_comm,or_left_comm]
    have hvprev : v ≠ prev := by
      have he := twoCoreOwnerAfter_ne ρ s k (a := 1) (b := 2) (by omega) (by omega) (by decide)
      exact Ne.symm (by simpa [h1,h2] using he)
    have hprevx : prev ≠ x := by
      have he := twoCoreOwnerAfter_ne ρ s k (a := 0) (b := 1) (by omega) (by omega) (by decide)
      exact Ne.symm (by simpa [h0,h1] using he)
    have hp := twoCore_boundary_face_link_pair ρ s v prev x hvB hvprev hadj.ne hprevx face hshape'
    rcases hp with hp | hp
    · right; right; right; left; exact hp
    · right; right; left; exact hp

private theorem previousValue11 : ∀ i : Fin 11,
    ((finRotate 11).symm i).val = (i.val+11-1)%11 := by decide +kernel

private theorem previousValue12 : ∀ i : Fin 12,
    ((finRotate 12).symm i).val = (i.val+12-1)%12 := by decide +kernel

private theorem previousValue {B : ℕ} (hB : B = 11 ∨ B = 12) (i : Fin B) :
    ((finRotate B).symm i).val = (i.val+B-1)%B := by
  rcases hB with rfl | rfl
  · exact previousValue11 i
  · exact previousValue12 i

/-- Away from at most one position next to each end, the actual boundary
link has only inner neighbors. -/
theorem twoCore_boundary_link_middle_inner (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (i : Fin s.B) (k : ℕ)
    (hk : k < (s.link (twoCoreBoundaryOwner ρ s i)).length)
    (hk0 : 2 ≤ k) (hk1 : k+2 < (s.link (twoCoreBoundaryOwner ρ s i)).length) :
    s.B ≤ ((s.link (twoCoreBoundaryOwner ρ s i))[k]'hk).val := by
  classical
  let owner := twoCoreBoundaryOwner ρ s
  let v := owner i
  let prev := owner ((finRotate s.B).symm i)
  let following := owner (finRotate s.B i)
  let xs := s.link v
  change k+2 < xs.length at hk1
  have hvB : v.val < s.B := i.isLt
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> omega
  have hlen : 2 ≤ xs.length := s.boundary_link_length v hvB
  let previous : Fin 16 := ⟨(v.val+s.B-1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  let nextOwner : Fin 16 := ⟨(v.val+1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  have hp : prev = previous := by
    apply Fin.ext
    simpa [prev,previous,v,owner,twoCoreBoundaryOwner] using previousValue hB i
  have hn : following = nextOwner := by
    apply Fin.ext
    simpa [following,nextOwner,v,owner,twoCoreBoundaryOwner] using (finRotate_val i)
  have hends := s.boundary_link_endpoints v hvB
  change (xs.head? = some previous ∧ xs.getLast? = some nextOwner) ∨
    (xs.head? = some nextOwner ∧ xs.getLast? = some previous) at hends
  rw [←hp,←hn] at hends
  have hhead (y : Fin 16) (h : xs.head? = some y) : xs[0]'(by omega) = y := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hlast (y : Fin 16) (h : xs.getLast? = some y) : xs[xs.length-1]'(by omega) = y := by
    have hne : xs ≠ [] := by intro he; simp [he] at hlen
    rw [List.getLast?_eq_some_getLast hne] at h
    simpa [List.getLast_eq_getElem] using Option.some.inj h
  have hend :
      (xs[0]'(by omega) = prev ∧ xs[xs.length-1]'(by omega) = following) ∨
      (xs[0]'(by omega) = following ∧ xs[xs.length-1]'(by omega) = prev) := by
    rcases hends with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact Or.inl ⟨hhead prev h0,hlast following h1⟩
    · exact Or.inr ⟨hhead following h0,hlast prev h1⟩
  let x := xs[k]'hk
  by_contra hinner
  change ¬ s.B ≤ x.val at hinner
  have hxB : x.val < s.B := by omega
  have hx : x ∈ s.link (owner i) := by
    change xs[k]'hk ∈ xs
    exact List.getElem_mem hk
  have hnear := twoCore_outer_neighbor_at_link_end ρ s hno3 i x hxB hx
  change x = prev ∨ x = following ∨
      (x,prev) ∈ xs.zip xs.tail ∨ (prev,x) ∈ xs.zip xs.tail ∨
      (x,following) ∈ xs.zip xs.tail ∨ (following,x) ∈ xs.zip xs.tail at hnear
  have hrelative : x = xs[0]'(by omega) ∨ x = xs[xs.length-1]'(by omega) ∨
      (x,xs[0]'(by omega)) ∈ xs.zip xs.tail ∨
      (xs[0]'(by omega),x) ∈ xs.zip xs.tail ∨
      (x,xs[xs.length-1]'(by omega)) ∈ xs.zip xs.tail ∨
      (xs[xs.length-1]'(by omega),x) ∈ xs.zip xs.tail := by
    rcases hend with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [h0,h1]
      exact hnear
    · rw [h0,h1]
      tauto
  rcases hrelative with h0 | h1 | hpair
  · have he : k = 0 := (s.link_nodup v).getElem_inj_iff.mp h0
    omega
  · have he : k = xs.length-1 := (s.link_nodup v).getElem_inj_iff.mp h1
    omega
  · have hpos := Geometry.FiniteComplex.FinitePathInner.adjacent_to_endpoint_position xs
      (s.link_nodup v) hlen k hk (by
        rcases hpair with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h)))
    omega

end
end DiskCovering.N16.Lower.Classification
