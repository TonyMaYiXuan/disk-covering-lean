module

public import DiskCovering.N16.Lower.Classification.TwoCoreEarElimination

@[expose] public section

/-! Consequences of the five-core ear exclusion for actual boundary faces. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem twoCore_face_members_adjacent (ρ : ℝ) (s : TwoCoreInput ρ)
    (f : VoronoiFace s.centers) (a b : Fin 16) (hne : a ≠ b)
    (ha : a ∈ f.val) (hb : b ∈ f.val) :
    (actualLinkSkeleton s.centers).Adj a b := by
  have ha' : ∃ p : Fin 3, f.labels p = a := by
    rcases (f.mem_iff_labels a).mp ha with h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  have hb' : ∃ q : Fin 3, f.labels q = b := by
    rcases (f.mem_iff_labels b).mp hb with h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  obtain ⟨p,hp⟩ := ha'
  obtain ⟨q,hq⟩ := hb'
  have hpq : p ≠ q := by intro h; apply hne; rw [←hp,←hq,h]
  rw [←hp,←hq]
  exact f.edge_is_voronoi_adjacent s.general_position.no_three p q hpq

theorem twoCore_B11_no_BBB (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11)
    (f : VoronoiFace s.centers) : ¬ ∀ x ∈ f.val, x.val < s.B := by
  intro hf
  have hI : 5 = s.I := by rcases s.counts with h | h <;> omega
  obtain ⟨c⟩ := twoCore_supported_cycle ρ s 5 hI
  obtain ⟨start,hface⟩ := twoCore_BBB_face_is_ear ρ s (twoCore_no_three_step_chord ρ s) f hf
  let a := twoCoreOwnerAfter ρ s start 0
  let b := twoCoreOwnerAfter ρ s start 2
  have ha : a ∈ f.val := by rw [hface]; simp [a]
  have hb : b ∈ f.val := by rw [hface]; simp [b]
  have hne : a ≠ b := twoCoreOwnerAfter_ne ρ s start (a := 0) (b := 2)
    (by omega) (by omega) (by decide)
  exact c.five_no_outer_ear hB start (twoCore_face_members_adjacent ρ s f a b hne ha hb)

/-- On the actual B11 boundary, there are no nonconsecutive BB edges. -/
theorem twoCore_B11_BB_is_boundary (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11)
    (a b : Fin s.B)
    (hedge : (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s a)
      (twoCoreBoundaryOwner ρ s b)) : IsBoundaryEdge s.B a.val b.val := by
  by_contra hn
  obtain ⟨start,_,hdir,_⟩ := twoCore_actual_BB_chord_is_ear_unconditional ρ s a b hedge hn
  have hI : 5 = s.I := by rcases s.counts with h | h <;> omega
  obtain ⟨c⟩ := twoCore_supported_cycle ρ s 5 hI
  rcases hdir with ⟨hs,hend⟩ | ⟨hs,hend⟩
  · subst start
    apply c.five_no_outer_ear hB a
    simpa [twoCoreOwnerAfter,hend] using hedge
  · subst start
    apply c.five_no_outer_ear hB b
    simpa [twoCoreOwnerAfter,hend] using hedge.symm

/-- Every original B11 boundary edge has its unique actual BBI row. -/
theorem twoCore_B11_boundary_unique_BBI (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11)
    (i : Fin s.B) :
    ∃! h : Fin s.faces.length, ∃ x : Fin 16, s.B ≤ x.val ∧
      faceVertices (s.faces.get h) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,x.val} := by
  apply twoCore_boundary_edge_unique_BBI ρ s i
  intro f _ _
  exact twoCore_B11_no_BBB ρ s hB f

/-- The inner label on each B11 boundary edge is selected from the original
inner bijection, and the row is the original indexed actual face. -/
theorem twoCore_B11_boundary_word (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11)
    (hI : 5 = s.I) :
    ∃ (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length),
      ∀ i, faceVertices (s.faces.get (row i)) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
          (twoCoreInnerSite ρ s 5 hI (word i)).val} := by
  classical
  have hlocal (i : Fin s.B) : ∃ (h : Fin s.faces.length) (j : Fin 5),
      faceVertices (s.faces.get h) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
          (twoCoreInnerSite ρ s 5 hI j).val} := by
    obtain ⟨h,⟨x,hx,hface⟩,_⟩ := twoCore_B11_boundary_unique_BBI ρ s hB i
    have hinner : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers x q := by
      intro howner
      have hh := (s.boundary_owners x).mp howner
      omega
    obtain ⟨j,hj⟩ := twoCoreInnerSite_covers ρ s 5 hI x hinner
    refine ⟨h,j,?_⟩
    simpa [hj] using hface
  choose row word hrow using hlocal
  exact ⟨word,row,hrow⟩

/-- No original face row of a B11 input consists only of boundary sites. -/
theorem twoCore_B11_no_BBB_row (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11)
    (h : Fin s.faces.length) :
    ¬ ∀ x ∈ faceVertices (s.faces.get h), x < s.B := by
  let row := s.faces.get h
  have hmem : row ∈ s.faces := List.get_mem s.faces h
  have hactual : ActualFace s.centers row := (s.faces_complete row).mp hmem
  have hcanon := s.faces_canonical row hmem
  let f : VoronoiFace s.centers := ⟨rowSites row,actualFace_sites_mem hactual⟩
  have hf (x : Fin 16) : x ∈ f.val ↔ x.val ∈ faceVertices row :=
    rowSites_mem_iff row (by omega) (by omega) hcanon.2.2 x
  intro hall
  apply twoCore_B11_no_BBB ρ s hB f
  intro x hx
  exact hall x.val ((hf x).mp hx)

/-- On B11, the only boundary neighbors in an owner's actual link are
the previous and next boundary owners. -/
theorem twoCore_B11_outer_link_neighbors (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 11) (i : Fin s.B) (x : Fin 16) (hxB : x.val < s.B)
    (hx : x ∈ s.link (twoCoreBoundaryOwner ρ s i)) :
    x = twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i) ∨
      x = twoCoreBoundaryOwner ρ s (finRotate s.B i) := by
  classical
  let v := twoCoreBoundaryOwner ρ s i
  let prev := twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i)
  let following := twoCoreBoundaryOwner ρ s (finRotate s.B i)
  have hvB : v.val < s.B := i.isLt
  have hpB : prev.val < s.B := ((finRotate s.B).symm i).isLt
  have hnB : following.val < s.B := (finRotate s.B i).isLt
  have hbad (a b : Fin 16) (ha : a.val < s.B) (hb : b.val < s.B)
      (hpair : (a,b) ∈ (s.link v).zip (s.link v).tail) : False := by
    obtain ⟨h,hface⟩ := twoCore_boundary_link_pair_face ρ s v a b hvB hpair
    apply twoCore_B11_no_BBB_row ρ s hB h
    rw [hface]
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hnear := twoCore_outer_neighbor_at_link_end ρ s (twoCore_no_three_step_chord ρ s)
    i x hxB hx
  change x = prev ∨ x = following ∨
    (x,prev) ∈ (s.link v).zip (s.link v).tail ∨
    (prev,x) ∈ (s.link v).zip (s.link v).tail ∨
    (x,following) ∈ (s.link v).zip (s.link v).tail ∨
    (following,x) ∈ (s.link v).zip (s.link v).tail at hnear
  rcases hnear with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hbad x prev hxB hpB h)
  · exact False.elim (hbad prev x hpB hxB h)
  · exact False.elim (hbad x following hxB hnB h)
  · exact False.elim (hbad following x hnB hxB h)

private theorem previousValue11B11 : ∀ i : Fin 11,
    ((finRotate 11).symm i).val = (i.val+11-1)%11 := by decide +kernel

private theorem previousValueB11 {B : ℕ} (hB : B = 11) (i : Fin B) :
    ((finRotate B).symm i).val = (i.val+B-1)%B := by
  subst B
  exact previousValue11B11 i

theorem twoCore_B11_link_endpoints (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 11) (i : Fin s.B) :
    let v := twoCoreBoundaryOwner ρ s i
    let xs := s.link v
    let hlen : 2 ≤ xs.length := s.boundary_link_length v i.isLt
    let hpos : 0 < xs.length := lt_of_lt_of_le (by decide : 0 < 2) hlen
    let prev := twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i)
    let following := twoCoreBoundaryOwner ρ s (finRotate s.B i)
    (xs[0]'hpos = prev ∧ xs[xs.length-1]'(Nat.sub_lt hpos (by decide)) = following) ∨
      (xs[0]'hpos = following ∧ xs[xs.length-1]'(Nat.sub_lt hpos (by decide)) = prev) := by
  classical
  let v := twoCoreBoundaryOwner ρ s i
  let xs := s.link v
  let prev := twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i)
  let following := twoCoreBoundaryOwner ρ s (finRotate s.B i)
  have hvB : v.val < s.B := i.isLt
  have hlen : 2 ≤ xs.length := s.boundary_link_length v hvB
  let previous : Fin 16 := ⟨(v.val+s.B-1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  let nextOwner : Fin 16 := ⟨(v.val+1)%s.B,
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) s.boundary_le⟩
  have hp : prev = previous := by
    apply Fin.ext
    simpa [prev,previous,v,twoCoreBoundaryOwner] using previousValueB11 hB i
  have hn : following = nextOwner := by
    apply Fin.ext
    simpa [following,nextOwner,v,twoCoreBoundaryOwner] using finRotate_val i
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
  rcases hends with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact Or.inl ⟨hhead prev h0,hlast following h1⟩
  · exact Or.inr ⟨hhead following h0,hlast prev h1⟩

/-- Every non-endpoint of an original B11 boundary link is an inner site. -/
theorem twoCore_B11_link_middle_inner (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 11) (i : Fin s.B) (k : ℕ)
    (hk : k < (s.link (twoCoreBoundaryOwner ρ s i)).length)
    (hk0 : 0 < k) (hk1 : k+1 < (s.link (twoCoreBoundaryOwner ρ s i)).length) :
    s.B ≤ ((s.link (twoCoreBoundaryOwner ρ s i))[k]'hk).val := by
  classical
  let v := twoCoreBoundaryOwner ρ s i
  let xs := s.link v
  let prev := twoCoreBoundaryOwner ρ s ((finRotate s.B).symm i)
  let following := twoCoreBoundaryOwner ρ s (finRotate s.B i)
  have hvB : v.val < s.B := i.isLt
  have hlen : 2 ≤ xs.length := s.boundary_link_length v hvB
  have hend := twoCore_B11_link_endpoints ρ s hB i
  change (xs[0]'(by omega) = prev ∧ xs[xs.length-1]'(by omega) = following) ∨
      (xs[0]'(by omega) = following ∧ xs[xs.length-1]'(by omega) = prev) at hend
  let x := xs[k]'hk
  by_contra hinner
  change ¬ s.B ≤ x.val at hinner
  have hxB : x.val < s.B := Nat.lt_of_not_ge hinner
  have hx : x ∈ s.link v := List.getElem_mem hk
  have hnear := twoCore_B11_outer_link_neighbors ρ s hB i x hxB hx
  change x = prev ∨ x = following at hnear
  have hxend : x = xs[0]'(by omega) ∨ x = xs[xs.length-1]'(by omega) := by
    rcases hend with ⟨h0,hL⟩ | ⟨h0,hL⟩ <;> rcases hnear with he | he
    · exact Or.inl (he.trans h0.symm)
    · exact Or.inr (he.trans hL.symm)
    · exact Or.inr (he.trans hL.symm)
    · exact Or.inl (he.trans h0.symm)
  rcases hxend with he | he
  · have he' : xs[k]'hk = xs[0]'(by omega) := by simpa [x] using he
    have hindex : k = 0 := (s.link_nodup v).getElem_inj_iff.mp he'
    omega
  · have he' : xs[k]'hk = xs[xs.length-1]'(by omega) := by simpa [x] using he
    have hindex : k = xs.length-1 := (s.link_nodup v).getElem_inj_iff.mp he'
    change k+1 < xs.length at hk1
    omega

end
end DiskCovering.N16.Lower.Classification
