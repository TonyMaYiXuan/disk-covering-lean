module

public import DiskCovering.N29.Lower.B18.LowDegree
public import DiskCovering.N29.Lower.B18.Ears
public import DiskCovering.N29.Lower.B18.FanArea
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
meta import DiskCovering.N29.Lower.B18.LowDegree
meta import DiskCovering.N29.Lower.B18.Ears
meta import DiskCovering.N29.Lower.B18.FanArea

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length mem_neighbors neighbors not_self shell shell_lower)
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

/-- A two-faced shell chord, in original physical coordinates. Its two
real witnesses may coincide. No equidistance or orientation choice is
needed for the chord length bound. -/
theorem two_sided_lens {x p z o wi wo : Point} {r b : ℝ} (hr : 0≤r) (hx : length x≤b)
    (high : 0≤length o-b-2*r)
    (xi : sqDist wi x≤r^2) (pi : sqDist wi p≤r^2) (zi : sqDist wi z≤r^2)
    (oo : sqDist wo o≤r^2) (po : sqDist wo p≤r^2) (zo : sqDist wo z≤r^2) :
    sqDist p z + (length o-b-2*r)^2 ≤ 4*r^2 := by
  let m := edgeMidpoint p z
  let u := length (vsub wi m)
  let v := length (vsub wo m)
  have h₁ := midpoint_lens_square pi zi
  have h₂ := midpoint_lens_square po zo
  have h₃ := length_vsub_triangle o wo (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap o wo] at h₃
  have h₄ := length_vsub_triangle wo m (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h₄
  have h₅ := length_vsub_triangle m wi (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap m wi] at h₅
  have h₆ := length_vsub_triangle wi x (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h₆
  have comp : length o-b-2*r≤u+v := by
    dsimp [u,v]; linarith only [h₃,h₄,h₅,h₆,length_le_radius_of_sqDist_le hr oo,
      length_le_radius_of_sqDist_le hr xi,hx]
  have us : u^2=sqDist wi m := length_sq _
  have vs : v^2=sqDist wo m := length_sq _
  have ps : edgeLength p z^2=sqDist p z := length_sq _
  nlinarith only [h₁,h₂,us,vs,ps,pow_le_pow_left₀ high comp 2,sq_nonneg (u-v)]

def insideFace {n : ℕ} {Q O : Finset (Fin n)} {F : FaceSet n} (P : ShellPatch O Q F)
    (x : Fin n) (i : Fin P.size) : Finset (Fin n) :=
  {x,P.vertices i,P.vertices (finRotate P.size i)}

theorem starFaces_injective {n m : ℕ} (v : Fin m ↪ Fin n) {x : Fin n}
    (hs : m=10) (xv : ∀ i,v i≠x) :
    Function.Injective (fun i => ({x,v i,v (finRotate m i)}:Finset (Fin n))) := by
  have distinct : ∀ i j : Fin m,
      ({i,finRotate m i}:Finset (Fin m))={j,finRotate m j} → i=j := by rw [hs]; native_decide
  intro i j h
  have erase (k) : (({x,v k,v (finRotate m k)}:Finset (Fin n))).erase x = {v k,v (finRotate m k)} := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨nne,rfl|h⟩
      · exact (nne rfl).elim
      · exact h
    · rintro (rfl|rfl)
      · exact ⟨xv _,Or.inr (Or.inl rfl)⟩
      · exact ⟨xv _,Or.inr (Or.inr rfl)⟩
  have h' := congrArg (fun f : Finset (Fin n) => f.erase x) h
  simp only [erase] at h'
  apply distinct i j
  apply Finset.image_injective v.injective
  simpa only [Finset.image_insert,Finset.image_singleton] using h'

theorem insideFace_injective {n : ℕ} {Q O : Finset (Fin n)} {F : FaceSet n} (P : ShellPatch O Q F)
    {x : Fin n} (hs : P.size=10) (xv : ∀ i,P.vertices i≠x) :
    Function.Injective (insideFace P x) := starFaces_injective P.vertices hs xv

/-- Actual shell and owner identities of a full ten-star. The conclusions
about faces and all paired chords are evaluated on the same original
diagram, at the same physical centres and radius. -/
theorem ten_star {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) :
    let S := shell Q (positiveOwners d) D.labels.1
    ∃ x,Q \ S={x} ∧ OneDeep d r x ∧ ((neighbors D.labels.1 x).card=10 →
      neighbors D.labels.1 x=S ∧
      Finset.univ.image (insideFace P x)=onBlock D.labels.1 Q ∧
      ∀ i, length (d (P.vertices i))≤7*r-1 ∧
        sqDist (d (P.vertices i)) (d (P.vertices (finRotate P.size i))) +
          (length (d (P.supporter i))-(5*r-1)-2*r)^2≤4*r^2) := by
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  have hS : S.card=10 := P.size_eq.symm.trans hs
  have hq := A.shell_lt
  change S.card<Q.card at hq
  have hbudget := A.attachment_budget.1
  have hQ : Q.card=11 := by omega
  have all := all_labels A hn hb hQ
  have sub : S⊆Q := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (Q \ S).card=1 by omega)
  have xmem : x∈Q \ S := by rw [hx]; simp
  obtain ⟨hxQ,hxS⟩ := Finset.mem_sdiff.mp xmem
  have part (i : Fin n) : i∈Q ∨ i∈O :=
    Finset.mem_union.mp (show i∈Q ∪ positiveOwners d by rw [all]; exact Finset.mem_univ i)
  have toS (i : Fin n) (hi : i∈Q) (ne : i≠x) : i∈S := by
    by_contra bad
    have h : i∈Q \ S := Finset.mem_sdiff.mpr ⟨hi,bad⟩
    exact ne (Finset.mem_singleton.mp (hx ▸ h))
  have sole := original_one_deep L.covering hu (j:=x) (fun i ne => (part i).elim
    (fun h => Or.inr (shell_lower D L.covering W (toS i h ne)))
    (fun h => Or.inl (W.positive_touch h)))
  refine ⟨x,hx,sole,?_⟩
  intro degree
  have hnbr : neighbors D.labels.1 x=S := by
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro i hi
    rcases part i with h|h
    · exact toS i h (fun he => not_self _ _ (he ▸ hi))
    · exact (hxS (Finset.mem_filter.mpr ⟨hxQ,i,h,mem_neighbors.mp hi⟩)).elim
  have sv (i : Fin P.size) : P.vertices i∈S := by
    change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  have xv (i : Fin P.size) : P.vertices i≠x := fun h => hxS (h ▸ sv i)
  have xadj (i : Fin P.size) : P.vertices i∈neighbors D.labels.1 x := hnbr.symm ▸ sv i
  have ne : ∀ i : Fin P.size,i≠finRotate P.size i := by rw [hs]; native_decide
  have inside (i) : insideFace P x i∈onBlock D.labels.1 Q := by
    apply Finset.mem_filter.mpr
    refine ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.original_three D (xadj i) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.adjacent_of_face (P.outside i) (P.vertices.injective.ne (ne i))
      (by simp) (by simp)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.neighbor_symm (xadj _)),?_⟩
    intro k hk
    simp only [insideFace,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact hxQ
    · exact sub (sv _)
    · exact sub (sv _)
  have inj := insideFace_injective P hs xv
  have faces : Finset.univ.image (insideFace P x)=onBlock D.labels.1 Q := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr (fun i _ => inside i)
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
      have h := P.face_count; omega
  refine ⟨hnbr,faces,fun i => ?_⟩
  let a := P.vertices i
  let b := P.vertices (finRotate P.size i)
  let o := P.supporter i
  have dist := edge_length D L.covering (xadj i)
  have ht := length_vsub_triangle (d a) (d x) (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d a) (d x)] at ht
  refine ⟨by dsimp [a] at ht; linarith [sole.eccentricity],?_⟩
  obtain ⟨wi,_,insideR⟩ := D.face_rods L.covering (Finset.mem_filter.mp (inside i)).1
  obtain ⟨wo,_,outsideR⟩ := D.face_rods L.covering (P.outside i)
  have lower := DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 o (W.positive_touch (P.genuine_owner i))
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  apply two_sided_lens L.covering.1 sole.eccentricity (by dsimp [o] at lower; linarith)
    (wi:=wi) (wo:=wo)
  · rw [sqDist_swap]; exact (insideR x (by simp [insideFace])).1
  · rw [sqDist_swap]; exact (insideR _ (by simp [insideFace])).1
  · rw [sqDist_swap]; exact (insideR _ (by simp [insideFace])).1
  · rw [sqDist_swap]; exact (outsideR _ (by simp)).1
  · rw [sqDist_swap]; exact (outsideR _ (by simp)).1
  · rw [sqDist_swap]; exact (outsideR _ (by simp)).1

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
