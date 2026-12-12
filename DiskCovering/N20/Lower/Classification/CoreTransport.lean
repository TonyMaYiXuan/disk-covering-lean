module

public import DiskCovering.N20.Lower.Classification.CoreData
public import DiskCovering.Basic

@[expose] public section

/-!
Semantic transport for the actual 36 core face tables.  The vertex and face
maps are proved bijective, and every real rod witness is carried along with
the same radius.  The source is any complete CorePresentation and any real
realization of its full face table; the conclusion is not just a canonical
code or an equality of counts.
-/

namespace DiskCovering.N20.Lower.Classification.CoreTransport

open DiskCovering.N20.Lower.Classification.CoreEnumeration

def vertexCount (c : Catalogue) : ℕ := c.circle + if c.deep then 1 else 0

/-- A finite check on the actual label maps, independent of real positions. -/
def permutationCheck (c : Catalogue) : Bool :=
  decide (∀ shift : Fin c.circle, ∀ reflected : Bool,
    (∀ v : Fin (vertexCount c),
      vertexMap c.circle shift.val reflected v.val < vertexCount c) ∧
    Function.Injective (fun v : Fin (vertexCount c) =>
      vertexMap c.circle shift.val reflected v.val))

private theorem map_injective {k : Nat} (hk : k = 6 ∨ k = 7 ∨ k = 8)
    (shift : Nat) (reflected : Bool) : Function.Injective (vertexMap k shift reflected) := by
  intro v w he
  rcases hk with rfl | rfl | rfl <;> cases reflected <;>
    simp only [vertexMap, Bool.false_eq_true, ite_false, ite_true] at he <;>
    split_ifs at he <;> omega

theorem actual_permutation_check (i : Fin 5) :
    permutationCheck (DiskCovering.N20.Lower.Classification.CoreData.actual i) = true := by
  unfold permutationCheck
  apply decide_eq_true
  intro shift reflected
  have hk : 0 < (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle := Nat.zero_lt_of_lt shift.isLt
  constructor
  · intro v
    by_cases h : v.val < (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle
    · have hbound : (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle ≤ vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i) := by
        unfold vertexCount
        omega
      cases reflected <;> simp only [vertexMap, h, ite_true, Bool.false_eq_true, 
        ite_false] <;> exact (Nat.mod_lt _ hk).trans_le hbound
    · simp [vertexMap, h]
  · intro v w he
    exact Fin.ext (map_injective (DiskCovering.N20.Lower.Classification.CoreData.circle_cases i) shift.val reflected he)

theorem permutation_sound {c : Catalogue} (hc : permutationCheck c = true)
    (shift : Fin c.circle) (reflected : Bool) :
    (∀ v : Fin (vertexCount c),
      vertexMap c.circle shift.val reflected v.val < vertexCount c) ∧
    Function.Injective (fun v : Fin (vertexCount c) =>
      vertexMap c.circle shift.val reflected v.val) :=
  by
    unfold permutationCheck at hc
    exact of_decide_eq_true hc shift reflected

noncomputable def centerEquiv {c : Catalogue} (hc : permutationCheck c = true)
    (shift : Fin c.circle) (reflected : Bool) :
    Fin (vertexCount c) ≃ Fin (vertexCount c) := by
  let h := permutation_sound hc shift reflected
  let f : Fin (vertexCount c) → Fin (vertexCount c) :=
    fun v => ⟨vertexMap c.circle shift.val reflected v.val,h.1 v⟩
  have hf : Function.Injective f := by
    intro v w he
    exact h.2 (congrArg Fin.val he)
  exact Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩

@[simp] theorem centerEquiv_val {c : Catalogue} (hc : permutationCheck c = true)
    (shift : Fin c.circle) (reflected : Bool) (v : Fin (vertexCount c)) :
    (centerEquiv hc shift reflected v).val =
      vertexMap c.circle shift.val reflected v.val := rfl

def faceMap {c : Catalogue} {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G) : F → G :=
  fun f => ⟨f.val.image (vertexMap c.circle shift.val reflected),by
    rw [← hmap]
    exact Finset.mem_image.mpr ⟨f.val,f.property,rfl⟩⟩

theorem faceMap_injective {c : Catalogue} (hc : permutationCheck c = true)
    {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount c)
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G) :
    Function.Injective (faceMap shift reflected hmap) := by
  intro f g hfg
  have hi := (permutation_sound hc shift reflected).2
  have he : f.val.image (vertexMap c.circle shift.val reflected) =
      g.val.image (vertexMap c.circle shift.val reflected) := congrArg Subtype.val hfg
  apply Subtype.ext
  apply Finset.ext
  intro v
  constructor
  · intro hv
    have hv' : vertexMap c.circle shift.val reflected v ∈
        f.val.image (vertexMap c.circle shift.val reflected) :=
      Finset.mem_image.mpr ⟨v,hv,rfl⟩
    rw [he] at hv'
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hv'
    have hlabel : (⟨w,hbounded g.val g.property w hw⟩ : Fin (vertexCount c)) =
        ⟨v,hbounded f.val f.property v hv⟩ := hi hwv
    have hval : w = v := congrArg Fin.val hlabel
    simpa [hval] using hw
  · intro hv
    have hv' : vertexMap c.circle shift.val reflected v ∈
        g.val.image (vertexMap c.circle shift.val reflected) :=
      Finset.mem_image.mpr ⟨v,hv,rfl⟩
    rw [← he] at hv'
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hv'
    have hlabel : (⟨w,hbounded f.val f.property w hw⟩ : Fin (vertexCount c)) =
        ⟨v,hbounded g.val g.property v hv⟩ := hi hwv
    have hval : w = v := congrArg Fin.val hlabel
    simpa [hval] using hw

theorem faceMap_surjective {c : Catalogue} {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G) :
    Function.Surjective (faceMap shift reflected hmap) := by
  intro g
  have hg : g.val ∈ mapComplex c.circle shift.val reflected F := by
    rw [hmap]
    exact g.property
  obtain ⟨f,hf,hfg⟩ := Finset.mem_image.mp hg
  exact ⟨⟨f,hf⟩,Subtype.ext hfg⟩

noncomputable def faceEquiv {c : Catalogue} (hc : permutationCheck c = true)
    {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount c)
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G) : F ≃ G :=
  Equiv.ofBijective (faceMap shift reflected hmap)
    ⟨faceMap_injective hc hbounded shift reflected hmap,
      faceMap_surjective shift reflected hmap⟩

@[simp] theorem faceEquiv_val {c : Catalogue} (hc : permutationCheck c = true)
    {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount c)
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G) (f : F) :
    (faceEquiv hc hbounded shift reflected hmap f).val =
      f.val.image (vertexMap c.circle shift.val reflected) := rfl

/-- Every face has its own common real witness and all its rods. -/
structure Realization (n : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (r : ℝ) where
  center : Fin n → Point
  witness : F → Point
  rod : ∀ f : F, ∀ v : Fin n, v.val ∈ f.val →
    sqDist (witness f) (center v) ≤ r^2

noncomputable def transport {c : Catalogue} (hc : permutationCheck c = true)
    {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount c)
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G)
    {r : ℝ} (x : Realization (vertexCount c) F r) :
    Realization (vertexCount c) G r where
  center := fun v => x.center ((centerEquiv hc shift reflected).symm v)
  witness := fun g => x.witness ((faceEquiv hc hbounded shift reflected hmap).symm g)
  rod := by
    intro g v hv
    let e := centerEquiv hc shift reflected
    let q := faceEquiv hc hbounded shift reflected hmap
    let f : F := q.symm g
    have hfg : q f = g := q.apply_symm_apply g
    have hface : f.val.image (vertexMap c.circle shift.val reflected) = g.val := by
      rw [← faceEquiv_val hc hbounded shift reflected hmap f]
      exact congrArg Subtype.val hfg
    rw [← hface] at hv
    obtain ⟨u,hu,huv⟩ := Finset.mem_image.mp hv
    let u' : Fin (vertexCount c) := ⟨u,hbounded f.val f.property u hu⟩
    have he : e u' = v := by
      apply Fin.ext
      exact huv
    change sqDist (x.witness f) (x.center (e.symm v)) ≤ r^2
    rw [← he,Equiv.symm_apply_apply]
    exact x.rod f u' hu

theorem transport_covers {c : Catalogue} (hc : permutationCheck c = true)
    {F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount c)
    (shift : Fin c.circle) (reflected : Bool)
    (hmap : mapComplex c.circle shift.val reflected F = G)
    {r : ℝ} (x : Realization (vertexCount c) F r)
    (hx : covers (vertexCount c) x.center r) :
    covers (vertexCount c) (transport hc hbounded shift reflected hmap x).center r := by
  refine ⟨hx.1,?_⟩
  intro p hp
  obtain ⟨v,hv⟩ := hx.2 p hp
  refine ⟨centerEquiv hc shift reflected v,?_⟩
  simpa [transport] using hv

/-- Concrete semantic exit of the 36-core enumeration.  It carries the full
real face-witness realization; the same original coordinates are permuted. -/
theorem actual_complete (i : Fin 5) {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {r : ℝ}
    (hF : CorePresentation (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle (DiskCovering.N20.Lower.Classification.CoreData.actual i).deep F)
    (x : Realization (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i)) F r) :
    ∃ G ∈ (DiskCovering.N20.Lower.Classification.CoreData.actual i).representatives,
      ∃ shift : Fin (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle, ∃ reflected : Bool,
        ∃ y : Realization (vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i)) G r,
          mapComplex (DiskCovering.N20.Lower.Classification.CoreData.actual i).circle shift.val reflected F = G ∧
          ∀ v, y.center (centerEquiv (actual_permutation_check i) shift reflected v) =
            x.center v := by
  obtain ⟨hvalid,G,hG,shift,reflected,hmap⟩ := DiskCovering.N20.Lower.Classification.CoreData.complete i hF
  have hbounded : ∀ f ∈ F, ∀ v ∈ f, v < vertexCount (DiskCovering.N20.Lower.Classification.CoreData.actual i) :=
    fun f hf => (hvalid f hf).2
  refine ⟨G,hG,shift,reflected,
    transport (actual_permutation_check i) hbounded shift reflected hmap x,hmap,?_⟩
  intro v
  simp [transport]

end DiskCovering.N20.Lower.Classification.CoreTransport
