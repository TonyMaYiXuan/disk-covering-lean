module

public import DiskCovering.N16.Lower.Classification.TwoCoreB12Layout
public import DiskCovering.N16.Lower.Classification.FanSourceRows
public import DiskCovering.N16.Lower.Classification.FanB12Retained

@[expose] public section

/-! Restore the explicit B12 face formula into the original indexed rows. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

private theorem b12CoreFace_template : ∀ (rev : Bool) (i : Fin 2),
    ({b12CoreLabel rev 0,
      b12CoreLabel rev ⟨i.val+1,by omega⟩,
      b12CoreLabel rev ⟨i.val+2,by omega⟩} : Finset (Fin 4)) ∈
      ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 4))) := by
  decide +kernel

private theorem b12_core_face_rows (ρ : ℝ) (s : TwoCoreInput ρ) (hn : 4 = s.I)
    (rev : Bool) (i : Fin 2) :
    let v := twoCoreInnerSite ρ s 4 hn ∘ b12CoreLabel rev
    ∃ h : Fin s.faces.length,
      faceVertices (s.faces.get h) = {(v 0).val,(v ⟨i.val+1,by omega⟩).val,
        (v ⟨i.val+2,by omega⟩).val} := by
  classical
  let u := twoCoreInnerSite ρ s 4 hn
  let v := u ∘ b12CoreLabel rev
  have hf := Finset.mem_image_of_mem (f := fun a : Finset (Fin 4) => a.image u)
    (b12CoreFace_template rev i)
  have hfan := twoCore_inner_sites_fan ρ s 4 hn (by decide)
  change (innerVoronoiFaces s.centers).image Subtype.val =
    ({{u 0,u 1,u 2},{u 0,u 2,u 3}} : Finset (Finset (Fin 16))) at hfan
  have hm : ({v 0,v ⟨i.val+1,by omega⟩,v ⟨i.val+2,by omega⟩} : Finset (Fin 16)) ∈
      (innerVoronoiFaces s.centers).image Subtype.val := by
    rw [hfan]
    simpa only [Finset.image_insert,Finset.image_singleton,v,Function.comp_apply] using hf
  obtain ⟨f,_,hfv⟩ := Finset.mem_image.mp hm
  obtain ⟨h,_,hr⟩ := twoCore_actual_face_row_values ρ s f
  rw [hfv] at hr
  exact ⟨h,by simpa [v,u] using hr⟩

private theorem b12_mapped_face (site : ℕ → Fin 16) (a b c : ℕ)
    (ρ : ℝ) (s : TwoCoreInput ρ) (h : Fin s.faces.length)
    (hface : faceVertices (s.faces.get h) = {(site a).val,(site b).val,(site c).val}) :
    ∀ v ∈ faceVertices (a,b,c), (site v).val ∈ faceVertices (s.faces.get h) := by
  classical
  intro v hv
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hv
  rw [hface]
  rcases hv with rfl | rfl | rfl <;> simp

/-- All four families in the finite B12 formula are witnessed in the
original face table. The same original outer rotation acts on every row. -/
private theorem twoCore_B12_restore_rows (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear)
    (first : Fin (b12ActiveCount ear)) (rev : Bool)
    (ordered : Fin (b12ActiveCount ear) → Fin 4)
    (row : Fin (b12ActiveCount ear) → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(b12Active ear ((finRotate _)^[i.val] first)).val,
        (b12Active ear (finRotate _ ((finRotate _)^[i.val] first))).val,
        (twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev (ordered i))).val})
    (hmono : Monotone ordered)
    (hguard : ∀ j : Fin 4, c.guardIndex (b12CoreEdge rev j) = Fin.cast hB.symm
      (b12Active ear ((finRotate _)^[orderedWordPrefix ordered (j.val+1) %
        b12ActiveCount ear] first))) :
    let key : FanKey := ⟨12,b12LayoutMask ear first,fanRunLengths ordered⟩
    let a := Fin.cast hB.symm (b12Active ear first)
    ∃ site : ℕ → Fin 16,
      (∀ i < s.B, (site i).val = (a.val+i)%s.B) ∧
      ∀ f ∈ fanFaces key, ∃ h : Fin s.faces.length,
        ∀ v ∈ faceVertices f, (site v).val ∈ faceVertices (s.faces.get h) := by
  classical
  let m := b12ActiveCount ear
  let rot := finRotate m
  let outer := b12LayoutOwners ear first
  let outerAt := fun n : ℕ => fanGet outer (n%outer.length)
  let a := b12Active ear first
  let label := b12CoreLabel rev
  let inner := twoCoreInnerSite ρ s 4 hn ∘ label
  let site : ℕ → Fin 16 := fun v =>
    if v < 12 then ⟨(a.val+v)%12,lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
    else inner ⟨(v-12)%4,by omega⟩
  let fan := fanRunLengths ordered
  let key : FanKey := ⟨12,b12LayoutMask ear first,fan⟩
  have houter (v : ℕ) (hv : v < 12) : (site v).val = (a.val+v)%12 := by
    simp [site,hv]
  have hinner (v : Fin 4) : site (12+v.val) = inner v := by
    unfold site
    rw [ite_eq_right (by omega)]
    congr 1
    apply Fin.ext
    exact (congrArg (fun n : ℕ => n%4) (Nat.add_sub_cancel_left 12 v.val)).trans
      (Nat.mod_eq_of_lt v.isLt)
  have hm : 0 < m := b12ActiveCount_pos ear
  have hat (n : ℕ) : (site (outerAt n)).val =
      (b12Active ear ((rot : Fin m → Fin m)^[n%m] first)).val := by
    have hlen : outer.length = m := b12LayoutOwners_length ear first
    have hi : n%outer.length < outer.length := Nat.mod_lt _ (by omega)
    have hv : outerAt n < 12 := by
      have hmem : outerAt n ∈ outer := by
        simp only [outerAt,fanGet,List.getElem?_eq_getElem hi,Option.getD_some]
        exact List.getElem_mem hi
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
    rw [houter _ hv]
    have he := b12LayoutOwners_at ear first (⟨n%m,Nat.mod_lt _ hm⟩ : Fin m)
    simpa only [outerAt,hlen,a,outer,rot] using he
  refine ⟨site,fun i hi => by simpa [a,hB] using houter i (by omega),?_⟩
  intro f hf
  change f ∈
    ((List.range 2).map fun j => (12,12+j+1,12+j+2)) ++
      (((List.range 12).filter fun v => (b12LayoutMask ear first / 2^v)%2 == 1).map
        fun v => ((v+12-1)%12,v,(v+1)%12)) ++
      ((List.range 4).flatMap fun j =>
        let start := (fan.take j).sum
        let count := fanGet fan j
        ((List.range count).map fun h => (outerAt (start+h),outerAt (start+h+1),12+j)) ++
          [(outerAt (start+count),12+j,12+((j+1)%4))]) at hf
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range,List.mem_singleton] at hf
  rcases hf with (⟨j,hj,rfl⟩ | ⟨v,hv,rfl⟩) | ⟨j,hj,hf⟩
  · let j' : Fin 2 := ⟨j,hj⟩
    obtain ⟨h,hr⟩ := b12_core_face_rows ρ s hn rev j'
    refine ⟨h,b12_mapped_face site _ _ _ ρ s h ?_⟩
    let j₁ : Fin 4 := ⟨j+1,by omega⟩
    let j₂ : Fin 4 := ⟨j+2,by omega⟩
    have h₁ : 12+j+1 = 12+j₁.val := by dsimp [j₁]; omega
    have h₂ : 12+j+2 = 12+j₂.val := by dsimp [j₂]; omega
    have h₀ : site 12 = inner 0 := by
      simpa only [Fin.val_zero,Nat.add_zero] using hinner 0
    rw [h₁,h₂,h₀,hinner j₁,hinner j₂]
    exact hr
  · cases ear with
    | none =>
      rw [b12LayoutEarLabels_none first] at hv
      contradiction
    | some e =>
      rw [b12LayoutEarLabels_some e first,List.mem_singleton] at hv
      subst v
      let t := (b12RelativeTip e first).val
      obtain ⟨h,_,hr⟩ := twoCoreShort_BBB_row2 ρ s (Fin.cast hB.symm e) hear
      refine ⟨h,b12_mapped_face site _ _ _ ρ s h ?_⟩
      have he := b12LayoutEar_rotate e first
      rw [houter _ (by omega),houter _ (b12RelativeTip e first).isLt,
        houter _ (by omega),he.1,he.2.1,he.2.2]
      have hcast (k : ℕ) : twoCoreOwnerAfter ρ s (Fin.cast hB.symm e) k =
          twoCoreBoundaryOwner ρ s (Fin.cast hB.symm ((finRotate 12)^[k] e)) := by
        unfold twoCoreOwnerAfter
        congr 1
        apply Fin.ext
        simp only [finRotate_iterate_val,Fin.val_cast,hB]
      simpa only [hcast,twoCoreBoundaryOwner,Fin.val_cast,Function.iterate_zero_apply,
        Function.iterate_one] using hr
  · let j' : Fin 4 := ⟨j,hj⟩
    let p := orderedWordPrefix ordered j
    let q := orderedWordPrefix ordered (j+1)
    have hpre : (fan.take j).sum = p := fanRunLengths_take_sum ordered j (by omega)
    have hcount : fanGet fan j = q-p := fanRunLengths_at ordered j'
    rw [hpre,hcount] at hf
    have hq : q ≤ m :=
      (orderedWordPrefix_mono ordered (show j+1 ≤ 4 by omega)).trans_eq
        (orderedWordPrefix_ends ordered).2
    rcases hf with ⟨k,hk,rfl⟩ | rfl
    · let i : Fin m := ⟨p+k,by omega⟩
      have hw : ordered i = j' := (orderedWord_at_run hmono i j').mpr
        ⟨by change p ≤ p+k; omega,by change p+k < q; omega⟩
      have hi : (p+k)%m = i.val := Nat.mod_eq_of_lt i.isLt
      have hs : (rot : Fin m → Fin m)^[(p+k+1)%m] first =
          rot ((rot : Fin m → Fin m)^[i.val] first) := by
        apply Fin.ext
        simp only [i,rot,finRotate_iterate_val,finRotate_val,Nat.add_mod_mod,Nat.mod_add_mod]
        congr 1
      refine ⟨row i,b12_mapped_face site _ _ _ ρ s (row i) ?_⟩
      rw [hat,hat,hi,hs,hinner j']
      simpa [hw,inner,label,rot] using hrow i
    · have hpq : p ≤ q := orderedWordPrefix_mono ordered (by omega)
      have hsum : p+(q-p) = q := by omega
      have hg := hguard j'
      have hsite0 : (site (outerAt (p+(q-p)))).val = (c.guardIndex (b12CoreEdge rev j')).val := by
        rw [hat,hsum,hg]; rfl
      have hs : ((⟨(j+1)%4,by omega⟩ : Fin 4)) = finRotate 4 j' :=
        Fin.ext (finRotate_val j').symm
      have hshape := c.face_eq (b12CoreEdge rev j')
      have hedge := b12CoreEdge_ends rev j'
      refine ⟨c.face (b12CoreEdge rev j'),b12_mapped_face site _ _ _ ρ s _ ?_⟩
      rw [hsite0,hinner j',hinner ⟨(j+1)%4,by omega⟩,hs,hshape]
      rcases Sym2.eq_iff.mp hedge with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · rw [h₁,h₀]; rfl
      · rw [h₁,h₀]
        ext v
        simp [inner,label,TwoCoreSupportedCycle.guardIndex,or_assoc,or_comm]

/-- B12 supplies a member of the original 182-key domain and a source of
its rods on the actual boundary circle and actual original face table. -/
theorem b12_fan_source (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12) :
    ∃ (key : FanKey) (source : ℕ → ℕ) (start : ℕ),
      key ∈ fanDomain ∧ key.boundary = s.B ∧ start < s.B ∧
      (∀ i < s.B, source i =
        twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i false)) ∧
      (∀ e ∈ auxiliary key.boundary (fanFaces key),
        (source e.1,source e.2) ∈ auxiliary s.B s.faces ∨
        (source e.2,source e.1) ∈ auxiliary s.B s.faces) ∧
      RetainedFanModels key := by
  classical
  have hn : 4 = s.I := by rcases s.counts with h | h <;> omega
  obtain ⟨c⟩ := twoCore_supported_cycle ρ s 4 hn
  obtain ⟨ear,hear⟩ := b12EarSpec_exists ρ s hB
  let m := b12ActiveCount ear
  let rot := finRotate m
  obtain ⟨word,row,hrow⟩ := twoCore_B12_active_rows ρ s hB hn c ear hear
  obtain ⟨rev,first,hmono,hsurj,hstep⟩ := twoCore_B12_ordered_word ρ s hB hn c ear hear word row hrow
  let index (i : Fin m) := (rot : Fin m → Fin m)^[i.val] first
  let ordered (i : Fin m) := b12CoreLabel rev (word (index i))
  let rows (i : Fin m) := row (index i)
  have hrows (i : Fin m) : faceVertices (s.faces.get (rows i)) =
      {(b12Active ear (index i)).val,(b12Active ear (rot (index i))).val,
        (twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev (ordered i))).val} := by
    have hlabel : b12CoreLabel rev (ordered i) = word (index i) :=
      b12CoreLabel_involutive rev _
    simpa only [rows,hlabel,Fin.val_cast,rot] using hrow (index i)
  have hguard (j : Fin 4) : c.guardIndex (b12CoreEdge rev j) = Fin.cast hB.symm
      (b12Active ear ((rot : Fin m → Fin m)^[orderedWordPrefix ordered (j.val+1) % m] first)) := by
    apply twoCore_B12_prefix_guard ρ s hB hn c ear first ordered rev hmono hsurj ?_ j
    intro i k hk edge hi he
    exact hstep i k (b12_ordered_index_next first i k hk) edge hi he
  let fan := fanRunLengths ordered
  have hbound : ∀ x ∈ fan, 2 ≤ x ∧ x ≤ 4 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    let j' : Fin 4 := ⟨j,hj'⟩
    have hs := twoCore_B12_run_bounds ρ s hB hn c ear hear first rev
      ordered rows hrows hmono hsurj hguard j'
    rw [fanRunLengths_at] at hs
    exact hs
  let key : FanKey := ⟨12,b12LayoutMask ear first,fan⟩
  have hkey : key ∈ fanDomain :=
    twoCore_B12_key_mem ρ s hB hn c ear hear first rev ordered hbound hguard
  have hBkey : key.boundary = s.B := hB.symm
  obtain ⟨site,houter,hfaces⟩ :=
    twoCore_B12_restore_rows ρ s hB hn c ear hear first rev ordered rows hrows hmono hguard
  let a := Fin.cast hB.symm (b12Active ear first)
  obtain ⟨source,start,hstart,hanchor,hedge⟩ := fan_source_from_actual_rows ρ s key hBkey a site houter
    (fanDomain_face_vertices_lt key hkey) hfaces
  exact ⟨key,source,start,hkey,hBkey,hstart,hanchor,hedge,
    b12_retained_fan_models ρ s hB key a site houter hfaces⟩

end
end DiskCovering.N16.Lower.Classification
