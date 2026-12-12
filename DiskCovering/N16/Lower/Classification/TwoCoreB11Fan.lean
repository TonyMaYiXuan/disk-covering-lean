module

public import DiskCovering.N16.Lower.Classification.TwoCoreB11Orientation
public import DiskCovering.N16.Lower.Classification.FanRunParameters
public import DiskCovering.N16.Lower.Classification.FanSourceRows
public import DiskCovering.N16.Lower.Classification.TwoCoreNeighborSpan

@[expose] public section

/-! Restore the original B11 rods from the five positive runs. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

private theorem b11_run_upper {ρ : ℝ} {s : TwoCoreInput ρ} (hB : s.B = 11)
    (first : Fin s.B) (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length)
    (hword : Monotone word) (inner : Fin 5 → Fin 16)
    (hrow : ∀ i : Fin s.B, faceVertices (s.faces.get (row i)) =
      {(twoCoreOwnerAfter ρ s ((finRotate s.B)^[i.val] first) 0).val,
        (twoCoreOwnerAfter ρ s ((finRotate s.B)^[i.val] first) 1).val,
        (inner (word i)).val})
    (j : Fin 5) : fanGet (fanRunLengths word) j.val ≤ 3 := by
  let p := orderedWordPrefix word j.val
  let q := orderedWordPrefix word (j.val+1)
  have hq : q ≤ s.B := (orderedWordPrefix_mono word (show j.val+1 ≤ 5 from j.isLt)).trans
    (orderedWordPrefix_ends word).2.le
  by_contra h
  rw [fanRunLengths_at] at h
  change ¬ q-p ≤ 3 at h
  let i₀ : Fin s.B := ⟨p,by omega⟩
  let i₁ : Fin s.B := ⟨p+3,by omega⟩
  let a := (finRotate s.B)^[p] first
  let b := (finRotate s.B)^[p+4] first
  have hw₀ : word i₀ = j := (orderedWord_at_run hword i₀ j).mpr
    ⟨Nat.le_refl _,show p < q by omega⟩
  have hw₁ : word i₁ = j := (orderedWord_at_run hword i₁ j).mpr
    ⟨by change p ≤ p+3; omega,show p+3 < q by omega⟩
  have hnext : next b = (finRotate s.B)^[5] a := by
    have he : finRotate s.B b = (finRotate s.B)^[5] a := by
      change finRotate s.B ((finRotate s.B)^[p+4] first) = (finRotate s.B)^[5] a
      rw [← Function.iterate_succ_apply' (finRotate s.B : Fin s.B → Fin s.B) (p+4) first,
        show (p+4).succ = 5+p by omega,Function.iterate_add_apply]
    rw [← he]
    exact Fin.ext (finRotate_val b).symm
  have hb : twoCoreOwnerAfter ρ s ((finRotate s.B)^[i₁.val] first) 1 =
      twoCoreBoundaryOwner ρ s b := by
    change twoCoreBoundaryOwner ρ s (finRotate s.B ((finRotate s.B)^[p+3] first)) = _
    exact congrArg (twoCoreBoundaryOwner ρ s)
      (Function.iterate_succ_apply' (finRotate s.B : Fin s.B → Fin s.B) (p+3) first).symm
  have ha₀ : a.val ∈ faceVertices (s.faces.get (row i₀)) := by
    rw [hrow i₀,show (twoCoreOwnerAfter ρ s ((finRotate s.B)^[i₀.val] first) 0).val =
      a.val from rfl]
    simp
  have hx₀ : (inner j).val ∈ faceVertices (s.faces.get (row i₀)) := by
    rw [hrow i₀,hw₀]
    simp
  have hb₁ : b.val ∈ faceVertices (s.faces.get (row i₁)) := by
    rw [hrow i₁,hb]
    simp [twoCoreBoundaryOwner]
  have hx₁ : (inner j).val ∈ faceVertices (s.faces.get (row i₁)) := by
    rw [hrow i₁,hw₁]
    simp
  exact twoCore_common_neighbor_not_two_six_gaps ρ s a b (inner j)
    (row i₀) (row i₁) ha₀ hx₀ hb₁ hx₁ true 5 (by decide) (by decide) (by omega) hnext.symm

private theorem b11_core_template : ∀ (rev : Bool) (j : Fin 3),
    ({b11CoreLabel rev 0,b11CoreLabel rev ⟨j.val+1,by omega⟩,
      b11CoreLabel rev ⟨j.val+2,by omega⟩} : Finset (Fin 5)) ∈
        ({{0,1,2},{0,2,3},{0,3,4}} : Finset (Finset (Fin 5))) := by
  decide +kernel

private theorem b11_core_row {ρ : ℝ} (s : TwoCoreInput ρ) (hn : 5 = s.I)
    (rev : Bool) (j : Fin 3) :
    let site := twoCoreInnerSite ρ s 5 hn ∘ b11CoreLabel rev
    ∃ h : Fin s.faces.length, faceVertices (s.faces.get h) =
      {(site 0).val,(site ⟨j.val+1,by omega⟩).val,(site ⟨j.val+2,by omega⟩).val} := by
  classical
  let u := twoCoreInnerSite ρ s 5 hn
  let v := u ∘ b11CoreLabel rev
  have hf := Finset.mem_image_of_mem (f := fun a : Finset (Fin 5) => a.image u)
    (b11_core_template rev j)
  have hfan := twoCore_inner_sites_fan ρ s 5 hn (by decide)
  change (innerVoronoiFaces s.centers).image Subtype.val =
    ({{u 0,u 1,u 2},{u 0,u 2,u 3},{u 0,u 3,u 4}} : Finset (Finset (Fin 16))) at hfan
  have hm : ({v 0,v ⟨j.val+1,by omega⟩,v ⟨j.val+2,by omega⟩} : Finset (Fin 16)) ∈
      (innerVoronoiFaces s.centers).image Subtype.val := by
    rw [hfan]
    simpa only [Finset.image_insert,Finset.image_singleton,v,Function.comp_apply] using hf
  obtain ⟨f,_,hfv⟩ := Finset.mem_image.mp hm
  obtain ⟨h,_,hr⟩ := twoCore_actual_face_row_values ρ s f
  rw [hfv] at hr
  exact ⟨h,by simpa [v,u] using hr⟩

/-- Distinct occurrences of a unit run correspond to distinct list positions. -/
theorem b11Fan_count_one (fan : List ℕ) (hlen : fan.length = 5)
    (huniq : ∀ i j : Fin 5, fanGet fan i.val = 1 → fanGet fan j.val = 1 → i = j) :
    fan.count 1 ≤ 1 := by
  let indices := (List.finRange fan.length).filter fun i => fan.get i == 1
  have hnodup : indices.Nodup := (List.nodup_finRange _).filter _
  have hcard : indices.toFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have get (a : Fin fan.length) (ha : a ∈ indices.toFinset) :
        fanGet fan (Fin.cast hlen a).val = 1 := by
      have ha' := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
      unfold fanGet
      rw [show (Fin.cast hlen a).val = a.val from rfl,List.getElem?_eq_getElem a.isLt]
      simpa using ha'
    exact (Fin.cast_injective hlen) (huniq _ _ (get i hi) (get j hj))
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  have hcount : fan.count 1 =
      (((List.finRange fan.length).map fan.get).filter (· == 1)).length := by
    rw [List.map_get_finRange,List.count_eq_length_filter]
  rw [hcount,List.filter_map,List.length_map]
  exact hcard

/-- An actual B11 configuration supplies a positive fan with each run at most
three. Each unit run identifies the actual consecutive guards used by the
geometric budget. -/
theorem twoCore_B11_fan_source (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 11) :
    ∃ (key : FanKey) (source : ℕ → ℕ) (start : ℕ),
      key.boundary = 11 ∧ key.earMask = 0 ∧ key.fan.length = 5 ∧
      (∀ x ∈ key.fan, 1 ≤ x ∧ x ≤ 3) ∧ key.fan.sum = 11 ∧ start < s.B ∧
      (∀ i < s.B, source i =
        twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i false)) ∧
      (∀ e ∈ auxiliary key.boundary (fanFaces key),
        (source e.1,source e.2) ∈ auxiliary s.B s.faces ∨
        (source e.2,source e.1) ∈ auxiliary s.B s.faces) ∧
      ∃ (hn : 5 = s.I) (c : TwoCoreSupportedCycle ρ s 5 hn) (rev : Bool),
        ∀ j : Fin 5, fanGet key.fan j.val = 1 →
          let g := c.guardIndex (b11UnitEdge rev j)
          let h := c.guardIndex (next (b11UnitEdge rev j))
          next g = h ∨ next h = g := by
  classical
  have hn : 5 = s.I := by rcases s.counts with h | h <;> omega
  obtain ⟨c⟩ := twoCore_supported_cycle ρ s 5 hn
  obtain ⟨word,row,hrow⟩ := twoCore_B11_boundary_word ρ s hB hn
  obtain ⟨rev,first,hmon,hsurj,htransition⟩ := c.B11_ordered_word hB word row hrow
  let index (i : Fin s.B) := (finRotate s.B)^[i.val] first
  let ordered (i : Fin s.B) := b11CoreLabel rev (word (index i))
  let inner (j : Fin 5) := twoCoreInnerSite ρ s 5 hn (b11CoreLabel rev j)
  let outer (k : ℕ) : Fin 16 :=
    ⟨((finRotate s.B)^[k] first).val,
      lt_of_lt_of_le ((finRotate s.B)^[k] first).isLt s.boundary_le⟩
  have hordered (i : Fin s.B) : faceVertices (s.faces.get (row (index i))) =
      {(twoCoreOwnerAfter ρ s (index i) 0).val,(twoCoreOwnerAfter ρ s (index i) 1).val,
        (inner (ordered i)).val} := by
    simpa [inner,ordered,b11CoreLabel_involutive] using hrow (index i)
  let fan := fanRunLengths ordered
  let key : FanKey := ⟨11,0,fan⟩
  have hlen : fan.length = 5 := fanRunLengths_length ordered
  have hsum : fan.sum = 11 := (fanRunLengths_sum ordered).trans hB
  have hlo (j : Fin 5) : 1 ≤ fanGet fan j.val :=
    fanRunLengths_positive hmon hsurj j
  have hhi (j : Fin 5) : fanGet fan j.val ≤ 3 :=
    b11_run_upper hB first ordered (row ∘ index) hmon inner hordered j
  have hbound (x : ℕ) (hx : x ∈ fan) : 1 ≤ x ∧ x ≤ 3 := by
    obtain ⟨j,hj⟩ := List.get_of_mem hx
    let j' : Fin 5 := Fin.cast hlen j
    have he : fanGet fan j'.val = x := by
      unfold fanGet
      change (fan[j.val]?).getD 0 = x
      rw [List.getElem?_eq_getElem j.isLt]
      exact hj
    exact ⟨he ▸ hlo j',he ▸ hhi j'⟩
  let site (v : ℕ) : Fin 16 :=
    if v < 11 then outer v else inner ⟨(v-11)%5,by omega⟩
  have houter (v : ℕ) (hv : v < s.B) : (site v).val = (first.val+v)%s.B := by
    rw [show site v = outer v by simp [site,show v < 11 by omega]]
    exact finRotate_iterate_val v first
  have hsiteOuter (k : ℕ) : site (k%11) = outer k := by
    simp only [site, Nat.mod_lt _ (by decide : 0 < 11),ite_eq_left]
    apply Fin.ext
    change ((finRotate s.B)^[k%11] first).val = ((finRotate s.B)^[k] first).val
    simp only [finRotate_iterate_val,hB,Nat.add_mod_mod]
  have hsiteInner (k : ℕ) : site (11+k) = inner ⟨k%5,by omega⟩ := by simp [site]
  have hrow_at (i : Fin s.B) : faceVertices (s.faces.get (row (index i))) =
      {(outer i.val).val,(outer (i.val+1)).val,(inner (ordered i)).val} := by
    rw [hordered i]
    change { (outer i.val).val,
      (twoCoreBoundaryOwner ρ s (finRotate s.B (index i))).val, _ } = _
    rw [show finRotate s.B (index i) = (finRotate s.B)^[i.val+1] first from
      (Function.iterate_succ_apply' _ _ _).symm]; rfl
  have hforms : fanFaces key =
      ((List.range 3).map fun j => (11,11+(j+1),11+(j+2))) ++
      ((List.range 5).flatMap fun j =>
        let p := (fan.take j).sum
        let d := fanGet fan j
        ((List.range d).map fun k => ((p+k)%11,(p+k+1)%11,11+j)) ++
          [((p+d)%11,11+j,11+((j+1)%5))]) := by
    have hget (i : ℕ) : fanGet (List.range 11) (i%11) = i%11 := by
      simp [fanGet,List.getElem?_range (Nat.mod_lt _ (by decide : 0 < 11))]
    simp [fanFaces,key,hget,Nat.add_assoc]
  have hdescribe (f : Face) (hf : f ∈ fanFaces key) :
      (∃ j < 3, f = (11,11+(j+1),11+(j+2))) ∨
      (∃ j < 5, let p := (fan.take j).sum; let d := fanGet fan j
        (∃ k < d, f = ((p+k)%11,(p+k+1)%11,11+j)) ∨
        f = ((p+d)%11,11+j,11+((j+1)%5))) := by
    rw [hforms] at hf
    simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
      List.mem_singleton] at hf
    rcases hf with ⟨j,hj,he⟩ | ⟨j,hj,hf⟩
    · exact Or.inl ⟨j,hj,he.symm⟩
    · exact Or.inr ⟨j,hj,hf.imp (fun ⟨k,hk,hf⟩ => ⟨k,hk,hf.symm⟩) id⟩
  have hsite_range (f : Face) (hf : f ∈ fanFaces key) (v : ℕ)
      (hv : v ∈ faceVertices f) : v < 16 := by
    rcases hdescribe f hf with ⟨j,hj,rfl⟩ | ⟨j,hj,hf⟩
    · simp [faceVertices] at hv
      omega
    · rcases hf with ⟨k,hk,rfl⟩ | rfl
      all_goals
        simp [faceVertices] at hv
        omega
  have hguard_at (j' : Fin 5) :
      c.guardIndex (b11CoreEdge rev j') =
        (finRotate s.B)^[orderedWordPrefix ordered (j'.val+1)] first := by
    let j := j'.val
    have hjlt : j < 5 := j'.isLt
    let p := orderedWordPrefix ordered j
    let q := orderedWordPrefix ordered (j+1)
    have hq : q ≤ s.B := (orderedWordPrefix_mono ordered (by have := j'.isLt; omega : j+1 ≤ 5)).trans
      (orderedWordPrefix_ends ordered).2.le
    have hpq : p < q := by
      have h := hlo j'
      rw [fanRunLengths_at] at h
      change 1 ≤ q-p at h
      omega
    have hlast : q = s.B ∨ q < s.B := eq_or_lt_of_le hq
    let i : Fin s.B := ⟨q-1,by omega⟩
    let t : Fin s.B := ⟨q%s.B,Nat.mod_lt _ (by omega)⟩
    let nextj := finRotate 5 j'
    have hi : ordered i = j' := (orderedWord_at_run hmon i j').mpr
      ⟨show p ≤ q-1 by omega,show q-1 < q by omega⟩
    have ht : ordered t = nextj := by
      apply (orderedWord_at_run hmon t nextj).mpr
      rcases hlast with hlast | hlast
      · have hjlast : j+1 = 5 := by
          by_contra he
          have hp' := hlo (⟨j+1,by omega⟩ : Fin 5)
          rw [fanRunLengths_at] at hp'
          change 1 ≤ orderedWordPrefix ordered (j+1+1) - q at hp'
          have h' := (orderedWordPrefix_mono ordered (by omega : j+1+1 ≤ 5)).trans
            (orderedWordPrefix_ends ordered).2.le
          omega
        have hn : nextj.val = 0 := by
          change (finRotate 5 j').val = 0
          rw [finRotate_val,show j'.val+1 = 5 from hjlast,Nat.mod_self]
        have hp0 : 0 < orderedWordPrefix ordered 1 := by
          have hh := hlo (0 : Fin 5)
          rw [fanRunLengths_at] at hh
          exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_trans hh (Nat.sub_le _ _))
        rw [hn,(orderedWordPrefix_ends ordered).1]
        change 0 ≤ q%s.B ∧ q%s.B < orderedWordPrefix ordered 1
        rw [hlast,Nat.mod_self]
        exact ⟨le_rfl,hp0⟩
      · have hjnext : j+1 < 5 := by
          by_contra he
          have he' : j+1 = 5 := by omega
          have hq' : q = s.B := by simpa [q,he'] using (orderedWordPrefix_ends ordered).2
          omega
        have hn : nextj.val = j+1 := by
          change (finRotate 5 j').val = j'.val+1
          rw [finRotate_val,Nat.mod_eq_of_lt hjnext]
        have hpos := hlo nextj
        rw [fanRunLengths_at,hn] at hpos
        change 1 ≤ orderedWordPrefix ordered (j+1+1) - q at hpos
        rw [hn]
        change q ≤ q%s.B ∧ q%s.B < orderedWordPrefix ordered (j+1+1)
        rw [Nat.mod_eq_of_lt hlast]
        exact ⟨le_rfl,by omega⟩
    have hindex : index t = finRotate s.B (index i) := by
      apply Fin.ext
      simp only [index,finRotate_val,finRotate_iterate_val]
      change (first.val+q%s.B)%s.B = ((first.val+(q-1))%s.B+1)%s.B
      rw [Nat.add_mod_mod,Nat.mod_add_mod,show first.val+(q-1)+1 = first.val+q by omega]
    have hg := htransition i t hindex j' hi ht
    apply hg.trans
    apply Fin.ext
    change ((finRotate s.B)^[q%s.B] first).val = ((finRotate s.B)^[q] first).val
    simp only [finRotate_iterate_val,Nat.add_mod_mod]
  have hfaces (f : Face) (hf : f ∈ fanFaces key) :
      ∃ h : Fin s.faces.length, ∀ v ∈ faceVertices f,
        (site v).val ∈ faceVertices (s.faces.get h) := by
    have transport (a b d : ℕ) (h : Fin s.faces.length)
        (he : faceVertices (s.faces.get h) = {(site a).val,(site b).val,(site d).val}) :
        ∀ v ∈ faceVertices (a,b,d), (site v).val ∈ faceVertices (s.faces.get h) := by
      intro v hv
      rw [he]
      rcases (show v = a ∨ v = b ∨ v = d by simpa [faceVertices] using hv) with rfl | rfl | rfl
      all_goals simp
    rcases hdescribe f hf with ⟨j,hj,rfl⟩ | ⟨j,hj,hf⟩
    · obtain ⟨h,he⟩ := b11_core_row s hn rev ⟨j,hj⟩
      refine ⟨h,transport _ _ _ h ?_⟩
      have hzero : site 11 = inner 0 := by simpa using hsiteInner 0
      rw [hzero,hsiteInner,hsiteInner]
      simpa only [inner,Function.comp_apply,Nat.mod_eq_of_lt (by omega : j+1 < 5),
        Nat.mod_eq_of_lt (by omega : j+2 < 5)] using he
    let j' : Fin 5 := ⟨j,hj⟩
    let p := orderedWordPrefix ordered j
    let q := orderedWordPrefix ordered (j+1)
    have hp : (fan.take j).sum = p := fanRunLengths_take_sum ordered j (by omega)
    have hd : fanGet fan j = q-p := fanRunLengths_at ordered j'
    have hq : q ≤ s.B := (orderedWordPrefix_mono ordered (by omega : j+1 ≤ 5)).trans
      (orderedWordPrefix_ends ordered).2.le
    have hpq : p < q := by have := hlo j'; change 1 ≤ fanGet fan j at this; omega
    have hp' : p+(q-p) = q := by omega
    change (∃ k < fanGet fan j, f = (((fan.take j).sum+k)%11,
      ((fan.take j).sum+k+1)%11,11+j)) ∨
      f = (((fan.take j).sum+fanGet fan j)%11,11+j,11+((j+1)%5)) at hf
    rw [hp,hd,hp'] at hf
    rcases hf with ⟨k,hk,rfl⟩ | rfl
    · let i : Fin s.B := ⟨p+k,by omega⟩
      have hi : ordered i = j' := (orderedWord_at_run hmon i j').mpr
        ⟨show p ≤ p+k by omega,show p+k < q by omega⟩
      refine ⟨row (index i),transport _ _ _ _ ?_⟩
      rw [hrow_at i,hi,hsiteOuter,hsiteOuter,hsiteInner]
      have he : (⟨j%5,by omega⟩ : Fin 5) = j' := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [he]
    · let e := b11CoreEdge rev j'
      let nextj := finRotate 5 j'
      have hends := b11CoreEdge_ends rev j'
      have hguard : (c.cycle.support e).val = (outer q).val := by
        change (c.guardIndex e).val = (outer q).val
        rw [hguard_at j']
      refine ⟨c.face e,transport _ _ _ _ ?_⟩
      rw [c.face_eq e,hguard,hsiteOuter,hsiteInner,hsiteInner]
      have hjmod : (⟨j%5,by omega⟩ : Fin 5) = j' := Fin.ext (Nat.mod_eq_of_lt hj)
      have hnmod : (⟨(j+1)%5%5,by omega⟩ : Fin 5) = nextj := by
        apply Fin.ext
        change (j+1)%5%5 = (finRotate 5 j').val
        simp only [Nat.mod_mod,finRotate_val]; rfl
      rw [hjmod,hnmod]
      change { (outer q).val,(twoCoreInnerSite ρ s 5 hn (b11CoreEdge rev j')).val,
        (twoCoreInnerSite ρ s 5 hn (next (b11CoreEdge rev j'))).val } = _
      rcases Sym2.eq_iff.mp hends with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · rw [h₁,h₀]
      · rw [h₁,h₀]
        exact congrArg (insert (outer q).val) (Finset.pair_comm _ _)
  obtain ⟨source,start,hs,hanchor,hrod⟩ :=
    fan_source_from_actual_rows ρ s key hB.symm first site houter hsite_range hfaces
  refine ⟨key,source,start,rfl,rfl,hlen,hbound,hsum,hs,hanchor,hrod,hn,c,rev,?_⟩
  intro j hj
  let prev := (finRotate 5).symm j
  let p := orderedWordPrefix ordered j.val
  let q := orderedWordPrefix ordered (j.val+1)
  have hpq : q = p+1 := by
    change fanGet fan j.val = 1 at hj
    rw [fanRunLengths_at] at hj
    change q-p = 1 at hj
    omega
  have hprev : c.guardIndex (b11CoreEdge rev prev) = (finRotate s.B)^[p] first := by
    rw [hguard_at prev]
    have hm := congrArg Fin.val ((finRotate 5).apply_symm_apply j)
    change (finRotate 5 prev).val = j.val at hm
    rw [finRotate_val] at hm
    by_cases hlt : prev.val+1 < 5
    · rw [Nat.mod_eq_of_lt hlt] at hm
      rw [hm]
    · have he : prev.val+1 = 5 := by have := prev.isLt; omega
      rw [he,Nat.mod_self] at hm
      change (finRotate s.B)^[orderedWordPrefix ordered (prev.val+1)] first =
        (finRotate s.B)^[orderedWordPrefix ordered j.val] first
      rw [he,← hm,(orderedWordPrefix_ends ordered).1,(orderedWordPrefix_ends ordered).2]
      apply Fin.ext
      rw [finRotate_iterate_val,Function.iterate_zero_apply,Nat.add_mod_right,Nat.mod_eq_of_lt first.isLt]
  have hadj : next (c.guardIndex (b11CoreEdge rev prev)) =
      c.guardIndex (b11CoreEdge rev j) := by
    rw [hprev,hguard_at j]
    change next ((finRotate s.B)^[p] first) = (finRotate s.B)^[q] first
    rw [hpq,Function.iterate_succ_apply']
    exact Fin.ext (finRotate_val ((finRotate s.B)^[p] first)).symm
  dsimp only
  rcases b11UnitEdge_ends rev j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,(congrArg next h₀).symm.trans h₁]
    exact Or.inl hadj
  · rw [h₀,(congrArg next h₀).symm.trans h₁]
    exact Or.inr hadj

end
end DiskCovering.N16.Lower.Classification
