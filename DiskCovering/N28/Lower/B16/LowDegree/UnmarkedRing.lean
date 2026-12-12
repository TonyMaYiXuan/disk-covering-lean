module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.AnnularRodRows
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked10
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11
public import DiskCovering.N28.Lower.B16.StarArea

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus DiskCovering.N28.Lower.Energy.Area.Annulus.Weak
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

theorem twelve_block {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (hQ : (originalBlock A.root).card≤12) (hu : σ ≤ upperRadius) :
    (∑ i, cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2 ≤
    (22-(A.rim.size:ℝ))*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  have hfaces := A.faces
  have f : ((Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card:ℝ) ≤ 22-A.rim.size := by
    have H : (Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card+A.rim.size≤22 := by omega
    have hh : ((Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card:ℝ)+A.rim.size≤22 := by exact_mod_cast H
    linarith only [hh]
  have hrad := (sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).2 hu
  have harea : 0≤3*Real.sqrt 3/4 := by positivity
  exact (Classification.AnnularRodRows.rim_area A).trans (mul_le_mul (mul_le_mul f ElevenShell.StarExclusion.sharp_le_triangleCap harea (by linarith [show (0:ℝ)≤(Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card by positivity]))
    hrad (sq_nonneg _) (mul_nonneg (by linarith [show (0:ℝ)≤(Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card by positivity]) (harea.trans ElevenShell.StarExclusion.sharp_le_triangleCap)))

theorem sixteen {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (h16 : C.count=16) (hu : σ ≤ upperRadius) :
    (∑ i, cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2 ≤
    (22-(A.rim.size:ℝ))*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  have hcard := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16] at hcard
  have hQ := Finset.card_le_card (originalBlock_subset A.root)
  exact twelve_block A (by omega) hu

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}
structure Layout {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C) (word : List ℕ) where
  sixteen : C.count=16
  width : word.length≤11
  reverse : Bool
  outer : Reading 16 C.count reverse
  shell : Reading word.length A.rim.size reverse
  support : ∀ j,A.rim.support (shell.edge j)=C.owner (outer.map (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.support word j))
  tail : Site → Point := fun _ => (0,0)

namespace Layout
variable {word : List ℕ} (L : Layout A word)

def point (s : Site) : Point :=
  if h : s.val<16 then reflected L.reverse (C.switch (L.outer.edge ⟨s.val,h⟩))
  else if h' : s.val<32 then reflected L.reverse (d (C.owner (L.outer.map ⟨s.val-16,by omega⟩)))
  else if h'' : s.val<32+word.length then reflected L.reverse (d (A.rim.vertex (L.shell.map ⟨s.val-32,by omega⟩)))
  else L.tail s

theorem anchor (i : Fin 16) : L.point (siteAt i.val)=reflected L.reverse (C.switch (L.outer.edge i)) := by
  have h : i.val<86 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,i.isLt]
theorem owner (i : Fin 16) : L.point (siteAt (16+i.val))=reflected L.reverse (d (C.owner (L.outer.map i))) := by
  have h : 16+i.val<86 := by have := i.isLt; omega
  have h' : 16+i.val<32 := by have := i.isLt; omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,h',show ¬16+i.val<16 by omega]
theorem shellSite (i : Fin word.length) : L.point (siteAt (32+i.val))=reflected L.reverse (d (A.rim.vertex (L.shell.map i))) := by
  have hk:=L.width
  have h : 32+i.val<86 := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt h,show ¬32+i.val<16 by omega,show ¬32+i.val<32 by omega,i.isLt]

theorem switch_pair {b : Nat} {rev : Bool} (O : Reading b C.count rev) (hc : NormalizedCover d upperRadius) (i : Fin b) :
    let a := C.switch (O.edge i)
    let x := d (C.owner (O.map i))
    let y := d (C.owner (O.map (finRotate b i)))
    sqDist a x=sqDist a y ∧ sqDist a x≤upperRadius^2 := by
  dsimp only
  have hh := C.switch_cells (O.edge i)
  have eq := le_antisymm (hh.1.2 (C.owner (C.next (O.edge i)))) (hh.2.2 (C.owner (O.edge i)))
  have st := O.step i
  have rod := cell_distance_le hc.covering hh.1
  have rod' := cell_distance_le hc.covering hh.2
  rw [(boundary_next_eq_finRotate C)] at eq rod'
  by_cases hr : rev = true
  · simp only [Classification.AnnularReading.Reading.edge, hr, ite_true] at eq rod' st ⊢
    rw [st] at eq rod'
    exact ⟨eq.symm, rod'⟩
  · simp only [Classification.AnnularReading.Reading.edge, hr] at eq rod st ⊢
    rw [st]
    exact ⟨eq, rod⟩

private theorem equalPair_body (hc : NormalizedCover d upperRadius) (i : Fin 16) :
    let a := C.switch (L.outer.edge i)
    let x := d (C.owner (L.outer.map i))
    let y := d (C.owner (L.outer.map (finRotate 16 i)))
    sqDist a x=sqDist a y ∧ sqDist a x≤upperRadius^2 := switch_pair L.outer hc i

private theorem geometrical_shell (j : Fin word.length) (hc : NormalizedCover d upperRadius) :
    ∃ p : Point, sqDist p (L.point (siteAt (32+j.val))) =
        sqDist p (L.point (siteAt (16+(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.support word j).val))) ∧
      sqDist p (L.point (siteAt (32+j.val)))=sqDist p (L.point (siteAt (32+(j.val+1)%word.length))) ∧
      sqDist p (L.point (siteAt (32+j.val)))≤upperRadius^2 := by
  let k := L.shell.edge j
  let f := A.rim.outsideFace k
  have hf := A.rim.outside_vertices k
  rw [L.support j] at hf
  have hs (v) (hv : v∈f.val) := f.witness_mem hc.no_three_collinear v hv
  have h0 := hs _ (by rw [hf]; exact Finset.mem_insert_self _ _)
  have h1 := hs (A.rim.vertex (finRotate A.rim.size k)) (by rw [hf]; simp)
  have h2 := hs (C.owner (L.outer.map (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.support word j))) (by rw [hf]; simp)
  have e0 := le_antisymm (h0.2 _) (h2.2 _)
  have e1 := le_antisymm (h0.2 _) (h1.2 _)
  have e2 := le_antisymm (h1.2 _) (h2.2 _)
  have r0 := cell_distance_le hc.covering h0
  have r1 := cell_distance_le hc.covering h1
  refine ⟨reflected L.reverse f.witness,?_⟩
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j,L.shellSite,L.owner,L.shellSite]
  simp only [reflected_distance]
  have st := L.shell.step j
  by_cases hr : L.reverse = true
  · simp only [k, Classification.AnnularReading.Reading.edge, hr, ite_true] at e1 e2 r1 st
    rw [st] at e1 e2 r1
    exact ⟨e2, e1.symm, r1⟩
  · simp only [k, Classification.AnnularReading.Reading.edge, hr] at e0 e1 r0 st
    rw [st]
    exact ⟨e0, e1, r0⟩

theorem cycle_points {n b} (z : Site → Point) (P : Fin n → Point)
    (h : ∀ i : Fin n,z (siteAt (b+i.val))=P i) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle b n) z=(∑ i,cross (P i) (P (finRotate n i)))/2 := by
  unfold DiskCovering.N28.Lower.Energy.Area.Network.area cycle
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,h,h]

private theorem cycle_area {n b} (P : Fin n → Point)
    (h : ∀ i : Fin n,L.point (siteAt (b+i.val))=P i) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle b n) L.point=(∑ i,cross (P i) (P (finRotate n i)))/2 := cycle_points L.point P h

theorem anchor_winding {b : Nat} {rev : Bool} (O : Reading b C.count rev) (z : Site → Point)
    (anchor : ∀ i : Fin b,z (siteAt i.val)=reflected rev (C.switch (O.edge i)))
    (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 b) z := by
  let e := finCongr (show (cycle 0 b).length=b by simp [cycle])
  let M := O.map
  let g (i : Fin b) := 2*Real.pi*((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate b i) else C.next (M i)))
  have dom (i) : 0≤g i ∧ g i≤2*Real.arcsin (U:ℝ) := by
    let v := if rev then M (finRotate b i) else C.next (M i)
    have hl := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) v
    have hu := ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hc (by norm_num [upperRadius,upperRadiusQ]) hc.covering v).2
    change _≤Real.arcsin upperRadius/Real.pi at hu
    have he := (le_div_iff₀ Real.pi_pos).mp hu
    change 0≤2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v ∧ 2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v≤2*Real.arcsin upperRadius
    constructor
    · positivity
    · linarith only [he]
  have tot : (∑ i,g i)=2*Real.pi := by
    simp only [g,←Finset.mul_sum]
    have s : ∑ i,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate b i) else C.next (M i))=1 := by
      cases h : rev
      · simp only [Bool.false_eq_true,ite_false,(boundary_next_eq_finRotate C)]
        exact ((M.trans (finRotate C.count)).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
      · simp only [ite_true]; exact (((finRotate b).trans M).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
    rw [s,mul_one]
  have step (i : Fin b) :
      let a := reflected rev (C.switch (O.edge i))
      let b := reflected rev (C.switch (O.edge (finRotate b i)))
      cross a b=Real.sin (g i) ∧ sqDist a b=2*(1-Real.cos (g i)) := by
    dsimp only
    have h1 := O.step i
    have h2 := O.step (finRotate b i)
    by_cases hr : rev = true
    · simp only [Classification.AnnularReading.Reading.edge, reflected, g, M, hr, ite_true] at h2 ⊢
      have h := switch_step C (O.map (finRotate b (finRotate b i)))
      rw [boundary_next_eq_finRotate C, h2] at h
      rw [reflect_cross, reflect_distance, sqDist_swap]
      exact ⟨by dsimp [cross] at h ⊢; linarith only [h.1], h.2⟩
    · simp only [Classification.AnnularReading.Reading.edge, reflected, g, M, hr] at h1 ⊢
      rw [h1, ← boundary_next_eq_finRotate C]
      exact switch_step C _
  refine ⟨fun i => g (e i),fun i => dom _,(e.sum_comp g).trans tot,?_⟩
  intro i
  have h := step (e i)
  have he : (e i).val = i.val := rfl
  have hj : (finRotate b (e i)).val = (i.val + 1) % b := by
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, he]
  rw [← anchor (e i), ← anchor (finRotate b (e i)), he, hj] at h
  simpa [cycle] using h

theorem winding (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 16) L.point := anchor_winding L.outer L.point L.anchor hc

theorem physical {s : Source} (T : Layout A s.word) (hc : NormalizedCover d upperRadius)
    (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.list s,q.Physical T.point := by
  have ow (i : Fin 16) : ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.atOwner s i,q.Physical T.point := by
    intro q h
    simp only [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.atOwner,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · change sqDist (T.point (siteAt i.val)) (T.point (siteAt (16+i.val))) =
          sqDist (T.point (siteAt i.val)) (T.point (siteAt (16+(i.val+1)%16))) ∧
        sqDist (T.point (siteAt i.val)) (T.point (siteAt (16+i.val)))≤(U:ℝ)^2
      rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,T.anchor,T.owner,T.owner]
      simp only [reflected_distance]
      exact T.equalPair_body hc i
    · change sqNorm (T.point (siteAt i.val))=1
      rw [T.anchor]
      have unit_of_reflect (b : Bool) (p : Point) : sqNorm (reflected b p) = sqNorm p := by
        cases b <;> simp [reflected, reflect_norm]
      exact (unit_of_reflect _ _).trans (C.switch_unit _)
  have sh (j : Fin s.word.length) : (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.atShell s j).Physical T.point := T.geometrical_shell j hc
  have rem : ∀ q∈DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.tails s,q.Physical T.point := by
    intro q h
    simp only [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.tails,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤((38*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-27/100:ℚ):ℝ)*(U:ℝ)^2
      rw [cycle_area T _ T.owner,area_read T.outer (fun j => d (C.owner j))]
      have hh := DiskCovering.N28.Lower.B16.StarArea.owner_budget C hc T.sixteen hz hd
      simp only [←(boundary_next_eq_finRotate C)]
      have ht : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) := ElevenShell.StarExclusion.sharp_le_triangleCap
      push_cast
      have hp := mul_le_mul_of_nonneg_right ht (sq_nonneg upperRadius)
      change _ ≤ (38*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-27/100)*upperRadius^2
      linarith only [hh,hp]
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤((((22:ℚ)-s.word.length)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℚ):ℝ)*(U:ℝ)^2
      rw [cycle_area T _ T.shellSite,area_read T.shell (fun j => d (A.rim.vertex j))]
      have he : s.word.length=A.rim.size := by simpa using Fintype.card_congr T.shell.map
      push_cast
      rw [he]
      exact DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.sixteen A T.sixteen hu
    · exact T.winding hc
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨ls,hls,hq⟩ := List.mem_flatten.mp hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hls
      exact ow i q hq
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      exact sh j
  · exact rem q hq

end Layout

theorem excludes {s : Source} {r : DiskCovering.N28.Lower.Energy.Area.Annulus.Row} (hs : r.source=s) (hr : DiskCovering.N28.Lower.Energy.Area.Annulus.Valid .weak16 r)
    (T : Layout A s.word) (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) : False := by
  obtain ⟨_,qs,hqs,hcontra⟩ := hr
  rw [hs,DiskCovering.N28.Lower.Energy.Area.Annulus.charges] at hqs
  split at hqs
  · cases hqs
    exact hcontra T.point (T.physical hc hu hz hd)
  · contradiction

theorem excludes_ten {w : List Nat} (hw : w∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.keyGroups.flatten)
    (T : Layout A w) (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) : False := by
  obtain ⟨_,_,r,_,he,hr⟩ := DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.at_key w hw
  exact excludes rfl hr (he.symm ▸ T) hc hu hz hd

theorem excludes_eleven {w : List Nat} (hw : w∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.keyGroups.flatten)
    (T : Layout A w) (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) : False := by
  obtain ⟨_,_,r,_,he,hr⟩ := DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.at_key w hw
  exact excludes rfl hr (he.symm ▸ T) hc hu hz hd

def named {k : ℕ} {rev : Bool} (A : Frame d σ C)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (j : Fin k) : Fin 16 :=
  O.map.symm (A.supportOwner (S.edge j))

def residue {k : ℕ} (a : Fin k → Fin 16) (j : ℕ) : ℕ :=
  if h : j<k then (a ⟨j,h⟩).val else 0
private theorem residue_lt {k : ℕ} (a : Fin k → Fin 16) (j : ℕ) : residue a j<16 := by
  unfold residue; split <;> first | exact (a _).isLt | decide

def jump {k : ℕ} (a : Fin k → Fin 16) (j : ℕ) : ℕ :=
  (residue a j+16-(if j=0 then 0 else residue a (j-1)))%16

/-- Read exactly the supporting original owner of every original rim edge in
these two frames. The first advance is measured from the chosen outer cut. -/
def originalWord {k : ℕ} {rev : Bool} (A : Frame d σ C) (O : Reading 16 C.count rev)
    (S : Reading k A.rim.size rev) : List Nat :=
  (List.range k).map (jump (named A O S))

@[simp] theorem original_length {k : ℕ} {rev : Bool} (A : Frame d σ C) (O : Reading 16 C.count rev)
    (S : Reading k A.rim.size rev) : (originalWord A O S).length=k := by simp [originalWord]

private theorem prefix_index {k : ℕ} (a : Fin k → Fin 16) (j : ℕ) :
    ((List.range (j+1)).map (jump a)).sum %16=residue a j := by
  induction j with
  | zero =>
    have H := residue_lt a 0
    simp [List.range_succ,jump,Nat.mod_eq_of_lt H]
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [Nat.add_mod,ih]
    change (residue a j+((residue a (j+1)+16-(if j+1=0 then 0 else residue a (j+1-1)))%16)%16)%16=residue a (j+1)
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.mod_mod]
    have h := residue_lt a j
    have h' := residue_lt a (j+1)
    omega

def Reading.castSource {a b m : ℕ} {rev : Bool} (h : a=b) (E : Reading b m rev) :
    Reading a m rev := by subst a; exact E

theorem cast_map {a b m : ℕ} {rev : Bool} (h : a=b) (E : Reading b m rev) (j : Fin a) :
    (Reading.castSource h E).map j=E.map (Fin.cast h j) := by subst a; rfl

theorem cast_edge {a b m : ℕ} {rev : Bool} (h : a=b) (E : Reading b m rev) (j : Fin a) :
    (Reading.castSource h E).edge j=E.edge (Fin.cast h j) := by subst a; rfl

/-- Every shell support field of the comparison layout follows from genuine
owner membership and the modular prefix sum. The tabulated words are the sole
finite issue left at this entrance. -/
def originalLayout {k : ℕ} {rev : Bool} (A : Frame d σ C) (h16 : C.count=16)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (hk : k≤11) :
    Layout A (originalWord A O S) where
  sixteen := h16
  width := by simpa using hk
  reverse := rev
  outer := O
  shell := Reading.castSource (original_length A O S) S
  support j := by
    let w := originalWord A O S
    let j' := Fin.cast (original_length A O S) j
    have h : DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.support w j = named A O S j' := by
      apply Fin.ext
      change ((w.take (j.val+1)).sum)%16=_
      have hj : j.val+1≤k := Nat.succ_le_of_lt j'.isLt
      rw [show w=(List.range k).map (jump (named A O S)) from rfl,
        ← List.map_take,List.take_range,min_eq_left hj,prefix_index]
      rw [show residue (named A O S) j.val = (named A O S ⟨j.val, Nat.lt_of_succ_le hj⟩).val from
        dite_eq_left (show j.val < k from Nat.lt_of_succ_le hj)]
      exact congrArg (fun i => (named A O S i).val) (Fin.ext rfl)
    rw [cast_edge,h]
    have H := A.supportOwner_eq (S.edge j')
    simpa only [named,Equiv.apply_symm_apply] using H.symm

/-- Small original advances are recovered uniquely from the ordered supporter
prefixes and the initial owner. This handles arbitrary rotations and reflections
without comparing a table of dihedral actions. -/
theorem originalWord_eq {k : ℕ} {rev : Bool} (A : Frame d σ C)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (w : List Nat)
    (hk : w.length=k) (hsmall : ∀ j : Fin w.length,w[j.val]<16)
    (hp : ∀ j : Fin k,A.rim.support (S.edge j)=
      C.owner (O.map (Fin.ofNat 16 ((w.take (j.val+1)).sum)))) :
    originalWord A O S=w := by
  have hn (j : Fin k) : named A O S j=Fin.ofNat 16 ((w.take (j.val+1)).sum) := by
    apply O.map.injective
    apply C.owner_injective
    rw [named,Equiv.apply_symm_apply]
    exact ((A.supportOwner_eq (S.edge j))).trans (hp j)
  have hres (v : ℕ) (hv : v<k) : residue (named A O S) v=((w.take (v+1)).sum)%16 := by
    simpa [residue,hv] using congrArg Fin.val (hn ⟨v,hv⟩)
  apply List.ext_getElem
  · rw [original_length,hk]
  intro j hleft hj
  have hjk : j<k := hk ▸ hj
  have hlow : w[j] < 16 := hsmall ⟨j,hj⟩
  have hg : (originalWord A O S)[j]=jump (named A O S) j := by simp [originalWord]
  rw [hg]
  unfold jump
  rw [hres j hjk,List.take_succ_eq_append_getElem hj,List.sum_append,List.sum_singleton]
  cases j with
  | zero =>
    simp only [ite_true,List.take_zero,List.sum_nil,zero_add,Nat.sub_zero]
    omega
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [hres j (by omega)]
    omega

theorem source_excludes_ten {k : ℕ} {rev : Bool} (A : Frame d σ C) (h16 : C.count=16)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (hk : k≤11)
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    (hw : originalWord A O S∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.keyGroups.flatten) : False :=
  excludes_ten hw (originalLayout A h16 O S hk) hc hu hz hd

theorem source_excludes_eleven {k : ℕ} {rev : Bool} (A : Frame d σ C) (h16 : C.count=16)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (hk : k≤11)
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    (hw : originalWord A O S∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.keyGroups.flatten) : False :=
  excludes_eleven hw (originalLayout A h16 O S hk) hc hu hz hd

/-- On a saturated annulus with no owner face, its actual advancing word,
read in either direction, cannot occur in either compact unmarked catalog. -/
theorem advance_excludes {k : ℕ} {rev : Bool} (A : Frame d σ C) (S : Reading k A.rim.size rev)
    (h16 : C.count = 16) (hk : 0 < k ∧ k ≤ 11)
    (full : originalBlock A.root = interiorSites d) (empty : IsEmpty (OwnerFace d))
    (hc : NormalizedCover d upperRadius) (hu : σ ≤ upperRadius) {z : Fin 28}
    (hz : z ∉ unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card = 4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card = 5) :
    Classification.AnnularReading.word A S ∉ DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.keyGroups.flatten ∧
      Classification.AnnularReading.word A S ∉ DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.keyGroups.flatten := by
  obtain ⟨O, _, same⟩ := Classification.AnnularReading.exists_bounds A S h16 hk.1 full empty
  let w := Classification.AnnularReading.word A S
  have len : w.length = k := Classification.AnnularReading.word_length A S
  have small (i : Fin w.length) : w[i.val] < 16 := by
    let j := S.map (Fin.cast len i)
    have inj : Function.Injective (A.ownerAt full j) := by
      intro x y eq
      have h := congrArg C.owner eq
      rw [A.ownerAt_eq,A.ownerAt_eq] at h
      have hv := congrArg Fin.val ((A.star j).vertex.injective h)
      apply Fin.ext
      change x.val + 1 = y.val + 1 at hv
      omega
    have h := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin,h16] at h
    have hw : w[i.val] = A.advance j := by
      simp only [w, Classification.AnnularReading.word, List.getElem_ofFn]
      rfl
    omega
  have word_id := originalWord_eq A O S w len small same
  constructor
  · intro hm
    exact source_excludes_ten A h16 O S hk.2 hc hu hz hd (word_id.symm ▸ hm)
  · intro hm
    exact source_excludes_eleven A h16 O S hk.2 hc hu hz hd (word_id.symm ▸ hm)

end
end DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
