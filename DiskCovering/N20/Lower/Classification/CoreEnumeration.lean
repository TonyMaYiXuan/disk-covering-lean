module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic

@[expose] public section

/-!
Complete finite generation of the core presentations used by N20.

`PolygonPresentation` records an actual root-edge decomposition.  A
`CorePresentation` has either no interior vertex, or one interior vertex
with its complete cyclic neighbor list and every gap filled by a polygon
presentation.  The enumeration theorem covers every such presentation,
retains every face, and retains all four-or-more-neighbor choices.

Producing these presentations from an arbitrary real covering is a distinct
geometric obligation; neither the inductive types nor a successful catalogue
check asserts that obligation.
-/

namespace DiskCovering.N20.Lower.Classification.CoreEnumeration

abbrev Face := Finset ℕ
abbrev Complex := Finset Face

def triangle (a b c : ℕ) : Face := {a,b,c}

def rootFace (v : List ℕ) (j : ℕ) : Face :=
  triangle (v[0]?.getD 0) (v[j]?.getD 0) (v[v.length-1]?.getD 0)

/-- The split index is a genuine non-endpoint vertex.  Consequently the
three getD operations in rootFace cannot select a default at a valid split. -/
inductive PolygonPresentation : List ℕ → Complex → Prop where
  | small {v : List ℕ} (hv : v.length < 3) : PolygonPresentation v ∅
  | split {v : List ℕ} {j : ℕ} {L R : Complex}
      (hj0 : 0 < j) (hj : j+1 < v.length)
      (left : PolygonPresentation (v.take (j+1)) L)
      (right : PolygonPresentation (v.drop j) R) :
      PolygonPresentation v (insert (rootFace v j) (L ∪ R))

def polygon : ℕ → List ℕ → Finset Complex
  | 0,v => if v.length < 3 then {∅} else ∅
  | fuel+1,v =>
      if v.length < 3 then {∅}
      else (Finset.range (v.length-2)).biUnion fun s =>
        (polygon fuel (v.take (s+2))).biUnion fun L =>
          (polygon fuel (v.drop (s+1))).image fun R =>
            insert (rootFace v (s+1)) (L ∪ R)

theorem polygon_sound (fuel : ℕ) (v : List ℕ) {F : Complex}
    (hF : F ∈ polygon fuel v) : PolygonPresentation v F := by
  induction fuel generalizing v F with
  | zero =>
      by_cases hv : v.length < 3
      · have h : F = ∅ := by simpa [polygon,hv] using hF
        subst F
        exact .small hv
      · simp [polygon,hv] at hF
  | succ fuel ih =>
      by_cases hv : v.length < 3
      · have h : F = ∅ := by simpa [polygon,hv] using hF
        subst F
        exact .small hv
      · have hmem := hF
        rw [polygon,ite_eq_right hv] at hmem
        obtain ⟨s,hs,hrest⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨L,hL,hR⟩ := Finset.mem_biUnion.mp hrest
        obtain ⟨R,hRmem,rfl⟩ := Finset.mem_image.mp hR
        have hs' := Finset.mem_range.mp hs
        exact .split (by omega) (by omega) (ih _ hL) (ih _ hRmem)

theorem polygon_complete (fuel : ℕ) (v : List ℕ) {F : Complex}
    (hsize : v.length ≤ fuel) (hF : PolygonPresentation v F) :
    F ∈ polygon fuel v := by
  induction fuel generalizing v F with
  | zero =>
      have hv : v.length < 3 := by omega
      cases hF with
      | small _ => simp [polygon,hv]
      | split hj0 hj _ _ => omega
  | succ fuel ih =>
      cases hF with
      | small hv => simp [polygon,hv]
      | @split v j L R hj0 hj hL hR =>
          have hv : ¬v.length < 3 := by omega
          rw [polygon,ite_eq_right hv]
          refine Finset.mem_biUnion.mpr ⟨j-1,Finset.mem_range.mpr (by omega),?_⟩
          have hjone : j-1+1 = j := by omega
          have hjtwo : j-1+2 = j+1 := by omega
          rw [hjone,hjtwo]
          have hleft : (v.take (j+1)).length ≤ fuel := by
            simp only [List.length_take]
            omega
          have hright : (v.drop j).length ≤ fuel := by
            simp only [List.length_drop]
            omega
          exact Finset.mem_biUnion.mpr ⟨L,ih _ hleft hL,
            Finset.mem_image.mpr ⟨R,ih _ hright hR,rfl⟩⟩

theorem polygon_iff (fuel : ℕ) (v : List ℕ) {F : Complex}
    (hsize : v.length ≤ fuel) :
    F ∈ polygon fuel v ↔ PolygonPresentation v F :=
  ⟨polygon_sound fuel v,polygon_complete fuel v hsize⟩

/-- Ordered selection, so the deep vertex's neighbors retain their actual
cyclic boundary order rather than being an unordered neighborhood count. -/
inductive Selection : List ℕ → List ℕ → Prop where
  | nil : Selection [] []
  | skip {a : ℕ} {source selected : List ℕ}
      (h : Selection source selected) : Selection (a::source) selected
  | take {a : ℕ} {source selected : List ℕ}
      (h : Selection source selected) : Selection (a::source) (a::selected)

def selections : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | a::source => selections source ∪ (selections source).image (List.cons a)

theorem selections_sound {source selected : List ℕ}
    (h : selected ∈ selections source) : Selection source selected := by
  induction source generalizing selected with
  | nil =>
      have hs : selected = [] := by simpa [selections] using h
      subst selected
      exact .nil
  | cons a source ih =>
      rcases Finset.mem_union.mp h with hskip | htake
      · exact .skip (ih hskip)
      · obtain ⟨xs,hxs,rfl⟩ := Finset.mem_image.mp htake
        exact .take (ih hxs)

theorem selections_complete {source selected : List ℕ}
    (h : Selection source selected) : selected ∈ selections source := by
  induction h with
  | nil => simp [selections]
  | skip _ ih => exact Finset.mem_union_left _ ih
  | take _ ih => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih,rfl⟩)

def cyclePairs (neighbors : List ℕ) : List (ℕ × ℕ) :=
  (List.range neighbors.length).map fun i =>
    (neighbors[i]?.getD 0,neighbors[(i+1)%neighbors.length]?.getD 0)

def gapPath (k a b : ℕ) : List ℕ :=
  (List.range ((b+k-a)%k+1)).map (fun i => (a+i)%k)

def gapPaths (k : ℕ) (neighbors : List ℕ) : List (List ℕ) :=
  (cyclePairs neighbors).map fun p => gapPath k p.1 p.2

def star (k : ℕ) (neighbors : List ℕ) : Complex :=
  ((cyclePairs neighbors).map fun p => triangle k p.1 p.2).toFinset

theorem gapPath_length_le {k : ℕ} (hk : 0 < k) (a b : ℕ) :
    (gapPath k a b).length ≤ k := by
  have hmod := Nat.mod_lt (b+k-a) hk
  simpa only [gapPath,List.length_map,List.length_range] using
    (show (b+k-a)%k+1 ≤ k by omega)

theorem gapPaths_length_le {k : ℕ} (hk : 0 < k) (neighbors : List ℕ)
    (p : List ℕ) (hp : p ∈ gapPaths k neighbors) : p.length ≤ k := by
  obtain ⟨edge,_,rfl⟩ := List.mem_map.mp hp
  exact gapPath_length_le hk edge.1 edge.2

inductive GapsPresentation : List (List ℕ) → Complex → Prop where
  | nil : GapsPresentation [] ∅
  | cons {p : List ℕ} {paths : List (List ℕ)} {L R : Complex}
      (left : PolygonPresentation p L) (right : GapsPresentation paths R) :
      GapsPresentation (p::paths) (L ∪ R)

def fillGaps (fuel : ℕ) : List (List ℕ) → Finset Complex
  | [] => {∅}
  | p::paths => (polygon fuel p).biUnion fun L =>
      (fillGaps fuel paths).image fun R => L ∪ R

theorem fillGaps_sound (fuel : ℕ) (paths : List (List ℕ)) {F : Complex}
    (h : F ∈ fillGaps fuel paths) : GapsPresentation paths F := by
  induction paths generalizing F with
  | nil =>
      have hf : F = ∅ := by simpa [fillGaps] using h
      subst F
      exact .nil
  | cons p paths ih =>
      obtain ⟨L,hL,hR⟩ := Finset.mem_biUnion.mp h
      obtain ⟨R,hRmem,rfl⟩ := Finset.mem_image.mp hR
      exact .cons (polygon_sound fuel p hL) (ih hRmem)

theorem fillGaps_complete (fuel : ℕ) (paths : List (List ℕ)) {F : Complex}
    (hsize : ∀ p ∈ paths, p.length ≤ fuel) (h : GapsPresentation paths F) :
    F ∈ fillGaps fuel paths := by
  revert hsize
  induction h with
  | nil => intro _; simp [fillGaps]
  | @cons p paths L R hL hR ih =>
      intro hsize
      have hleft := polygon_complete fuel p (hsize p (by simp)) hL
      have hright := ih (fun p hp => hsize p (by simp [hp]))
      exact Finset.mem_biUnion.mpr
        ⟨L,hleft,Finset.mem_image.mpr ⟨R,hright,rfl⟩⟩

/-- A full topological core presentation.  Its existence from the real
covering is not silently included as a field of a finite certificate. -/
inductive CorePresentation (k : ℕ) : Bool → Complex → Prop where
  | polygon {F : Complex} (h : PolygonPresentation (List.range k) F) :
      CorePresentation k false F
  | deep {neighbors : List ℕ} {F : Complex}
      (selection : Selection (List.range k) neighbors)
      (degree : 4 ≤ neighbors.length)
      (gaps : GapsPresentation (gapPaths k neighbors) F) :
      CorePresentation k true (star k neighbors ∪ F)

def cores (k : ℕ) (deep : Bool) : Finset Complex :=
  if deep then
    (selections (List.range k)).biUnion fun neighbors =>
      if 4 ≤ neighbors.length then
        (fillGaps k (gapPaths k neighbors)).image fun F => star k neighbors ∪ F
      else ∅
  else polygon k (List.range k)

theorem cores_sound {k : ℕ} {deep : Bool} {F : Complex}
    (h : F ∈ cores k deep) : CorePresentation k deep F := by
  cases deep with
  | false =>
      exact .polygon (polygon_sound k (List.range k) (by simpa [cores] using h))
  | true =>
      have hmem : F ∈ (selections (List.range k)).biUnion (fun neighbors =>
          if 4 ≤ neighbors.length then
            (fillGaps k (gapPaths k neighbors)).image (fun G => star k neighbors ∪ G)
          else ∅) := by simpa [cores] using h
      obtain ⟨neighbors,hneigh,hG⟩ := Finset.mem_biUnion.mp hmem
      by_cases hdegree : 4 ≤ neighbors.length
      · rw [ite_eq_left hdegree] at hG
        obtain ⟨G,hGmem,rfl⟩ := Finset.mem_image.mp hG
        exact .deep (selections_sound hneigh) hdegree (fillGaps_sound k _ hGmem)
      · simp [hdegree] at hG

theorem cores_complete {k : ℕ} (hk : 0 < k) {deep : Bool} {F : Complex}
    (h : CorePresentation k deep F) : F ∈ cores k deep := by
  cases h with
  | polygon h =>
      simpa [cores] using polygon_complete k (List.range k) (by simp) h
  | @deep neighbors G hselection hdegree hgaps =>
      simp only [cores,ite_true]
      apply Finset.mem_biUnion.mpr
      refine ⟨neighbors,selections_complete hselection,?_⟩
      rw [ite_eq_left hdegree]
      exact Finset.mem_image.mpr
        ⟨G,fillGaps_complete k _ (gapPaths_length_le hk neighbors) hgaps,rfl⟩

/-- Out-of-bound labels are kept unchanged rather than wrapped by modulo.
Actual catalogue validity separately proves that every label is in range. -/
def vertexMap (k shift : ℕ) (reflected : Bool) (v : ℕ) : ℕ :=
  if v < k then
    if reflected then (shift+k-v)%k else (shift+v)%k
  else v

def mapComplex (k shift : ℕ) (reflected : Bool) (F : Complex) : Complex :=
  F.image fun f => f.image (vertexMap k shift reflected)

def valid (k : ℕ) (deep : Bool) (F : Complex) : Bool :=
  F.checkAll fun f => decide (f.card = 3) && f.checkAll (fun v => decide (v < k + if deep then 1 else 0))

structure Catalogue where
  boundary : ℕ
  circle : ℕ
  deep : Bool
  minimumGuards : ℕ
  representatives : List Complex

/-- A witness specifies a representative index, a shift, and a reflection bit.
The source is reconstructed by the inverse action on the full representative. -/
def representativeIndex (c : Catalogue) (code : Nat) : Nat := code / 2 / c.circle
def shiftOf (c : Catalogue) (code : Nat) : Nat := (code / 2) % c.circle
def reflectedOf (code : Nat) : Bool := code % 2 == 1
def targetOf (c : Catalogue) (code : Nat) : Complex :=
  c.representatives[representativeIndex c code]?.getD ∅

def sourceOf (c : Catalogue) (code : Nat) : Complex :=
  let shift := shiftOf c code
  let reflected := reflectedOf code
  mapComplex c.circle (if reflected then shift else (c.circle-shift)%c.circle)
    reflected (targetOf c code)

def rowCheck (c : Catalogue) (code : Nat) : Bool :=
  valid c.circle c.deep (sourceOf c code) &&
  decide (targetOf c code ∈ c.representatives ∧ shiftOf c code < c.circle ∧
    mapComplex c.circle (shiftOf c code) (reflectedOf code) (sourceOf c code) = targetOf c code)

/-- The image of the concrete witness list must equal the entire independently
generated finite set.  Each witness supplies exactly one forward map. -/
def check (c : Catalogue) (codes : List Nat) : Bool :=
  let generated := cores c.circle c.deep
  (decide (0 < c.circle ∧ c.boundary+c.circle+(if c.deep then 1 else 0) = 20) &&
    decide ((codes.map (sourceOf c)).toFinset = generated)) &&
  (c.representatives.all (fun F => decide (F ∈ generated)) && codes.all (rowCheck c))

theorem sound {c : Catalogue} {codes : List Nat} (hc : check c codes = true) {F : Complex}
    (hF : CorePresentation c.circle c.deep F) :
    (∀ f ∈ F, f.card = 3 ∧ ∀ v ∈ f, v < c.circle + if c.deep then 1 else 0) ∧
    ∃ G ∈ c.representatives, ∃ shift : Fin c.circle, ∃ reflected : Bool,
      mapComplex c.circle shift.val reflected F = G := by
  have hc' : (0 < c.circle ∧ c.boundary+c.circle+(if c.deep then 1 else 0) = 20) ∧
      (codes.map (sourceOf c)).toFinset = cores c.circle c.deep ∧
      c.representatives.all (fun G => decide (G ∈ cores c.circle c.deep)) = true ∧
      codes.all (rowCheck c) = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
  have hm := cores_complete hc'.1.1 hF
  rw [← hc'.2.1, List.mem_toFinset] at hm
  obtain ⟨code, hcode, rfl⟩ := List.mem_map.mp hm
  have hrow := List.all_eq_true.mp hc'.2.2.2 code hcode
  have hv : valid c.circle c.deep (sourceOf c code) = true ∧
      targetOf c code ∈ c.representatives ∧ shiftOf c code < c.circle ∧
      mapComplex c.circle (shiftOf c code) (reflectedOf code) (sourceOf c code) = targetOf c code := by
    simpa only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] using hrow
  refine ⟨?_,targetOf c code,hv.2.1,⟨shiftOf c code,hv.2.2.1⟩,reflectedOf code,hv.2.2.2⟩
  simpa only [valid, Finset.checkAll_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hv.1

end DiskCovering.N20.Lower.Classification.CoreEnumeration
