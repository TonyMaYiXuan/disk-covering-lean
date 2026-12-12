module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.N28.Lower.Classification.AnnularCheck

@[expose] public section

namespace DiskCovering.N28.Lower.B17.AnnularDeficit
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)

open Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle)
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)
open scoped BigOperators Classical

def reduced (k : Nat) (cut : ℚ) (q : Charge) : Bool :=
  match q with
  | .upperArea arcs _ c => decide
      ((arcs = cycle 17 17 ∧ c = 37*triangleCap-cut) ∨
       (arcs = cycle 34 k ∧ c = (20-(k:ℚ))*triangleCap-cut))
  | _ => false

def rowCheck (k : Nat) (cut : ℚ) (r : Row) : Bool :=
  r.charges.all fun q => Classification.AnnularRodRows.test 17 (fun i : Fin k => Classification.WordKey.digit k r.key i.val) q ||
    reduced k cut q

noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def shellArea : ℝ :=
  (∑ i, cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate _ i))))/2

def deficit : ℝ :=
  (20-(A.rim.size:ℝ))*(triangleCap:ℝ)*upperRadius^2 - shellArea A

/-- Count and signed area of exactly the Voronoi faces inside the original rim. -/
theorem patch_account (h17 : C.count=17) (full : originalBlock A.root=interiorSites d) :
    (Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)).card+A.rim.size=20 ∧
      (∑ f∈Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root),Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=shellArea A := by
  let Q := originalBlock A.root
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d Q
  let v : Fin 28 × Fin 28 → ℝ := fun e => cross (d e.1) (d e.2)
  let a := fun f : VoronoiFace d => ∑ e ∈ directedEdges (positiveTriangle f),v e
  have sumF := sum_faces_eq_boundary F (fun f => directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  change (∑ f∈F,a f) = ∑ e∈Geometry.CentralPatch.CentralPatchBoundary.rim d Q,v e at sumF
  rw [A.rim.rim_complete, Finset.sum_image (by
    intro i _ j _ h
    exact A.rim.vertex.injective (congrArg Prod.fst h))] at sumF
  have inside : (∑ f∈F,a f)/2 = shellArea A := by
    exact congrArg (fun x : ℝ => x/2) sumF
  have hmap : F.image Subtype.val = Geometry.CentralPatch.CentralPatchEuler.faceSets d Q := by
    ext t
    constructor
    · rintro ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨f.prop,(Finset.mem_filter.mp hf).2⟩
    · intro ht
      obtain ⟨ht,hq⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  have hcnt : F.card=(Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card := by
    rw [←hmap,Finset.card_image_of_injective _ Subtype.val_injective]
  have qcount := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card, h17] at qcount
  have qsize : Q.card = 11 := by dsimp [Q]; rw [full]; omega
  have fc := A.faces
  change (Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card+A.rim.size+2=2*Q.card at fc
  constructor
  · change F.card+A.rim.size=20
    omega
  change (∑ f∈F, a f/2)=shellArea A
  rw [←Finset.sum_div]
  exact inside

/-- The exterior faces consume at most one triangle allowance each. The
central area occurring in this identity is the same quantity charged by the
second row multiplier. -/
theorem exterior_bound (h17 : C.count=17) (full : originalBlock A.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) :
    (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2 ≤
      37*(triangleCap:ℝ)*upperRadius^2 - deficit A := by
  let Q := originalBlock A.root
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d Q
  let v : Fin 28 × Fin 28 → ℝ := fun e => cross (d e.1) (d e.2)
  let a := fun f : VoronoiFace d => ∑ e ∈ directedEdges (positiveTriangle f),v e
  obtain ⟨count,areas⟩ := patch_account A h17 full
  change F.card+A.rim.size=20 at count
  change (∑ f∈F,a f/2)=shellArea A at areas
  rw [←Finset.sum_div] at areas
  have faceCount := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have outcard : Fᶜ.card = 17+A.rim.size := by
    rw [Finset.card_compl,Fintype.card_coe]
    omega
  have cap (f : VoronoiFace d) : a f ≤ 2*(triangleCap:ℝ)*upperRadius^2 := by
    have h := Classification.FaceBudget.face_bound hn f
    have q := mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg upperRadius)
    calc
      a f ≤ 3 * Real.sqrt 3 / 2 * upperRadius ^ 2 := h
      _ = 2 * (3 * Real.sqrt 3 / 4 * upperRadius ^ 2) := by ring
      _ ≤ 2 * ((triangleCap : ℝ) * upperRadius ^ 2) :=
        mul_le_mul_of_nonneg_left q (by norm_num)
      _ = _ := by ring
  have outside := Finset.sum_le_sum (s:=Fᶜ) (fun f _ => cap f)
  rw [Finset.sum_const,outcard,nsmul_eq_mul] at outside
  push_cast at outside
  have parts := Finset.sum_add_sum_compl F a
  have total := Classification.FaceBudget.owner_eq_faces C hn (by norm_num [upperRadius,upperRadiusQ])
  change _ = ∑ f,a f at total
  unfold deficit
  nlinarith only [total,areas,parts,outside]

theorem paid {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)
    (O : Reading 17 C.count rev) (h17 : C.count=17) (width : 34+k≤86)
    (full : originalBlock A.root=interiorSites d) (hn : NormalizedCover d upperRadius)
    (hu : σ≤upperRadius) (H : Faces A S O) (cut : ℚ) (coveredDeficit : (cut:ℝ)*upperRadius^2≤deficit A)
    (q : Charge) (entry : (Classification.AnnularRodRows.test 17 (fun i => A.advance (S.map i)) q || reduced k cut q)=true) :
    q.Physical (Classification.AnnularRodRows.point A S O) := by
  have hk : k=A.rim.size := by simpa using Fintype.card_congr S.map
  rcases Bool.or_eq_true_iff.mp entry with basic | special
  · exact Classification.AnnularRodRows.physical A S O width h17 hu hn H q basic
  cases q with
  | upperArea arcs w c =>
    rcases of_decide_eq_true
      (p := (arcs=cycle 17 17 ∧ c=37*triangleCap-cut) ∨
            (arcs=cycle 34 k ∧ c=(20-(k:ℚ))*triangleCap-cut)) special
        with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _ ≤ _
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O width),
        area_read O (fun j => d (C.owner j))]
      simp only [←(boundary_next_eq_finRotate C)]
      change _ ≤ ((37*triangleCap-cut:ℚ):ℝ)*upperRadius^2
      push_cast
      linarith only [exterior_bound A h17 full hn,coveredDeficit]
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _ ≤ _
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.rim A S O width),
        area_read S (fun j => d (A.rim.vertex j))]
      change shellArea A ≤ ((((20-(k:ℚ))*triangleCap-cut):ℚ):ℝ)*upperRadius^2
      rw [hk]
      push_cast
      unfold deficit at coveredDeficit
      calc
        shellArea A ≤ (20 - (A.rim.size : ℝ)) * (triangleCap : ℝ) * upperRadius ^ 2 -
            (cut : ℝ) * upperRadius ^ 2 := by linarith only [coveredDeficit]
        _ = _ := by unfold triangleCap; ring
  | _ => contradiction

/-- A price row accepting the charged central deficit bounds that deficit
at the original ring, in both orientations and for the same set of faces. -/
theorem less_of_checked {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)
    (h17 : C.count=17) (width : 34+k≤86) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (span : ∀ i,A.advance i≤3) (cut : ℚ)
    (r : Row) (checked : check r=true)
    (ok : rowCheck k cut r=true) (key : r.key=appendDigits "" (word A S)) :
    deficit A < (cut:ℝ)*upperRadius^2 := by
  by_contra! coveredDeficit
  obtain ⟨O,H⟩ := actual_faces A S h17 (NeZero.pos k) full ho
  let g := fun i : Fin k => A.advance (S.map i)
  have digits : (fun i : Fin k => Classification.WordKey.digit k r.key i.val) = g := by
    funext i
    rw [key]
    exact Classification.WordKey.of_digits g (fun j => by dsimp [g]; have := span (S.map j); omega) i
  have hk : k=A.rim.size := by simpa using Fintype.card_congr S.map
  apply excludes r checked (Classification.AnnularRodRows.point A S O)
  intro q hq
  have entry := List.all_eq_true.mp ok q hq
  rw [digits] at entry
  exact paid A S O h17 width full hn hu H cut coveredDeficit q entry

theorem less_of_row {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)
    (h17 : C.count=17) (width : 34+k≤86) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (span : ∀ i,A.advance i≤3) (cut : ℚ)
    {ks : List Nat} (B : Block ks) (r : Row) (hr : r∈B.rows)
    (ok : rowCheck k cut r=true) (key : r.key=appendDigits "" (word A S)) :
    deficit A < (cut:ℝ)*upperRadius^2 :=
  less_of_checked A S h17 width full ho hn hu span cut r (B.checked_rows r hr) ok key

end
end DiskCovering.N28.Lower.B17.AnnularDeficit
