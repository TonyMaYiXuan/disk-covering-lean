module

public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
public import DiskCovering.N28.Lower.B16.LowDegree.Marked9
meta import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
meta import DiskCovering.N28.Lower.B16.LowDegree.Marked9

@[expose] public section

/-! Identify the geometric content of the existing weak nine-shell rows, including
both signed polygons and their exact rational capacities. All prices come from the compact Schur-certified Marked9 family. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.WeakNine
open Root (upperRadius)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus DiskCovering.N28.Lower.Energy.Area.Annulus.Weak
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Classification.ActualCentral DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading

inductive Shape where
  | eqPair (h x y : Site)
  | unit (h : Site)
  | face (x y z : Site)
  | area (cycle : List Arc) (capacity : ℚ)
  | wind (cycle : List Arc)
  deriving DecidableEq

def shape : Charge → Option Shape
  | .equalPair h x y _ _ _ => some (.eqPair h x y)
  | .diagonal h _ => some (.unit h)
  | .face x y z _ _ _ _ => some (.face x y z)
  | .upperArea p _ c => some (.area p c)
  | .winding p _ => some (.wind p)
  | _ => none

def Shape.Holds (z : Site → Point) : Shape → Prop
  | .eqPair h x y => sqDist (z h) (z x)=sqDist (z h) (z y) ∧ sqDist (z h) (z x)≤(U:ℝ)^2
  | .unit h => sqNorm (z h)=1
  | .face a b c => ∃ p : Point,sqDist p (z a)=sqDist p (z b) ∧
      sqDist p (z a)=sqDist p (z c) ∧ sqDist p (z a)≤(U:ℝ)^2
  | .area p c => DiskCovering.N28.Lower.Energy.Area.Network.area p z≤(c:ℝ)*(U:ℝ)^2
  | .wind p => OrderedWinding p z

theorem physical_iff {q : Charge} {f : Shape} (h : shape q=some f) (z : Site → Point) :
    q.Physical z ↔ f.Holds z := by
  cases q <;> simp only [shape,Option.some.injEq,reduceCtorEq] at h <;> subst f <;> rfl

/-- Big-endian ASCII `weak:` followed by the nine source digits. -/
def decodeWord (key : Nat) : Option (List Nat) :=
  if key/256^9=512801991482 then
    some (List.ofFn fun j : Fin 9 => key/256^(8-j.val)%256-48)
  else none

def sourceWords : List (List Nat) := DiskCovering.N28.Lower.B16.LowDegree.Marked9.keyGroups.flatten.filterMap decodeWord

theorem count : sourceWords.length=676 := by native_decide

private def compares (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) : Bool :=
  match decodeWord r.key with
  | none => true
  | some w => r.charges.all (fun q => (shape q).isSome) &&
      decide (r.charges.map shape = (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.list ⟨w,#[]⟩).map shape)

/-- Re-decode the geometric charge projections blockwise. This does not run
any matrix elimination or canonicalization of cyclic readings. -/
private theorem compares_all : DiskCovering.N28.Lower.B16.LowDegree.Marked9.blocks.all (fun b => b.2.rows.all compares)=true := by
  simp only [DiskCovering.N28.Lower.B16.LowDegree.Marked9.blocks,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals native_decide

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}

theorem excludes {w : List Nat} (hw : w∈sourceWords) (L : Layout A w)
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) : False := by
  obtain ⟨k,hk,hkw⟩ := List.mem_filterMap.mp hw
  obtain ⟨b,hb,r,hr,he,hno⟩ := DiskCovering.N28.Lower.B16.LowDegree.Marked9.at_key k hk
  have hh := List.all_eq_true.mp (List.all_eq_true.mp compares_all b hb) r hr
  rw [compares,he,hkw] at hh
  obtain ⟨hall,heq⟩ := Bool.and_eq_true_iff.mp hh
  have hmap := of_decide_eq_true heq
  apply hno L.point
  intro q hq
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall q hq)
  have hmem : some f ∈ r.charges.map shape := hf ▸ List.mem_map_of_mem hq
  rw [hmap] at hmem
  obtain ⟨v,hv,hs⟩ := List.mem_map.mp hmem
  exact (physical_iff hf _).mpr ((physical_iff hs _).mp (L.physical (s:=⟨w,#[]⟩) hc hu hz hd v hv))

theorem source_excludes {k : ℕ} {rev : Bool} (A : Frame d σ C) (h16 : C.count=16)
    (O : Reading 16 C.count rev) (S : Reading k A.rim.size rev) (hk : k≤11)
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    (hw : originalWord A O S∈sourceWords) : False :=
  excludes hw (originalLayout A h16 O S hk) hc hu hz hd

theorem advance_excludes {k : ℕ} {rev : Bool} (A : Frame d σ C) (S : Reading k A.rim.size rev)
    (h16 : C.count = 16) (hk : 0 < k ∧ k ≤ 11)
    (full : originalBlock A.root = interiorSites d) (empty : IsEmpty (OwnerFace d))
    (hc : NormalizedCover d upperRadius) (hu : σ ≤ upperRadius) {z : Fin 28}
    (hz : z ∉ unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card = 4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card = 5) :
    Classification.AnnularReading.word A S ∉ sourceWords := by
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
  intro hm
  exact source_excludes A h16 O S hk.2 hc hu hz hd (word_id.symm ▸ hm)

end
end DiskCovering.N28.Lower.B16.LowDegree.WeakNine
