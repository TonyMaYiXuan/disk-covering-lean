module

public import DiskCovering.N24.Lower.B14.Shared.Catalogue
public import DiskCovering.N24.Lower.Exact.Kernels.Triangles.Catalog
meta import DiskCovering.N24.Lower.B14.Shared.Catalogue
meta import DiskCovering.N24.Lower.Exact.Kernels.Triangles.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.Geometry.UnitDiskVoronoi B13.OriginalTriangle DiskCovering.Geometry.Radial.RadialNormalization
/-- Each price from the 924-entry table is valid on the same two physical
endpoints and their two actual original faces. The owner corner is zero-priced. -/
theorem shared_actual (x y : Fin 11) (z : Fin 14) (order : x≤y)
    {n : ℕ} {d : Fin n→Point} {r U : ℝ} (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover d r)
    (hr : 0<r) (hu : 0<U) (hU : r≤U)
    {f g : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace d} {a b c e : Fin n}
    (F : f.val={a,b,c}) (G : g.val={a,b,e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2 + (SharedPacket.price x:ℝ)*B13.OriginalTriangle.corner f a +
      (SharedPacket.price y:ℝ)*B13.OriginalTriangle.corner f b +
      (SharedPacket.price z:ℝ)*B13.OriginalTriangle.corner f c +
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area g/U^2 + (SharedPacket.price x:ℝ)*B13.OriginalTriangle.corner g a +
      (SharedPacket.price y:ℝ)*B13.OriginalTriangle.corner g b) ≤ (Leaf.actual.shared x y z:ℝ)/10^12 := by
  obtain ⟨row,ok,px,py,pz⟩ := Shared.row x y z order
  simpa only [px,py,pz] using SharedPacket.Row.sound ok h hr hu hU F G ab ac bc ae be


namespace FacePrices
open DiskCovering.N24.Lower.B14.SharedPacket DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice

def readTriangle (x y z : Fin 14) : Option Certificate :=
  let T:=DiskCovering.N24.Lower.Exact.Kernels.Triangles.table.val
  let k:=triangleIndex x.val y.val z.val
  if h : k<T.size then some (T.get ⟨k,h⟩).proof else none

def key (x y z : Fin 14) : Bool :=
  match readTriangle x y z with
  | none => false
  | some C=>«matches» C (price x) (price y) (price z) &&
      decide (C.upper=(DiskCovering.N24.Lower.B14.Leaf.actual.triangle x y z:ℚ)/10^12)

theorem checked_keys : ∀ x y z : Fin 14,x≤y → y≤z → key x y z=true := by native_decide

private theorem read_ok {x y z : Fin 14} {C : Certificate} (found : readTriangle x y z=some C) : C.check=true := by
  dsimp only [readTriangle] at found
  split at found
  · cases found
    exact DiskCovering.N24.Lower.Exact.Kernels.Triangles.table.property _
  · contradiction

def Single (x y z : Fin 14) : Prop :=
  ∀ {n : ℕ} {d : Fin n→Point} {r U : ℝ},NormalizedCover d r → 0<r → 0<U → r≤U →
    ∀ {f : VoronoiFace d} {a b c : Fin n},f.val={a,b,c} → a≠b → a≠c → b≠c →
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2 + (price x:ℝ)*corner f a + (price y:ℝ)*corner f b +
        (price z:ℝ)*corner f c ≤ (DiskCovering.N24.Lower.B14.Leaf.actual.triangle x y z:ℝ)/10^12

private theorem sorted (x y z : Fin 14) (xy : x≤y) (yz : y≤z) : Single x y z := by
  intro n d r U h hr hu hU f a b c F ab ac bc
  have bound:=checked_keys x y z xy yz
  cases row : readTriangle x y z with
  | none => simp [key,row] at bound
  | some C =>
    simp only [key,row,Bool.and_eq_true_iff,decide_eq_true_eq] at bound
    have result:=DiskCovering.N24.Lower.B14.SharedPacket.separate_one h hr hu hU F ab ac bc (read_ok row) bound.1
    rw [bound.2] at result
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat] using result

private theorem first (x y z : ℕ) : DiskCovering.N24.Lower.B14.Leaf.actual.triangle y x z=DiskCovering.N24.Lower.B14.Leaf.actual.triangle x y z := by
  rw [DiskCovering.N24.Lower.B14.Leaf.actual]
  change DiskCovering.N24.Lower.B14.Leaf.raw.triangle[triangleIndex y x z]?.getD 0=DiskCovering.N24.Lower.B14.Leaf.raw.triangle[triangleIndex x y z]?.getD 0
  simp only [triangleIndex,min_left_comm y x,max_left_comm y x,Nat.add_comm y x]

private theorem last (x y z : ℕ) : DiskCovering.N24.Lower.B14.Leaf.actual.triangle x z y=DiskCovering.N24.Lower.B14.Leaf.actual.triangle x y z := by
  rw [DiskCovering.N24.Lower.B14.Leaf.actual]
  change DiskCovering.N24.Lower.B14.Leaf.raw.triangle[triangleIndex x z y]?.getD 0=DiskCovering.N24.Lower.B14.Leaf.raw.triangle[triangleIndex x y z]?.getD 0
  simp only [triangleIndex,min_comm z y,max_comm z y,Nat.add_right_comm x z y]

private theorem swap12 {x y z : Fin 14} (valid : Single y x z) : Single x y z := by
  intro n d r U h hr hu hU f a b c F ab ac bc
  have H:=valid h hr hu hU (F.trans (Finset.insert_comm ..)) ab.symm bc ac
  rw [first] at H
  linarith only [H]

private theorem swap23 {x y z : Fin 14} (valid : Single x z y) : Single x y z := by
  intro n d r U h hr hu hU f a b c F ab ac bc
  have F' : f.val={a,c,b}:=by rw [F,Finset.pair_comm b c]
  have H:=valid h hr hu hU F' ac ab bc.symm
  rw [last] at H
  linarith only [H]

/-- All orders of the three original sites use the certificate for their
sorted price triple. The area and the actual angle incidences stay attached. -/
theorem single (x y z : Fin 14) : Single x y z := by
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact sorted x y z xy yz
    · rcases le_total x z with xz|zx
      · exact swap23 (sorted x z y xz zy)
      · exact swap23 (swap12 (sorted z x y zx xy))
  · rcases le_total x z with xz|zx
    · exact swap12 (sorted y x z yx xz)
    · rcases le_total y z with yz|zy
      · exact swap12 (swap23 (sorted y z x yz zx))
      · exact swap12 (swap23 (swap12 (sorted z y x zy yx)))

/-- The two shell ends may occur in either order in a physical face.
The selected third price still belongs to the same central vertex. -/
theorem pair (x y : Fin 11) (z : Fin 14)
    {n : ℕ} {d : Fin n→Point} {r U : ℝ} (h : NormalizedCover d r)
    (hr : 0<r) (hu : 0<U) (hU : r≤U)
    {f g : VoronoiFace d} {a b c e : Fin n}
    (F : f.val={a,b,c}) (G : g.val={a,b,e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2 + (price x:ℝ)*corner f a + (price y:ℝ)*corner f b +
      (price z:ℝ)*corner f c +(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area g/U^2 + (price x:ℝ)*corner g a +
      (price y:ℝ)*corner g b) ≤ (DiskCovering.N24.Lower.B14.Leaf.actual.shared x y z:ℝ)/10^12 := by
  rcases le_total x y with ordered|ordered
  · exact shared_actual x y z ordered h hr hu hU F G ab ac bc ae be
  · have eq : DiskCovering.N24.Lower.B14.Leaf.actual.shared y x z=DiskCovering.N24.Lower.B14.Leaf.actual.shared x y z := by
      rw [DiskCovering.N24.Lower.B14.Leaf.actual]
      change DiskCovering.N24.Lower.B14.Leaf.raw.shared[sharedIndex y x z]?.getD 0=DiskCovering.N24.Lower.B14.Leaf.raw.shared[sharedIndex x y z]?.getD 0
      simp only [sharedIndex,min_comm y.val x.val,max_comm y.val x.val]
    have H:=shared_actual y x z ordered h hr hu hU (F.trans (Finset.insert_comm ..))
      (G.trans (Finset.insert_comm ..)) ab.symm bc ac be ae
    rw [eq] at H
    linarith only [H]

end FacePrices
end DiskCovering.N24.Lower.B14
