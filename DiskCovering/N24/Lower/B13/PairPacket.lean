module

public import DiskCovering.N24.Lower.B13.PairData
public import DiskCovering.N24.Lower.B14.SharedPacket
meta import DiskCovering.N24.Lower.B13.PairData
meta import DiskCovering.N24.Lower.B14.SharedPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B13.PairPacket
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream B14.SharedEdge B14.SharedPacket DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice DiskCovering.N24.Lower.B13.OriginalTriangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization

structure Row where
  source : ℕ
  p : ℚ
  q : ℚ
  u : ℚ
  w : ℚ
  upper : ℚ
  triangle : Certificate
  tangent : ScalarSupport

def readRow : Reader Row := fun c => do
  let (i,c) ← readNat c
  let (p,c) ← readInt c
  let (q,c) ← readInt c
  let (u,c) ← readInt c
  let (w,c) ← readInt c
  let (upper,c) ← readInt c
  let (tri,c) ← readTriangle c
  let (t,c) ← readInt c
  let (sn,c) ← readBound c
  let (cs,c) ← readBound c
  return (⟨i,frac p,frac q,frac u,frac w,(upper:ℚ)/10^12,tri,⟨frac t,sn,cs⟩⟩,c)

def Row.check (r : Row) : Bool :=
  r.triangle.check && r.tangent.check && decide (r.p≤r.q ∧ |r.u-r.w|^2≤3 ∧
    r.triangle.a.price=r.p ∧ r.triangle.b.price=r.q ∧ r.triangle.c.price=(r.u+r.w)/2 ∧
    2*r.triangle.upper≤r.upper ∧ mixedCap r.p r.q r.u r.w (r.tangent.cap |r.u-r.w|)≤r.upper)

def rows : List Row := (parse DiskCovering.N24.Lower.B13.PairData.data (readList readRow)).getD []
theorem size : rows.length=5 := by native_decide
def row (i : Fin 5) : Row := rows.get ⟨i.val,by rw [size]; exact i.isLt⟩
theorem accepted : ∀ i : Fin 5,(row i).check=true := by native_decide

theorem row_sound (i : Fin 5) {n : ℕ} {d : Fin n→Point} {ρ U : ℝ}
    (h : NormalizedCover d ρ) (hu : 0<U) (hU : ρ≤U)
    {f g : VoronoiFace d} {a b c e : Fin n} (F : f.val={a,b,c}) (G : g.val={a,b,e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e) :
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2+((row i).p:ℝ)*corner f a+((row i).q:ℝ)*corner f b+((row i).u:ℝ)*corner f c)+
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area g/U^2+((row i).p:ℝ)*corner g a+((row i).q:ℝ)*corner g b+((row i).w:ℝ)*corner g e)≤
      ((row i).upper:ℝ) := by
  have ok := accepted i
  simp only [Row.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨x,t⟩,pq,hd,pa,pb,pc,kt,km⟩ := ok
  exact pair_sound h hu hU F G ab ac bc ae be _ _ _ _ _ pq hd _ x pa pb pc kt _ t km

end DiskCovering.N24.Lower.B13.PairPacket
