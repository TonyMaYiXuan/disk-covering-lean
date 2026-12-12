module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ticks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan

structure Row where
  wx : ℤ
  kx : ℤ
  wy : ℤ
  ky : ℤ
  wz : ℤ
  kz : ℤ
  raw : ℤ
  fare : ℤ
  deriving DecidableEq

def Row.maxRate (r : Row):ℚ:=((max r.wx (max r.wy r.wz):ℤ):ℚ)/10000
def Row.error (r : Row):ℚ:=(3+|(r.kx:ℚ)/10000|+|(r.ky:ℚ)/10000|+|(r.kz:ℚ)/10000|)*(3.141593/192)^2/4

def check (r : Row):Bool:=decide (piBill r.maxRate≤(r.raw:ℚ)/1000000 ∧ (r.raw:ℚ)/1000000+r.error≤(r.fare:ℚ)/1000000) &&
  grid r.wx r.wy r.wz r.kx r.ky r.kz (20000*r.raw)

theorem paid {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b) (hU : D.rho<upperRadius) (r : Row) (ok : check r=true)
    (f : D.Face) {x y z : Fin D.m} (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+rate r.wx*angleAt x f+rate r.wy*angleAt y f+rate r.wz*angleAt z f+
      (rate r.kx*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y+rate r.ky*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z+rate r.kz*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x)/4≤(r.fare:ℝ)/1000000:=by
  obtain ⟨a,g⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨base,est⟩:=of_decide_eq_true a
  have scale : money (20000*r.raw)=(r.raw:ℝ)/1000000:=by dsimp only [money];push_cast; ring
  have maxW : max (rate r.wx) (max (rate r.wy) (rate r.wz))=(r.maxRate:ℝ):=by
    dsimp only [rate,Row.maxRate]
    push_cast
    rw [max_div_div_right (by norm_num : (0:ℝ)≤10000),max_div_div_right (by norm_num : (0:ℝ)≤10000)]
  have zero : max (rate r.wx) (max (rate r.wy) (rate r.wz))*Real.pi≤money (20000*r.raw):=by
    rw [maxW,scale];exact (pi_bound r.maxRate).trans (by exact_mod_cast base)
  have e : 0≤DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 192 (rate r.kx) (rate r.ky) (rate r.kz):=by dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error];positivity
  have S:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.face_price D hU f xf yf zf xy xz yz 192 (by decide) _ _ _ _ _ _ _ (zero.trans (le_add_of_nonneg_right e))
    (fun i j h eq=>grid_sound g eq)
  rw [scale] at S
  have T : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 192 (rate r.kx) (rate r.ky) (rate r.kz)≤(r.error:ℝ):=by
    let K:=(3+|rate r.kx|+|rate r.ky|+|rate r.kz|)/4
    have p : 0≤K:=by dsimp only [K];positivity
    have pi:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
    have v:=mul_le_mul_of_nonneg_left pi p
    dsimp only [K,rate] at v
    dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error,Row.error,rate]
    push_cast
    linarith only [v]
  have B : (r.raw:ℝ)/1000000+(r.error:ℝ)≤(r.fare:ℝ)/1000000:=by exact_mod_cast est
  linarith only [S,T,B]


def readRowStream : StateT Exact.Certificate.CompactStream.Cursor Option Row := do
  return ⟨←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt⟩

def decodeStream (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRowStream)

def acceptsStream (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  ((decodeStream p).map (fun rows => rows.all check)).getD false

def certifiedStream (p : Exact.Certificate.CompactStream.Payload) (ok : acceptsStream p = true) :
    {rows : List Row // rows.all check = true} := by
  refine ⟨(decodeStream p).getD [], ?_⟩
  cases e : decodeStream p with
  | none => simp [acceptsStream, e] at ok
  | some rows => simpa only [acceptsStream, e, Option.map_some, Option.getD_some] using ok

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces
