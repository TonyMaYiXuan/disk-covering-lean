module

public import DiskCovering.N24.Lower.B14.SharedPrice
public import DiskCovering.N24.Lower.B14.Leaf.Tables
public import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SharedPacket
open DiskCovering.N24.Lower.B14.SharedEdge Exact.Certificate.CompactStream DiskCovering.Exact.Interval DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice DiskCovering.Exact.Certificate.IndexedBlocks B13.OriginalTriangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization

inductive Mode where
  | separate (first second : Certificate)
  | joint (mean : Certificate) (scalar : ScalarSupport)
structure Row where
  a : Nat
  b : Nat
  c : Nat
  target : Int
  mode : Mode

def frac (z : Int) : ℚ := (z:ℚ)/10^24
def price (i : Nat) : ℚ := ((i:ℚ)-4)/8
def readBound : Reader Bounds := fun c => do
  let (a,c) ← readInt c
  let (b,c) ← readInt c
  return (⟨frac a,frac b⟩,c)
def readCorner : Reader Corner := fun c => do
  let (r,c) ← readInt c
  let (p,c) ← readInt c
  let (s,c) ← readBound c
  let (k,c) ← readBound c
  return (⟨frac r,frac p,s,k⟩,c)
def readTriangle : Reader Certificate := fun c => do
  let (x,c) ← readCorner c
  let (y,c) ← readCorner c
  let (z,c) ← readCorner c
  let (m,c) ← readInt c
  let (u,c) ← readInt c
  return (⟨x,y,z,frac m,(u:ℚ)/(2*10^12)⟩,c)
def readRow : Reader Row := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  let (j,c) ← readNat c
  let (t,c) ← readInt c
  let (m,c) ← readNat c
  let (d,c) ← readTriangle c
  match m with
  | 0 =>
    let (e,c) ← readTriangle c
    return (⟨a,b,j,t,.separate d e⟩,c)
  | 1 =>
    let (r,c) ← readInt c
    let (s,c) ← readBound c
    let (k,c) ← readBound c
    return (⟨a,b,j,t,.joint d ⟨frac r,s,k⟩⟩,c)
  | _ => none
def decode (p : Payload) := parse p (readList readRow)
def «matches» (c : Certificate) (p q u : ℚ) :=
  decide (c.a.price=p ∧ c.b.price=q ∧ c.c.price=u)
def Row.ceiling (r : Row) : ℚ := (r.target:ℚ)/10^12
def Row.methodCheck (r : Row) : Bool :=
  let p := price r.a
  let q := price r.b
  let u := price r.c
  match r.mode with
  | .separate x y =>
    x.check && y.check && «matches» x p q u && «matches» y p q 0 && decide (x.upper+y.upper≤r.ceiling)
  | .joint x m =>
    x.check && m.check && «matches» x p q (u/2) &&
      decide (p≤q ∧ |u|^2≤3 ∧ 2*x.upper≤r.ceiling ∧ mixedCap p q u 0 (m.cap |u|)≤r.ceiling)
def Row.check (r : Row) : Bool :=
  decide (r.a≤r.b ∧ r.b<11 ∧ r.c<14 ∧ DiskCovering.N24.Lower.B14.Leaf.actual.shared r.a r.b r.c=r.target) && r.methodCheck

def atKey (t : Block Row) (a b : Fin 11) (c : Fin 14) : Bool :=
  let j := sharedIndex a b c
  if h : j<t.size then
    let r := t.get ⟨j,h⟩
    decide (r.a=a.val ∧ r.b=b.val ∧ r.c=c.val)
  else false

theorem lookup {t : Block Row} (ok : t.All (fun r => r.check=true)) {a b : Fin 11} {c : Fin 14}
    (k : atKey t a b c=true) : ∃ r : Row,r.check=true ∧ r.a=a.val ∧ r.b=b.val ∧ r.c=c.val := by
  unfold atKey at k
  dsimp only at k
  split at k
  · exact ⟨_,ok _,of_decide_eq_true k⟩
  · contradiction

noncomputable section
theorem separate_one {n : ℕ} {d : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover d r) (hr : 0<r) (hu : 0<U) (hU : r≤U)
    {f : VoronoiFace d} {a b c : Fin n} (hf : f.val={a,b,c})
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {C : Certificate} (ok : C.check=true) {p q u : ℚ} (prices : «matches» C p q u=true) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2+(p:ℝ)*corner f a+(q:ℝ)*corner f b+(u:ℝ)*corner f c ≤ (C.upper:ℝ) := by
  obtain ⟨za,zb,zc⟩ := of_decide_eq_true prices
  have H := certificate_sound C ok (corner_mem f a).1 (corner_mem f b).1 (corner_mem f c).1
    (sum_angles h hf ab ac bc)
  rw [za,zb,zc] at H
  have non (i : Fin n) := Real.sin_nonneg_of_nonneg_of_le_pi (corner_mem f i).1 (corner_mem f i).2
  have area0 : 0≤DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (non a)) (non b)) (non c)
  have co := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hU 2) area0
  have A : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2≤DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c) := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    simpa [mul_comm (U^2)] using (area_le h hr hf).trans co
  linarith only [H,A]

/-- Use the very same two endpoint labels in both original angle budgets. -/
theorem Row.sound {r : Row} (accept : r.check=true) {n : ℕ} {d : Fin n→Point} {ρ U : ℝ}
    (h : NormalizedCover d ρ) (hr : 0<ρ) (hu : 0<U) (hU : ρ≤U)
    {f g : VoronoiFace d} {a b c e : Fin n} (F : f.val={a,b,c}) (G : g.val={a,b,e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2 + (price r.a:ℝ)*corner f a + (price r.b:ℝ)*corner f b + (price r.c:ℝ)*corner f c +
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area g/U^2 + (price r.a:ℝ)*corner g a + (price r.b:ℝ)*corner g b) ≤
    (DiskCovering.N24.Lower.B14.Leaf.actual.shared r.a r.b r.c:ℝ)/10^12 := by
  obtain ⟨key,mode⟩ := Bool.and_eq_true_iff.mp accept
  obtain ⟨_,_,_,eq⟩ := of_decide_eq_true key
  rw [eq]
  have value : ((r.target:ℝ)/10^12)=(r.ceiling:ℝ) := by simp [Row.ceiling]
  rw [value]
  cases branch : r.mode with
  | separate x y =>
    simp only [Row.methodCheck,branch,Bool.and_eq_true,decide_eq_true_eq] at mode
    obtain ⟨⟨⟨⟨xc,yc⟩,xp⟩,yp⟩,cap⟩ := mode
    have j := separate_one h hr hu hU F ab ac bc xc xp
    have k := separate_one h hr hu hU G ab ae be yc yp
    have bnd : (x.upper:ℝ)+(y.upper:ℝ)≤(r.ceiling:ℝ) := by exact_mod_cast cap
    norm_num at k
    linarith only [j,k,bnd]
  | joint x m =>
    simp only [Row.methodCheck,branch,Bool.and_eq_true,decide_eq_true_eq] at mode
    obtain ⟨⟨⟨xc,mc⟩,xp⟩,pq,hd,dk,hcap⟩ := mode
    obtain ⟨pa,pb,pc⟩ := of_decide_eq_true xp
    have J := pair_sound h hu hU F G ab ac bc ae be (price r.a) (price r.b) (price r.c) 0 r.ceiling
      pq (by simpa using hd) x xc pa pb (by simpa using pc) dk m mc (by simpa using hcap)
    simpa using J

end
end DiskCovering.N24.Lower.B14.SharedPacket
