module

public import DiskCovering.N26.Lower.B16.FanPrices.Chart

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (FanPacket)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream
open DiskCovering.N26.Lower.Residual.FanTopology (Face Faces)
open scoped BigOperators

/-- Addresses 0 through 34 can be used for original face witnesses.
    The dynamic origin of the pin and site ranges keeps active Schur pivots consecutive. -/
abbrev Vertex := Fin 80
def ix (i : Nat) : Vertex := ⟨i%80,by omega⟩
def ringAt (base : Nat) : List (Vertex × Vertex) :=
  (List.range 16).map fun i => (ix (base+i),ix (base+(i+1)%16))
def edgesAt (base : Nat) (f : Face) : List (Vertex × Vertex) :=
  [(ix (base+f.a),ix (base+f.b)),(ix (base+f.b),ix (base+f.c)),(ix (base+f.c),ix (base+f.a))]

structure PriceRow where
  faces : Faces
  hundredths : Nat
  weights : List (Nat × Int)

def PriceRow.atoms (p : PriceRow) : List (Charge 80) :=
  let pin := p.faces.length
  let site := pin+16
  let pinRods := (List.range 16).flatMap fun i =>
    [Charge.rod (ix (pin+i)) (ix (site+i)), .rod (ix (pin+i)) (ix (site+(i+1)%16))]
  let corners := p.faces.zipIdx.flatMap fun (f,j) =>
    [Charge.rod (ix j) (ix (site+f.a)), .rod (ix j) (ix (site+f.b)), .rod (ix j) (ix (site+f.c))]
  pinRods ++ corners ++ (List.range 16).map (fun i => .pinUnit (ix (pin+i)) false) ++ [.allFaces,.remainingFaces]

def signedPrice (atoms : List (Charge 80)) (w : Nat × Int) : Option (Nat × Charge 80) := do
  let q ← atoms[w.1]?
  if w.2>0 then return (w.2.natAbs,q)
  if w.2=0 then none else
    match q with
    | .pinUnit i false => some (w.2.natAbs,.pinUnit i true)
    | _ => none

def PriceRow.fan (p : PriceRow) : Option (FanPacket 80) := do
  let prices ← p.weights.mapM (signedPrice p.atoms)
  let n := p.faces.length
  return ⟨⟨ringAt n,ringAt (n+16),p.faces.flatMap (edgesAt (n+16)),34-n,34⟩,prices⟩

def PriceRow.coeff (p : PriceRow) : ℚ := p.hundredths/100
def floorAt (c : ℚ) : ℚ := if c=0 then 3027482628/10^9 else
  (16/2)*(382683432365089/10^15+c*(1-923879532511287/10^15))

def PriceRow.verified (p : PriceRow) : Bool :=
  match p.fan with
  | none => false
  | some packet => (decide (p.coeff=0 ∨ 52/100≤p.coeff) && agrees p.faces packet) &&
      DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check packet.source 100000000 p.coeff (floorAt p.coeff) packet.prices

def readFace : Reader Face := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  let (d,c) ← readNat c
  return (⟨a,b,d⟩,c)
def readWeight : Reader (Nat × Int) := fun c => do
  let (i,c) ← readNat c
  let (w,c) ← readInt c
  return ((i,w),c)
def readRow : Reader PriceRow := fun c => do
  let (fs,c) ← readList readFace c
  let (n,c) ← readNat c
  let (ws,c) ← readList readWeight c
  return (⟨fs,n,ws⟩,c)
def rows (blob : Payload) : List PriceRow := (parse blob (readList readRow)).getD []
def accepted (blob : Payload) : Bool :=
  match parse blob (readList readRow) with
  | none => false
  | some xs => xs.all PriceRow.verified

theorem row_pass {blob : Payload} (ok : accepted blob=true) {p : PriceRow} (hp : p∈rows blob) :
    p.verified=true := by
  cases h : parse blob (readList readRow) with
  | none => simp [rows,h] at hp
  | some xs =>
    exact List.all_eq_true.mp (by simpa [accepted,h] using ok) p (by simpa [rows,h] using hp)

noncomputable section
theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (p : PriceRow) (v : p.verified=true)
    (T : Chart D p.faces) (hm : D.m=26) (hb : D.B=16) (cap : R≤workingUpper) : False := by
  cases h : p.fan with
  | none => simp [PriceRow.verified,h] at v
  | some q =>
    obtain ⟨hc,ok⟩ := Bool.and_eq_true_iff.mp (by simpa only [PriceRow.verified,h] using v)
    obtain ⟨dom,bind⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨E⟩ := T.realization.embedding q bind hb
    apply DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.sound q.source 100000000 p.coeff (floorAt p.coeff) q.prices ok E.areaMap.z
      (fun e he => E.areaMap.row_valid hm cap e.2 (E.charged e he))
    rw [E.pin_sum_pair.1,E.pin_sum_pair.2]
    rcases of_decide_eq_true dom with hz|hpos
    · simpa [floorAt,hz] using (B15.Physical.Residual.B15Physical.unpriced_lower (D:=D) cap)
    · have hn : p.coeff≠0 := by linarith
      have hreal : (52:ℝ)/100≤(p.coeff:ℝ) := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hpos
      simpa [floorAt,hn] using priced_lower (D:=D) cap hb (p.coeff:ℝ) hreal

end
end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
