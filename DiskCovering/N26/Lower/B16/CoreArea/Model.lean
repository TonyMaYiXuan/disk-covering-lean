module

public import DiskCovering.N26.Lower.B16.Ring.Available

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CoreArea.Residual.B16CoreArea
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Ring.Residual.B16Ring Uniform.Residual.B16Uniform Classification.Uniform DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

structure Price where
  chord : Bool
  packet : Packet

def Price.rate (e : Price) : ℚ := if e.chord then 11/20 else 0
def Price.floor (e : Price) : ℚ := if e.chord then 33963975/10000000 else 30274826/10000000
def Price.check (e : Price) : Bool := e.packet.paid.all (fun x => cornerOK e.packet x.2) &&
  DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check source 100000 e.rate e.floor e.packet.charges

def readPrice : Reader Price := fun c => do
  let (ch,c) ← readNat c
  guard (ch≤1)
  let (p,c) ← readPacket c
  return (⟨ch==1,p⟩,c)

def prices (code : Payload) := (parse code (readList readPrice)).getD []
def valid (code : Payload) : Bool :=
  match parse code (readList readPrice) with | none => false | some l => l.all Price.check

theorem valid_price (code : Payload) (ok : valid code=true) (e : Price) (h : e∈prices code) : e.check=true := by
  cases p : parse code (readList readPrice) with
  | none => simp [valid,p] at ok
  | some l =>
    have all : l.all Price.check=true := by simpa [valid,p] using ok
    exact List.all_eq_true.mp all _ (by simpa [prices,p] using h)

theorem sound {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : List (Finset Center)}
    (e : Price) (ok : e.check=true) (T : RealizationOf D fs)
    (hit : present e.packet fs=true) (cap : R≤workingUpper) : False := by
  obtain ⟨corners,psd⟩ := Bool.and_eq_true_iff.mp ok
  let p := e.packet
  apply DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.sound source 100000 e.rate e.floor p.charges psd (placement T p)
  · intro r hr
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hr
    exact charge_valid T p a.2 (List.all_eq_true.mp corners _ mem) hit cap
  · cases h : e.chord
    · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,at_pin,Price.rate,Price.floor,h,Bool.false_eq_true,ite_false,
        Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,zero_mul,add_zero] using circle_lower_tight T cap
    · simpa only [source,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,at_pin,Price.rate,Price.floor,h,ite_true,Rat.cast_div,Rat.cast_ofNat] using lower_tight T cap

end DiskCovering.N26.Lower.B16.CoreArea.Residual.B16CoreArea
