module

public import DiskCovering.N26.Lower.B16.CoreArea.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CorePaths.Residual.B16CorePaths
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle vsub)
open Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform Classification.Uniform DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open Energy.Schur.Exact.HermitianSchur

inductive Part where
  | basic (p : Paid)
  | edge (a b : Center) (double : Bool)
  | circle
  deriving DecidableEq

def hops (double : Bool) : ℕ := if double then 4 else 2

def beside (fs : Faces) (a b : Center) : Bool := (groups fs).any fun e => decide (a∈e ∧ b∈e)
def close (fs : Faces) (a b : Center) (double : Bool) :=
  beside fs a b || (double && (List.finRange 26).any fun z => beside fs a z && beside fs z b)

structure Price where
  base : CoreArea.Residual.B16CoreArea.Price
  extra : List (Nat × Center × Center × Bool)

def Price.list (p : Price) : List (Nat × Part) :=
  (p.base.packet.paid.map fun q => (q.1,.basic q.2)) ++
  (p.extra.map fun q => (q.1,.edge q.2.1 q.2.2.1 q.2.2.2)) ++ [(100000,.circle)]

def Price.items (p : Price) := p.list.toArray
def Price.row (p : Price) : Part → DiskCovering.N26.Lower.Exact.Kernels.Schur.Row 76
  | .basic a => source.row a.charge
  | .edge a b double => ⟨[(1,.rod (siteIx a) (siteIx b))],((hops double:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u)^2⟩
  | .circle => ⟨DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (source.target p.base.rate),-p.base.floor⟩

def Price.source (p : Price) (i : Fin p.items.size) := p.row p.items[i].2
def Price.current (p : Price) := (List.finRange p.items.size).map fun i => (i,p.items[i].1)
def Price.checked (p : Price) : Bool :=
  p.base.packet.paid.all (fun v => cornerOK p.base.packet v.2) && DiskCovering.N26.Lower.Exact.Kernels.Schur.check p.source p.current

def Price.partOK (p : Price) (fs : Faces) : Part → Bool
  | .basic a => cornerOK p.base.packet a
  | .edge a b far => close fs a b far
  | .circle => true
def Price.fits (p : Price) (fs : Faces) : Bool := present p.base.packet fs &&
  (List.finRange p.items.size).all fun i => p.partOK fs p.items[i].2

def extra : Reader (Nat × Center × Center × Bool) := fun c => do
  let (weight,c) ← readNat c
  let (a,c) ← DiskCovering.N26.Lower.Residual.index 26 c
  let (b,c) ← DiskCovering.N26.Lower.Residual.index 26 c
  let (z,c) ← readNat c
  guard (z≤1)
  return ((weight,a,b,z==1),c)

def readPrice : Reader Price := fun c => do
  let (base,c) ← CoreArea.Residual.B16CoreArea.readPrice c
  let (rs,c) ← readList extra c
  return (⟨base,rs⟩,c)

def prices (code : Payload) := (parse code (readList readPrice)).getD []
def valid (code : Payload) : Bool :=
  match parse code (readList readPrice) with | none => false | some l => l.all Price.checked

theorem valid_price (code : Payload) (ok : valid code=true) (e : Price) (h : e∈prices code) : e.checked=true := by
  cases p : parse code (readList readPrice) with
  | none => simp [valid,p] at ok
  | some l =>
    have all : l.all Price.checked=true := by simpa [valid,p] using ok
    exact List.all_eq_true.mp all _ (by simpa [prices,p] using h)

noncomputable section
open scoped BigOperators
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : RealizationOf D fs)

private theorem nearby (a b : Center) (edge : beside fs a b=true) :
    length (vsub (D.center (T.label a)) (D.center (T.label b)))≤2*D.rho := by
  obtain ⟨g,hg,ok⟩ := List.any_eq_true.mp edge
  obtain ⟨ha,hb⟩ := of_decide_eq_true ok
  exact Ring.Residual.B16Ring.Metric.same_group T hg ha hb

theorem distance (a b : Center) (far : Bool) (ok : close fs a b far=true) (cap : R≤workingUpper) :
    length (vsub (D.center (T.label a)) (D.center (T.label b)))≤(hops far:ℝ)*workingUpper := by
  have rad := D.rho_lt.trans_le cap
  rcases Bool.or_eq_true_iff.mp ok with direct|long
  · have s := nearby T a b direct
    cases far
    · change _≤2*workingUpper
      linarith only [s,rad]
    · change _≤4*workingUpper
      linarith only [s,rad,workingUpper_pos]
  · obtain ⟨yes,h⟩ := Bool.and_eq_true_iff.mp long
    obtain ⟨m,_,h⟩ := List.any_eq_true.mp h
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    have path := length_vsub_triangle (D.center (T.label a)) (D.center (T.label m)) (D.center (T.label b))
    rw [yes]
    change _≤4*workingUpper
    linarith only [path,nearby T a m l,nearby T m b r,rad]

include T in
theorem sound (p : Price) (ok : p.checked=true) (fit : p.fits fs=true) (cap : R≤workingUpper) : False := by
  let packet := p.base.packet
  let z := placement T packet
  obtain ⟨mem,has⟩ := Bool.and_eq_true_iff.mp fit
  apply DiskCovering.N26.Lower.Exact.Kernels.Schur.sound p.source p.current (Bool.and_eq_true_iff.mp ok).2 z
  intro i
  have admitted := List.all_eq_true.mp has i (List.mem_finRange _)
  change eval z (p.row p.items[i].2).terms≤((p.row p.items[i].2).upper:ℝ)
  generalize eq : p.items[i].2=t at admitted ⊢
  cases t with
  | basic a => exact charge_valid T packet a admitted mem cap
  | edge a b far =>
    have hu : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
    have h := pow_le_pow_left₀ (length_nonneg _) (distance T a b far admitted cap) 2
    rw [length_sq] at h
    change sqDist (D.center (T.label a)) (D.center (T.label b))≤_ at h
    simpa [Price.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,z,at_site,hu] using h
  | circle =>
    rw [Price.row,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,
      DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.cycle_sound,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chord_sound]
    cases hc : p.base.chord
    · simpa only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,source,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,z,at_pin,CoreArea.Residual.B16CoreArea.Price.rate,CoreArea.Residual.B16CoreArea.Price.floor,hc,
        Bool.false_eq_true,ite_false,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,
        zero_mul,add_zero,neg_one_mul] using (neg_le_neg (circle_lower_tight T cap))
    · simpa only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,source,cycleEdges,List.map_ofFn,List.sum_ofFn,
        Function.comp_apply,z,at_pin,CoreArea.Residual.B16CoreArea.Price.rate,CoreArea.Residual.B16CoreArea.Price.floor,hc,
        ite_true,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,neg_one_mul] using
        (neg_le_neg (lower_tight T cap))

end
end DiskCovering.N26.Lower.B16.CorePaths.Residual.B16CorePaths
