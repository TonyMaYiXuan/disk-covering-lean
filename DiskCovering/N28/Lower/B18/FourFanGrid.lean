module

public import DiskCovering.N28.Lower.B18.FourFanData
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGrid
public import DiskCovering.N28.Lower.Minimality.ThreeFanPrice
meta import DiskCovering.N28.Lower.B18.FourFanData
meta import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFan.Grid
open Minimality.ThreeFan
export B16.OwnerCaps.Radial.Grid (Cell Angle Bin Tangent read num r R ang u v c b z band lowerA upperA t T sinLo halfLo diff chordMax index prod chord fine cells radii_ok tangent_ok sine_ok)

def values := read DiskCovering.N28.Lower.B18.FourFan.Data.bellman
def ends := read DiskCovering.N28.Lower.B18.FourFan.Data.endValues
attribute [irreducible] values ends

def P : ℚ := 17/2
def bound (i j : Cell) :=
  let s:=ang i+ang j
  let k:=index i j
  lowerA-c k+min (-(b k)*(diff i j)^2)
    (r i*r j*(s-s^3/6)/2-P*s-b k*chordMax i j)
def V (n : Nat) (i : Cell) := num values (n*256+i.val)
def W (m : Bin) := num ends m.val
def left (m : Bin) (a : Angle) := prod m*sinLo a/2+W m+2*(3141592/10^6)*P-32*upperA-P*T a
def lensTest (m : Bin) (a : Angle) := 16<chord m a ∨
    (0<left m a ∧ ((chord m a≤8 ∧ 2<left m a) ∨
      (8<chord m a ∧ chord m a*(16-chord m a)<16*(left m a)^2)))
instance (m : Bin) (a : Angle) : Decidable (lensTest m a) := by unfold lensTest; infer_instance

theorem first : ∀ i : Cell,V 0 i=0 := by native_decide
theorem transitions (k : Fin 7) : ∀ i j : Cell,V (k.val+1) i≤bound i j+V k.val j := by
  revert k; native_decide
theorem end_cells : ∀ i j : Cell,W (band i j)≤V 7 i+V 7 j ∧
    0≤prod (band i j) ∧ prod (band i j)≤r i*r j := by native_decide
private def boxes (lo hi : Nat) := (List.range (hi-lo)).all fun d =>
  if h:lo+d<511 then decide (∀ a : Angle,lensTest ⟨lo+d,h⟩ a) else false

private theorem block00 : boxes 0 16=true := by native_decide
private theorem block01 : boxes 16 32=true := by native_decide
private theorem block02 : boxes 32 48=true := by native_decide
private theorem block03 : boxes 48 64=true := by native_decide
private theorem block04 : boxes 64 80=true := by native_decide
private theorem block05 : boxes 80 96=true := by native_decide
private theorem block06 : boxes 96 112=true := by native_decide
private theorem block07 : boxes 112 128=true := by native_decide
private theorem block08 : boxes 128 144=true := by native_decide
private theorem block09 : boxes 144 160=true := by native_decide
private theorem block10 : boxes 160 176=true := by native_decide
private theorem block11 : boxes 176 192=true := by native_decide
private theorem block12 : boxes 192 208=true := by native_decide
private theorem block13 : boxes 208 224=true := by native_decide
private theorem block14 : boxes 224 240=true := by native_decide
private theorem block15 : boxes 240 256=true := by native_decide
private theorem block16 : boxes 256 272=true := by native_decide
private theorem block17 : boxes 272 288=true := by native_decide
private theorem block18 : boxes 288 304=true := by native_decide
private theorem block19 : boxes 304 320=true := by native_decide
private theorem block20 : boxes 320 336=true := by native_decide
private theorem block21 : boxes 336 352=true := by native_decide
private theorem block22 : boxes 352 368=true := by native_decide
private theorem block23 : boxes 368 384=true := by native_decide
private theorem block24 : boxes 384 400=true := by native_decide
private theorem block25 : boxes 400 416=true := by native_decide
private theorem block26 : boxes 416 432=true := by native_decide
private theorem block27 : boxes 432 448=true := by native_decide
private theorem block28 : boxes 448 464=true := by native_decide
private theorem block29 : boxes 464 480=true := by native_decide
private theorem block30 : boxes 480 496=true := by native_decide
private theorem block31 : boxes 496 511=true := by native_decide

private theorem from_block {i : Bin} {lo hi : Nat} (ok : boxes lo hi=true) (hlo : lo ≤ i.val) (hhi : i.val < hi) (a : Angle) : lensTest i a := by
  let j:=i.val-lo
  have mem : j∈List.range (hi-lo) := List.mem_range.mpr (by dsimp [j]; omega)
  have h := List.all_eq_true.mp ok j mem
  have eq : lo+j=i.val := by dsimp [j]; omega
  have claim : ∀ q : Angle,lensTest i q := by
    simpa only [eq,dite_eq_left i.isLt,decide_eq_true_eq] using h
  exact claim a

theorem lens_checked (i : Bin) (a : Angle) : lensTest i a := by
  by_cases h0 : i.val<16
  · exact from_block block00 (by omega) h0 a
  by_cases h16 : i.val<32
  · exact from_block block01 (by omega) h16 a
  by_cases h32 : i.val<48
  · exact from_block block02 (by omega) h32 a
  by_cases h48 : i.val<64
  · exact from_block block03 (by omega) h48 a
  by_cases h64 : i.val<80
  · exact from_block block04 (by omega) h64 a
  by_cases h80 : i.val<96
  · exact from_block block05 (by omega) h80 a
  by_cases h96 : i.val<112
  · exact from_block block06 (by omega) h96 a
  by_cases h112 : i.val<128
  · exact from_block block07 (by omega) h112 a
  by_cases h128 : i.val<144
  · exact from_block block08 (by omega) h128 a
  by_cases h144 : i.val<160
  · exact from_block block09 (by omega) h144 a
  by_cases h160 : i.val<176
  · exact from_block block10 (by omega) h160 a
  by_cases h176 : i.val<192
  · exact from_block block11 (by omega) h176 a
  by_cases h192 : i.val<208
  · exact from_block block12 (by omega) h192 a
  by_cases h208 : i.val<224
  · exact from_block block13 (by omega) h208 a
  by_cases h224 : i.val<240
  · exact from_block block14 (by omega) h224 a
  by_cases h240 : i.val<256
  · exact from_block block15 (by omega) h240 a
  by_cases h256 : i.val<272
  · exact from_block block16 (by omega) h256 a
  by_cases h272 : i.val<288
  · exact from_block block17 (by omega) h272 a
  by_cases h288 : i.val<304
  · exact from_block block18 (by omega) h288 a
  by_cases h304 : i.val<320
  · exact from_block block19 (by omega) h304 a
  by_cases h320 : i.val<336
  · exact from_block block20 (by omega) h320 a
  by_cases h336 : i.val<352
  · exact from_block block21 (by omega) h336 a
  by_cases h352 : i.val<368
  · exact from_block block22 (by omega) h352 a
  by_cases h368 : i.val<384
  · exact from_block block23 (by omega) h368 a
  by_cases h384 : i.val<400
  · exact from_block block24 (by omega) h384 a
  by_cases h400 : i.val<416
  · exact from_block block25 (by omega) h400 a
  by_cases h416 : i.val<432
  · exact from_block block26 (by omega) h416 a
  by_cases h432 : i.val<448
  · exact from_block block27 (by omega) h432 a
  by_cases h448 : i.val<464
  · exact from_block block28 (by omega) h448 a
  by_cases h464 : i.val<480
  · exact from_block block29 (by omega) h464 a
  by_cases h480 : i.val<496
  · exact from_block block30 (by omega) h480 a
  exact from_block block31 (by omega) i.isLt a

end DiskCovering.N28.Lower.B18.FourFan.Grid
