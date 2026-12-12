module

public import DiskCovering.N29.Lower.B17.K11.OriginalRadialData
meta import DiskCovering.N29.Lower.B17.K11.OriginalRadialData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical BigOperators
def binary : Nat:=2^36
def knot (i : Nat) := lowerEnd+(upperEnd-lowerEnd)*i/2048
def raw (i : Nat) := (packed[i/6]?.getD 0 >>> (37*(i%6)))%(2^37)
def point (i : Nat) : ℚ:=(knot i:ℚ)/binary
def cell (i : Nat) : Bounds:=⟨point i,point (i+1)⟩
def weight (i : Nat) : ℚ:=(raw i:ℚ)/binary

def cellOK (i : Fin 2048) := decide ((∀ j,(angleRow (cell i.val) (R j)).check (cell i.val) (R j)=true) ∧
    fixedCap (cell i.val)≤weight i.val)

theorem table_bound : packed.size=342 ∧ ∀ i : Fin 2048,cellOK i=true := by native_decide

def search (x : ℚ) (strict : Bool) (lo hi : Nat) : Nat→Nat
  | 0=>lo
  | n+1=>
    let j:=(lo+hi+1)/2
    if (if strict then point j<x else point j≤x) then search x strict j hi n else search x strict lo (j-1) n

structure Line where
  first : Nat
  last : Nat
  slope : Int
  intercept : Int
  peak : Int
  deriving Inhabited,DecidableEq

def intervals (L : Line) := (List.range (L.last+1-L.first)).map (L.first+·)
def linear (s : Int) (i : Nat) := (s*(knot (if 0≤s then i else i+1):Int))/(binary:Int)
def supportFor (mass : Nat→Nat) (B : Bounds) : Line :=
  let a:=search B.lo false 0 2047 11
  let b:=max a (search B.hi true 0 2047 11)
  let s:=if a<b then ((mass b:Int)-mass a)*(binary:Int)/((knot b:Int)-knot a) else 0
  let L : Line:=⟨a,b,s,0,0⟩
  let ns:=intervals L
  ⟨a,b,s,ns.foldl (fun m i=>max m ((mass i:Int)-linear s i)) ((mass a:Int)-linear s a),
    ns.foldl (fun m i=>max m (mass i:Int)) (mass a)⟩
def support (B : Bounds) := supportFor raw B
def rate (L : Line) : ℚ:=(L.slope:ℚ)/binary
def constant (L : Line) : ℚ:=(L.intercept:ℚ)/binary
def ceiling (L : Line) : ℚ:=(L.peak:ℚ)/binary

def supportsFor (mass : Nat→ℚ) (L : Line) (B : Bounds) := decide (L.first≤L.last ∧ L.last<2048 ∧
      point L.first≤B.lo ∧ B.hi≤point (L.last+1)) &&
    (intervals L).all (fun i=>decide (mass i≤ceiling L ∧
      mass i≤rate L*point (if 0≤L.slope then i else i+1)+constant L))

def supports (L : Line) (B : Bounds) := supportsFor weight L B

private theorem bracket (f : Nat→ℝ) {x : ℝ} {m : Nat} (low : f 0≤x) (hi : x≤f (m+1)) :
    ∃ i : Fin (m+1),f i.val≤x ∧ x≤f (i.val+1) := by
  induction m with
  | zero=>exact ⟨0,low,hi⟩
  | succ m ih=>
    by_cases before : x≤f (m+1)
    · obtain ⟨i,l,u⟩:=ih before;exact ⟨⟨i.val,by omega⟩,l,u⟩
    · exact ⟨⟨m+1,by omega⟩,(lt_of_not_ge before).le,hi⟩

theorem physical_support {tariff : ℝ→ℝ} {mass : Nat→ℚ} {L : Line} {B : Bounds} {x : ℝ}
    (rows : ∀ (i : Fin 2048),Contains (cell i.val) x → tariff x≤(mass i.val:ℝ))
    (hit : Contains B x) (ok : supportsFor mass L B=true) :
    tariff x≤(ceiling L:ℝ) ∧ tariff x≤(rate L:ℝ)*x+(constant L:ℝ) := by
  obtain ⟨range,checks⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ord,last,lo,hi⟩:=of_decide_eq_true range
  have left : (point L.first:ℝ)≤x:=(by exact_mod_cast lo : (point L.first:ℝ)≤(B.lo:ℝ)).trans hit.1
  have right : x≤(point (L.last+1):ℝ):=hit.2.trans (by exact_mod_cast hi)
  let n:=L.last-L.first
  obtain ⟨k,lower,upper⟩:=bracket (fun i=>(point (L.first+i):ℝ)) (m:=n) (by simpa using left)
    (by simpa only [show L.first+(n+1)=L.last+1 by dsimp [n];omega] using right)
  let a:=L.first+k.val
  have idx : a<2048:=by dsimp [a];have h:=k.isLt;dsimp [n] at h;omega
  have part : Contains (cell a) x:=⟨lower,by simpa [cell,a,add_assoc] using upper⟩
  have bound:=rows ⟨a,idx⟩ part
  have mem : a∈intervals L:=List.mem_map.mpr ⟨k.val,List.mem_range.mpr (by have h:=k.isLt;dsimp [n] at h;omega),rfl⟩
  obtain ⟨flat,sharp⟩:=of_decide_eq_true (List.all_eq_true.mp checks a mem)
  refine ⟨bound.trans (by exact_mod_cast flat),bound.trans ?_⟩
  by_cases sign : 0≤L.slope
  · rw [ite_eq_left sign] at sharp
    have ge : 0≤(rate L:ℝ):=by dsimp [rate];push_cast;exact div_nonneg (by exact_mod_cast sign) (by norm_num [binary])
    exact (by exact_mod_cast sharp : (mass a:ℝ)≤(rate L:ℝ)*(point a:ℝ)+(constant L:ℝ)).trans
      (by
        have lo : (point a:ℝ)≤x := part.1
        exact add_le_add_left (mul_le_mul_of_nonneg_left lo ge) _)
  · rw [ite_eq_right sign] at sharp
    have ge : (rate L:ℝ)≤0:=by dsimp [rate];push_cast;exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge sign)) (by norm_num [binary])
    exact (by exact_mod_cast sharp : (mass a:ℝ)≤(rate L:ℝ)*(point (a+1):ℝ)+(constant L:ℝ)).trans
      (by
        have hi : x≤(point (a+1):ℝ) := part.2
        exact add_le_add_left (mul_le_mul_of_nonpos_left hi ge) _)

theorem line_sound {L : Line} {B : Bounds} {x : ℝ} (hit : Contains B x) (ok : supports L B=true) :
    ownerPay x≤(ceiling L:ℝ) ∧ ownerPay x≤(rate L:ℝ)*x+(constant L:ℝ) := by
  apply physical_support (mass:=weight) _ hit ok
  intro i contained
  have ck:=of_decide_eq_true (table_bound.2 i)
  exact (owner_bound contained ck.1).trans (by exact_mod_cast ck.2)

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
