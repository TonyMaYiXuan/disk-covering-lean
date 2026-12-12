module

public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Curvature
public import DiskCovering.N30.Lower.B18.Planar.Phases.Rods

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLine
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchurAngles

def parts : Nat:=48
def small (q : ℚ) := (⌊q*10^10⌋:ℚ)/10^10
def floorCos (a l h : ℚ) (j : Nat) :=
  let t:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.tube a l h parts j
  if t.2≤1/2 then small (Exact.Interval.RationalTrig.cosTurnBounds t.2).1
  else if 1/2≤t.1 then small (Exact.Interval.RationalTrig.cosTurnBounds t.1).1 else -1

def arcBounds (a l h : ℚ) := (List.range parts).map (floorCos a l h)
def moment : List ℚ→ℚ
  | []=>0
  | m::ms=>(2*(ms.length:ℚ)+1)*m+moment ms

def source (a : ℚ) : Sample:=
  let s:=Exact.Interval.RationalTrig.sinTurnBounds a
  let c:=Exact.Interval.RationalTrig.cosTurnBounds a
  ⟨a,⟨s.1,s.2⟩,⟨c.1,c.2⟩⟩

structure Price where
  (slope intercept square : ℚ)
  deriving Inhabited

def line (a l h w beta : ℚ) : Price:=
  let ms:=arcBounds a l h
  let sample:=source a
  let d:=slopeBounds 1 sample
  let b:=beta*(1936/49)
  let s:=w*d.lo-b*(l+h-2*a)
  ⟨s,w*(2-2*sample.cosine.hi-(d.hi-d.lo))+b*(l-a)*(h-a)-s*a,
    small (w*(moment ms/(parts:ℚ)^2)+beta)⟩

def accepts (a l h : ℚ) :=
  decide (0≤a ∧ a≤1 ∧ 0≤l ∧ l≤h ∧ h≤1) && (source a).check &&
    DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.verifies a l h (arcBounds a l h)

private theorem small_le (q : ℚ) : small q≤q:=by
  unfold small
  exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)

noncomputable section
private theorem value (ms : List ℚ) : (moment ms:ℝ)=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.moment (ms.map (fun m=>(m:ℝ))):=by
  induction ms with
  | nil=>simp [moment,DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.moment]
  | cons m ms ih=>simp [moment,DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.moment,ih]

theorem lower {a l h w beta : ℚ} (ok : accepts a l h=true) (weight : 0≤w) (beta0 : 0≤beta)
    {x : ℝ} (box : (l:ℝ)≤x ∧ x≤(h:ℝ)) :
    ((line a l h w beta).intercept:ℝ)+((line a l h w beta).slope:ℝ)*x+
      ((line a l h w beta).square:ℝ)*(2*Real.pi*(x-a))^2 ≤(w:ℝ)*energy 1 x:=by
  obtain ⟨both,checked⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ap,asamp⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨aa,ab,la,_,_⟩:=of_decide_eq_true ap
  let ms:=arcBounds a l h
  have len:ms.length=parts:=by simp [ms,arcBounds]
  have nn:ms.length≠0:=by rw [len];decide
  have good:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.checked_cover a l h ms nn checked x box.1 box.2
  let wr:ℝ:=w
  have sign:0≤wr:=by dsimp [wr];exact_mod_cast weight
  let m:=(ms.map (fun z=>(z:ℝ)))
  have nlen:m.length=parts:=by simp [m,len]
  have pay:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.pair (a:ℝ) x m wr sign
    (by rw [nlen];norm_num [parts]) (by simpa [m] using good)
  rw [nlen,←value] at pay
  let C:=moment ms/(parts:ℚ)^2
  have realPay : 2*wr*(1-Real.cos (2*Real.pi*a))+wr*(4*Real.pi*Real.sin (2*Real.pi*a))*(x-a)+
      wr*(C:ℝ)*(2*Real.pi*(x-a))^2≤wr*energy 1 x:=by
    dsimp [C,energy,wr] at *
    push_cast
    convert pay using 1 <;> ring
  have df:=slopeBounds_sound 1 (source a) asamp
  have cg:=((source a).sound asamp).2.2
  have qq:=small_le (w*C+beta)
  have sq:((line a l h w beta).square:ℝ)≤wr*(C:ℝ)+(beta:ℝ):=by dsimp only [line,wr]; exact_mod_cast qq
  have one: (a:ℝ)≤1:=by exact_mod_cast ab
  have zero:(0:ℝ)≤l:=by exact_mod_cast la
  have ed:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurvature.compensate box (by dsimp [source];linarith only [box.1,one,zero]) sign
    (by exact_mod_cast beta0) sq cg (by simpa [derivative,source,Exact.Interval.Contains] using df) realPay
  dsimp [line,wr,source] at ed ⊢
  push_cast
  linarith only [ed]
end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLine
