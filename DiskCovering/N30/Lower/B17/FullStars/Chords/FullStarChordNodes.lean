module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid
public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes
open Faces.FullFaceGrid hiding sample table read tick cost sample_read
open Faces.FullFace (node)

def sample (i:Fin 36865):Tick:=
  let t:ℚ:=(i.val:ℚ)/36864
  let s:=Exact.Interval.RationalTrig.sinTurnBounds t
  let c:=Exact.Interval.RationalTrig.cosTurnBounds t
  ⟨bounds s.1 s.2,bounds c.1 c.2,bounds (Energy.Analytic.GapSimplex.piLower*t) (Energy.Analytic.GapSimplex.piUpper*t)⟩
@[noinline] def table:Vector Tick 36865:=Vector.ofFn sample
def read (i:Fin 36865):Tick:=table.get i
@[csimp] theorem sample_read:sample=read:=by funext i;simp only [read,table,Exact.Certificate.FiniteTable.vector_get_ofFn]
def tick (C a b:ℤ) (i:Fin 36865):ℤ:=
  let t:=sample i
  support C t.sine+4*support b ⟨precision-t.cosine.hi,precision-t.cosine.lo⟩+2*support a t.angle

noncomputable section
theorem enclosed (i:Fin 36865) :
    Encloses (sample i).sine (Real.sin (2*node 36864 i.val)) ∧
    Encloses (sample i).cosine (Real.cos (2*node 36864 i.val)) ∧
    Encloses (sample i).angle (node 36864 i.val):=by
  let t:ℚ:=(i.val:ℚ)/36864
  have t0:0≤t:=by dsimp [t];positivity
  have range:0≤t ∧ t≤1:=⟨t0,by
    have small:(i.val:ℚ)≤36864:=by exact_mod_cast (show i.val≤36864 by omega)
    dsimp only [t];linarith⟩
  have arg:2*Real.pi*(t:ℝ)=2*node 36864 i.val:=by dsimp [node,B18.K9.Shell.Ears.NinePath.Ring.node,t];push_cast;ring
  have S:=Exact.Interval.RationalTrig.sinTurn_enclosed t range
  have C:=Exact.Interval.RationalTrig.cosTurn_enclosed t range
  rw [arg] at S C
  refine ⟨bound S.1 S.2,bound C.1 C.2,bound ?_ ?_⟩
  · rw [Rat.cast_mul]
    linarith only [arg,mul_le_mul_of_nonneg_right Energy.Analytic.GapSimplex.pi_bounds.1.le (Rat.cast_nonneg.mpr t0)]
  · rw [Rat.cast_mul]
    linarith only [arg,mul_le_mul_of_nonneg_right Energy.Analytic.GapSimplex.pi_bounds.2.le (Rat.cast_nonneg.mpr t0)]

theorem cost (c a b:ℤ) (i:Fin 36865) :
    Faces.FullFace.part (c/100000:ℝ) (a/100000:ℝ) (4*b/100000:ℝ) (node 36864 i.val)≤(tick c a b i:ℝ)/unit:=by
  obtain ⟨S,C,A⟩:=enclosed i
  have H:Encloses ⟨precision-(sample i).cosine.hi,precision-(sample i).cosine.lo⟩
      (1-Real.cos (2*node 36864 i.val)):=by
    dsimp only [Encloses];push_cast
    constructor <;> linarith only [C.1,C.2]
  have p:=priced c S
  have q:=priced b H
  have r:=priced a A
  dsimp only [Faces.FullFace.part,tick,unit,precision] at *
  push_cast at *
  linarith only [p,q,r]

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordNodes
