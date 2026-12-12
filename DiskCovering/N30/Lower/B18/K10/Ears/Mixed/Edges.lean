module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Sites

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites
noncomputable section

/-- The same normalized owner edge can be read with the cut on the right or
the left. Reversing the walk and reflecting the plane preserves its signed fee. -/
def reflect (p : Point) : Point:=(p.1,-p.2)

theorem dist (p q : Point) : sqDist (reflect q) (reflect p)=sqDist p q:=by
  dsimp [reflect,sqDist];ring

theorem det (p q : Point) : cross (reflect q) (reflect p)=cross p q:=by
  dsimp [reflect,cross];ring

def reflected {A B C S : Point} {z θ V : ℝ} (F : Original A B C S z θ V) :
    Original (reflect C) (reflect B) (reflect A) (reflect S) z θ V:=by
  refine ⟨F.x,F.h,F.heightB,F.xpos,F.outerLegs,?_,?_,?_,?_,F.shell,F.angles⟩
  · rw [dist,dist,min_comm];exact F.diskHeight
  · rw [det,det,det];linarith only [F.middle]
  · rw [dist];exact F.chord
  · rw [det];exact F.endpoints

structure Polar (A B : Point) (g : ℝ) : Prop where
  sin : cross A B=length A*length B*Real.sin g
  cos : dot A B=length A*length B*Real.cos g

theorem Polar.reversed {A B : Point} {g : ℝ} (F : Polar A B g) : Polar (reflect B) (reflect A) g:=by
  have len (p : Point) : length (reflect p)=length p:=by apply congrArg Real.sqrt;dsimp [reflect,sqNorm];ring
  have dotR (u v : Point) : dot (reflect v) (reflect u)=dot u v:=by dsimp [reflect,dot];ring
  refine ⟨?_,?_⟩
  · rw [det,len,len,F.sin];ring
  · rw [dotR,len,len,F.cos];ring

theorem Polar.join {A B C : Point} {e f : ℝ} (nonzero : 0<length B)
    (E : Polar A B e) (F : Polar B C f) : Polar A C (e+f):=by
  obtain ⟨s,c⟩:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.polar_join nonzero E.sin E.cos F.sin F.cos
  exact ⟨s,c⟩

theorem Polar.chord {A B : Point} {g : ℝ} (P : Polar A B g) :
    sqDist A B=(length A-length B)^2+4*length A*length B*(Real.sin (g/2))^2:=by
  have raw:sqDist A B=(length A)^2+(length B)^2-2*dot A B:=by
    rw [length_sq,length_sq];dsimp [sqDist,sqNorm,dot];ring
  have c:Real.cos g=1-2*(Real.sin (g/2))^2:=by
    have twice:=Real.cos_two_mul (g/2)
    rw [show 2*(g/2)=g by ring] at twice
    nlinarith only [twice,Real.sin_sq_add_cos_sq (g/2)]
  rw [raw,P.cos,c];ring

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges
