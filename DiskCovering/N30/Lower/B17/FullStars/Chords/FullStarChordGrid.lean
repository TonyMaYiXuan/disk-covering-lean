module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid
open Set hiding pi
open Real DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordFace
noncomputable section
local notation "pi" => Real.pi

def hError (w k l r step:ℝ):ℝ:=(3*|w|+4*|k|+4*|l|+4*|r|)*step^2/4
def tError (w l r step:ℝ):ℝ:=(2*|w|+4*|l|+4*|r|)*pi^2*step^2/4

private theorem smaller (w k u d:ℝ) (hu:u∈Icc (0:ℝ) 1):
    (|w|+|4*k|)*(u*d)^2/4≤(|w|+4*|k|)*d^2/4:=by
  have hu2:u^2≤1:=by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ)),mul_pow]
  have s:=mul_le_mul_of_nonneg_right hu2 (sq_nonneg d)
  linarith only [mul_le_mul_of_nonneg_left s (show 0≤|w|+4*|k| by positivity)]

theorem arc (w A B C k l r t h step a:ℝ) (ht:t∈Icc (0:ℝ) 1) (ha:a∈Icc (0:ℝ) 1):
    profile w A B C k l r t (h+a*step)≤
      (1-a)*profile w A B C k l r t h+a*profile w A B C k l r t (h+step)+hError w k l r step:=by
  have I:=Faces.FullFace.interpolate w A (4*k) (pi-h) (-step) a ha.1 ha.2
  have J:=Faces.FullFace.interpolate w B (4*l) (t*h) (t*step) a ha.1 ha.2
  have K:=Faces.FullFace.interpolate w C (4*r) ((1-t)*h) ((1-t)*step) a ha.1 ha.2
  have s:=smaller w l t step ht
  have t':1-t∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr ht.2,by linarith only [ht.1]⟩
  have q:=smaller w r (1-t) step t'
  rw [show pi-h+a*(-step)=pi-(h+a*step) by ring,show pi-h+-step=pi-(h+step) by ring] at I
  rw [show t*h+a*(t*step)=t*(h+a*step) by ring,←mul_add] at J
  rw [show (1-t)*h+a*((1-t)*step)=(1-t)*(h+a*step) by ring,←mul_add] at K
  simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ)),neg_sq] at I
  unfold profile hError
  linarith only [I,J,K,s,q]

theorem baseAngles (w A B C k l r t h step a:ℝ) (hh:h∈Icc 0 pi) (ha:a∈Icc (0:ℝ) 1):
    profile w A B C k l r (t+a*step) h≤
      (1-a)*profile w A B C k l r t h+a*profile w A B C k l r (t+step) h+tError w l r step:=by
  have J:=Faces.FullFace.interpolate w B (4*l) (t*h) (h*step) a ha.1 ha.2
  have K:=Faces.FullFace.interpolate w C (4*r) ((1-t)*h) (-(h*step)) a ha.1 ha.2
  rw [show t*h+a*(h*step)=(t+a*step)*h by ring,show t*h+h*step=(t+step)*h by ring] at J
  rw [show (1-t)*h+a*(-(h*step))=(1-(t+a*step))*h by ring,
    show (1-t)*h+-(h*step)=(1-(t+step))*h by ring] at K
  have sq:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1 hh.2 2) (sq_nonneg step)
  have js:=mul_le_mul_of_nonneg_left sq (show 0≤|w|+4*|l| by positivity)
  have ks:=mul_le_mul_of_nonneg_left sq (show 0≤|w|+4*|r| by positivity)
  simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ)),neg_sq,mul_pow] at J K
  unfold profile tError
  linarith only [J,K,js,ks]

private theorem join {a U V Ω:ℝ} (ha:a∈Icc (0:ℝ) 1) (hl:U≤Ω) (hr:V≤Ω):
    (1-a)*U+a*V≤Ω:=by
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.2),mul_le_mul_of_nonneg_left hr ha.1]

/-- Every point of a chord slab is enclosed by its four endpoint mesh values. -/
theorem rectangle (w A B C k l r t h dt dh a b fee:ℝ)
    (T:t+a*dt∈Icc (0:ℝ) 1) (H:h∈Icc 0 pi) (K:h+dh∈Icc 0 pi)
    (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1)
    (p:profile w A B C k l r t h≤fee) (q:profile w A B C k l r (t+dt) h≤fee)
    (s:profile w A B C k l r t (h+dh)≤fee) (v:profile w A B C k l r (t+dt) (h+dh)≤fee):
    profile w A B C k l r (t+a*dt) (h+b*dh)≤fee+hError w k l r dh+tError w l r dt:=by
  have left:profile w A B C k l r (t+a*dt) h≤fee+tError w l r dt:=
    (baseAngles w A B C k l r t h dt a H ha).trans (add_le_add_left (join ha p q) _)
  have right:profile w A B C k l r (t+a*dt) (h+dh)≤fee+tError w l r dt:=
    (baseAngles w A B C k l r t (h+dh) dt a K ha).trans (add_le_add_left (join ha s v) _)
  have combine:=add_le_add_left (join hb left right) (hError w k l r dh)
  linarith only [arc w A B C k l r (t+a*dt) h dh b T hb,combine]

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordGrid
