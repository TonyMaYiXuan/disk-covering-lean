module

public import DiskCovering.N26.Lower.B16.CapWords.Model
meta import DiskCovering.N26.Lower.B16.CapWords.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Uniform.Residual.B16Uniform Caps.Residual.B16Caps.Fans CoreArea.Residual.B16CoreArea Exact.Certificate.CompactStream

def baseSource : Payload := ⟨595, r"00C1&0ssWl4Fv/PGb9ob1OQ[0)-Lgi4avZvz=$th6pTzn%-hs9s%T;S9o989U]1T6hc?elrh8NBdWp11DW-#&H0qHPObO/:Q@1(WwIYt3PdJ$RQKG3(PS[2cOOcA1ROlz36#B3B+L5D0PdLdGlUGu3I3uSzH;GvJmx6iLo;rk=YrdvntZ7d*aCND/I^TFGJiq]*r^nO]8R*C6gfJ3ZUx*W#@%xkPxk?e/6c(A,kOMo2]s2:O#7tC$SWNqch#VG[iNR@WBC*cch+3CozU?3v#_*[F0p2R6J&78CVrH)I?2.YCnaBVgC=m=Yevx8@06WI(lkr2)#ZOX,qd=I1i~tVxkWu)lFU5:&[/;7$v77)7%,]w$V=_%=#5MiIyn!ZFpLvrVVf)CkC5qlubROG@6lXr(#W.JOZdNTFxUUb.t_M?Fb8~ZZLwVSOB2fRmh;773)-+&mk82yBhNm=6jWa[9WO9+2t@CL_Q_&n:oE:T#&@DtC3E_]+im^0gOs#j*?TT=W08WtvQlOq,)2eVswKAmDPdt(,8YrpISNkdTmm;J-q~M,$PIT:psam5&?Q@0!rxh-*;[n6W8g)$5xF;/x,4iLP@WqO8eSlrxPuo,Khns[nlt1PYi9@6oh;G1E=QFj*]e(&%4[L!vD1X8w5]J1F5h!~Rh:1h;)QFTlA25kSq3T3RN*-tnB2e]&A^($(GNMrP=**V.L*yb*lst%ui9?JQNQpz:K!_t)+&=s:t^TCwb8$m+ev5M,7LMYGB41opT],si.Y4yP,cDGpedS]hj?19%lPczEYx^3EY1;A#05@"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseChecked : valid baseSource=true := by native_decide

attribute [irreducible] baseSource

def simpleFit (f : Fan) := (prices baseSource).any (fun p => present p.packet (network f 0))
def simpleAll (w : List Nat) := (refinements w).all simpleFit

private theorem zeroNet (f : Fan) (c : Nat) :
    ∀ t∈network f 0,t∈network f c := by
  intro t h
  rcases List.mem_append.mp h with core|outside
  · apply List.mem_append_left
    rcases List.mem_append.mp core with rim|empty
    · exact List.mem_append_left _ rim
    · have emp : Ring.Residual.B16Ring.coreFaces 0=[] := by decide +kernel
      simp only [emp,List.not_mem_nil] at empty
  · exact List.mem_append_right _ outside

theorem simple_no {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {f : Fan} {c : Nat}
    (T : RealizationOf D (network f c)) (yes : simpleFit f=true) (cap : R≤workingUpper) : False := by
  obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp yes
  apply CoreArea.Residual.B16CoreArea.sound p (valid_price baseSource baseChecked p mem) T _ cap
  exact List.all_eq_true.mpr (fun t ht => decide_eq_true (zeroNet f c t (of_decide_eq_true (List.all_eq_true.mp hit t ht))))

end DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
