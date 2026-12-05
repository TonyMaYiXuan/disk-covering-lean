module

public import DiskCovering.N26.Lower.B16.CapWords.Model
meta import DiskCovering.N26.Lower.B16.CapWords.Model

@[expose] public section

namespace DiskCovering.N26.Residual.B16CapWords
open Classification Classification.Uniform Candidate B16Uniform B16Caps.Fans B16CoreArea CompactData

def baseSource : Payload := ⟨595, "2 0 a 0 1 g 0 n g 1 2 h 1 g h 2 h i 4 i j 6 j k 8 k l a l m d m n 26 0 3evj 0 1 2eda 0 0 2e6g 1 1 2skn 1 0 1icp 2 1 18we 2 0 18we 3 1 1r06 3 0 1kc8 4 1 13h1 4 0 13h1 5 1 1uoy 5 0 1qao 6 1 10k8 6 0 10k8 7 1 1xik 7 0 1jqg 8 1 sp9 8 0 sp9 9 1 1t4b 9 0 1pnn a 1 lzx a 0 lzx b 1 lzx b 0 lzx c 1 1wj3 c 0 1vlg d 1 m7p d 0 m7p e 1 m7p e 0 m7p f 1 162l f 2 q 0 0 2 10 0 1 2 j 0 g 2 3gah 1 0 2 3m38 1 n 2 8xf 1 g 2 1f 2 1 2 15 2 2 2 l 2 h 2 67k 3 1 2 8x6 3 g 2 8xu 3 h 2 1y8t 4 2 2 8y3 4 h 2 23fe 4 i 2 1pa0 5 4 2 23fe 5 i 2 2mef 5 j 2 2ai7 6 6 2 2mef 6 j 2 2vd6 6 k 2 2gco 7 8 2 2vd6 7 k 2 3976 7 l 2 2ull 8 a 2 3976 8 l 2 426s 8 m 2 3b0p 9 d 2 426s 9 m 2 3m38 9 n 4 agd 0 4 1bz 1 3 79m 2 3 3rx 3 3 4zz 4 3 17j 5 3 26t 6 4 dp 7 3 2v1 8 4 xq 9 4 143 a 3 chx b 4 33t c 4 2q6 d 3 cvt e 3 61t f 0 a 0 f n 0 g n f e m f n m e m l c l k a k j 8 j i 6 i h 3 h g 26 0 162l 0 1 m7p 0 0 m7p 1 1 m7p 1 0 m7p 2 1 1vlg 2 0 1wj3 3 1 lzx 3 0 lzx 4 1 lzx 4 0 lzx 5 1 1pnn 5 0 1t4b 6 1 sp9 6 0 sp9 7 1 1jqg 7 0 1xik 8 1 10k8 8 0 10k8 9 1 1qao 9 0 1uoy a 1 13h1 a 0 13h1 b 1 1kc8 b 0 1r06 c 1 18we c 0 18we d 1 1icp d 0 2skn e 1 2e6g e 0 2eda f 1 3evj @89,8 f 2 j 0 n @89,7 g 2 8xf 1 n 2 1f 2 f 2 15 2 e 2 l 2 m 2 67k 3 f 2 8x6 3 n 2 8xu 3 m 2 1y8t 4 e 2 8y3 4 m 2 23fe 4 l 2 1pa0 5 c 2 23fe 5 l 2 2mef 5 k 2 2ai7 6 a 2 2mef 6 k 2 2vd6 6 j @89,7 j 2 3976 7 i 2 2ull 8 6 2 3976 8 i 2 426s 8 h 2 3b0p 9 3 2 426s 9 h 2 3m38 9 g 3 61t 0 3 cvt 1 4 2q6 2 4 33t 3 3 chx 4 4 143 5 4 xq 6 3 2v1 7 4 dp 8 3 26t 9 3 17j a 3 4zz b 3 3rx c 3 79m d 4 1bz e 4 agd f"⟩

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
    · have emp : B16Ring.coreFaces 0=[] := by decide +kernel
      simp only [emp,List.not_mem_nil] at empty
  · exact List.mem_append_right _ outside

theorem simple_no {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {f : Fan} {c : Nat}
    (T : RealizationOf D (network f c)) (yes : simpleFit f=true) (cap : R≤workingUpper) : False := by
  obtain ⟨p,mem,hit⟩ := List.any_eq_true.mp yes
  apply B16CoreArea.sound p (valid_price baseSource baseChecked p mem) T _ cap
  exact List.all_eq_true.mpr (fun t ht => decide_eq_true (zeroNet f c t (of_decide_eq_true (List.all_eq_true.mp hit t ht))))

end DiskCovering.N26.Residual.B16CapWords
