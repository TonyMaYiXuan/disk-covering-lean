module

public import DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.Proofs
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.Exit
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.VariantCodec
meta import DiskCovering.N30.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile (clipped edge)
open Root (upperRadius)
open scoped BigOperators

def mode (k : ℕ) : Fin 4 := ⟨(k/59049)%4,by omega⟩
def source (k : ℕ) : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Network := edge (mode k) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word k)
def key (s : Fin 4) (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word) : ℕ := s.val*59049+∑ i,(t i).val*3^i.val

theorem decode (s : Fin 4) (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word) : key s t<236196 ∧ mode (key s t)=s ∧ DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word (key s t)=t := by
  have b (i : Fin 10):=(t i).isLt
  have a0:=b 0;have a1:=b 1;have a2:=b 2;have a3:=b 3;have a4:=b 4
  have a5:=b 5;have a6:=b 6;have a7:=b 7;have a8:=b 8;have a9:=b 9
  have n:=s.isLt
  constructor
  · norm_num [key,Fin.sum_univ_succ];omega
  constructor
  · apply Fin.ext; norm_num [mode,key,Fin.sum_univ_succ];omega
  · funext i; apply Fin.ext;fin_cases i <;> norm_num [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word,key,Fin.sum_univ_succ] <;> omega

def validateRow (family : ℕ→DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Network) (r : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record) : Bool :=
  if r.k∈clipped then DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCappedAccept (family r.k) r.data else PathNet.Classification.SixteenProfile.Net.validate family r

theorem paid {family : ℕ→DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Network} {r : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Record} (h : validateRow family r=true)
    (z : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node→Point) (p : Fin 16→ℝ)
    (pin : ∀ i : Fin 16,z (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node i.val)=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.circle (2*Real.pi*p i))
    (bounds : ∀ i,0≤DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i ∧ DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i≤7/100)
    (rods : ∀ e,sqDist (z ((family r.k e).1)) (z ((family r.k e).2))≤upperRadius^2) : False := by
  by_cases cut : r.k∈clipped
  · rw [validateRow,ite_eq_left cut] at h
    exact DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net.capped_excluded (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net.checkCappedAccept_sound h) z p pin bounds rods
  · rw [validateRow,ite_eq_right cut] at h
    exact DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.excluded (PathNet.Classification.SixteenProfile.Net.validate_sound h) z p pin (fun i=>(bounds i).2) rods

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
