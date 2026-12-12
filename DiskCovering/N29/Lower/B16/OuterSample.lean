module

public import DiskCovering.N29.Lower.B16.OuterPose
meta import DiskCovering.N29.Lower.B16.OuterPose

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide Leaf.Classification.SixteenLeaf.Trace.RunBook
def Misses {k m:ℕ} [NeZero k] [NeZero m] (g:Fin k→ℕ) (size:k=m) (source:Fin m→ℕ) : Prop:=
  ∀ (f:Bool) (a:Fin m),(fun j=>g ((finCongr size).symm j))≠raw source f a

def tenNet : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (10+16) (10+16) := ⟨tenFaces,fun i=>ownerSite i,tenFees.get⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ten_rows : ∀ f a,Aligned tenWord.get tenNet f a := by native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ten_tariff : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked tenNet=true := by native_decide

theorem ten_misses {k:ℕ} [NeZero k] {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (size:k=10)
    (hr:0≤r) (cap:r≤(Root.cap:ℝ)) : Misses g size tenWord.get := by
  subst k
  intro f a same
  exact exclude hr cap tenWord.get C tenNet ten_tariff f a (ten_rows f a) (by simpa using same)

def elevenNet : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (11+16) (11+16) := ⟨elevenFaces,fun i=>ownerSite i,elevenFees.get⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eleven_rows : ∀ f a,Aligned elevenWord.get elevenNet f a := by native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eleven_tariff : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked elevenNet=true := by native_decide

theorem eleven_misses {k:ℕ} [NeZero k] {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (size:k=11)
    (hr:0≤r) (cap:r≤(Root.cap:ℝ)) : Misses g size elevenWord.get := by
  subst k
  intro f a same
  exact exclude hr cap elevenWord.get C elevenNet eleven_tariff f a (eleven_rows f a) (by simpa using same)
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
