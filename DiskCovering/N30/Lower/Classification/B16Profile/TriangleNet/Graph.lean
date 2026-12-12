module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile

/-- Zero denotes the bare ten-shell triangle. In the other three charts
the extra shell site is on one of the three edges of the first deep fan. -/
def count (s : Fin 4) : ℕ := if s=0 then 10 else 9
def shellVertex (s : Fin 4) (j : ℕ) : ℕ :=
  let i:=j%count s
  if (s ≠ 0 ∧ s.val ≤ i) then i+1 else i
def color (s : Fin 4) (i : ℕ) : ℕ :=
  if i<count s-6 then 0 else if i<count s-3 then 1 else 2
def triple (a b c k : ℕ) : PathNet.SixteenProfile.Net.Node := PathNet.SixteenProfile.Net.node (if k=0 then a else if k=1 then b else c)

/-- Original DSS fan triangles in positive order, the optional SSS at its
original site, the three boundary DDS ports, and the filled central DDD. -/
def inner (s : Fin 4) (h b : ℕ) : PathNet.SixteenProfile.Net.Node :=
  if h<count s then triple (32+shellVertex s h) (32+shellVertex s (h+1)) (42+color s h) b
  else if h<10 then triple (32+(s.val-1)) (32+s.val) (32+(s.val+1)) b
  else if h=10 then triple 44 42 32 b
  else if h=11 then triple 42 43 (32+shellVertex s (count s-6)) b
  else if h=12 then triple 43 44 (32+shellVertex s (count s-3)) b
  else triple 42 43 44 b

theorem inner_range : ∀ (s : Fin 4) (h : Fin 14) (b : Fin 3),
    32≤(inner s h.val b.val).val ∧ (inner s h.val b.val).val<45 := by decide +kernel

def edge (s : Fin 4) (t : PathNet.SixteenProfile.Net.Word) (k : Fin 152) : PathNet.SixteenProfile.Net.Node×PathNet.SixteenProfile.Net.Node :=
  if k.val<32 then (PathNet.SixteenProfile.Net.node (k.val/2),PathNet.SixteenProfile.Net.node (16+(k.val/2+k.val%2)%16))
  else let f:=(k.val-32)/3
       let b:=(k.val-32)%3
       (PathNet.SixteenProfile.Net.node (45+f),if f<26 then PathNet.SixteenProfile.Net.face 0 t f b else inner s (f-26) b)

end DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile
