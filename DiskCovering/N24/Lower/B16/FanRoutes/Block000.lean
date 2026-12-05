module

public import DiskCovering.N24.Lower.B16.RoutedFans
public import DiskCovering.N24.Lower.B16.Profiles.Block000
public import DiskCovering.N24.Lower.B16.Profiles.Block001
public import DiskCovering.N24.Lower.B16.Profiles.Block002
public import DiskCovering.N24.Lower.B16.Profiles.Block003
public import DiskCovering.N24.Lower.B16.Profiles.Block004
public import DiskCovering.N24.Lower.B16.Profiles.Block005
public import DiskCovering.N24.Lower.B16.Profiles.Block008
public import DiskCovering.N24.Lower.B16.Profiles.Block009
public import DiskCovering.N24.Lower.B16.ProfileDirectory
public import DiskCovering.N24.Lower.B16.Profiles.Block006
public import DiskCovering.N24.Lower.B16.Profiles.Block007
public import DiskCovering.N24.Lower.B16.Profiles.Block010
public import DiskCovering.N24.Lower.B16.Profiles.Block011
meta import DiskCovering.N24.Lower.B16.Profiles.Block000
meta import DiskCovering.N24.Lower.B16.Profiles.Block001
meta import DiskCovering.N24.Lower.B16.Profiles.Block002
meta import DiskCovering.N24.Lower.B16.Profiles.Block003
meta import DiskCovering.N24.Lower.B16.Profiles.Block004
meta import DiskCovering.N24.Lower.B16.Profiles.Block005
meta import DiskCovering.N24.Lower.B16.Profiles.Block008
meta import DiskCovering.N24.Lower.B16.Profiles.Block009
meta import DiskCovering.N24.Lower.B16.ProfileDirectory
meta import DiskCovering.N24.Lower.B16.Profiles.Block006
meta import DiskCovering.N24.Lower.B16.Profiles.Block007
meta import DiskCovering.N24.Lower.B16.Profiles.Block010
meta import DiskCovering.N24.Lower.B16.Profiles.Block011

@[expose] public section

namespace DiskCovering.N24.B16.FanRoutes.Block000
open RoutedFans CompactData
def data : Payload := ⟨7, "1 1 0 3g 0 0 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block000.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block000.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block000

namespace DiskCovering.N24.B16.FanRoutes.Block002
open RoutedFans CompactData
def data : Payload := ⟨181, "u 1 0 80 1 6 3 1 0 8o 0 0 0 1 0 9w @6,5 ae @c,5 at @i,5 bo @o,5 es @u,5 l6 @10,5 lz @16,5 m9 @1c,5 me @1c,5 nh @1c,5 nm @1c,5 pp @1c,5 q5 @1c,5 rt @1c,5 sa @1c,5 23 @2u,5 ki 0 4 2 1 0 t6 @6,5 vk @c,5 vs @i,5 yb @o,5 zi @2c,5 nj 1 7 3 1 0 me @6,5 na @c,5 ma @i,5 l6 @o,5 lw 1 7 3"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block002.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block002.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block002

namespace DiskCovering.N24.B16.FanRoutes.Block003
open RoutedFans CompactData
def data : Payload := ⟨589, "2q 1 0 l0 1 7 3 1 0 cp 1 9 4 1 0 114 0 0 0 1 0 12d @6,5 xv 1 1 0 1 0 12u @i,5 13z @o,5 ui @i,5 2n 0 f 6 1 0 zb 0 c 5 1 0 ju @10,5 14a @1i,5 12z @1c,5 rb @1i,5 gi @1o,5 3v @2c,5 ik 0 @2o,4 ts @6,5 xa @2c,5 10m 1 @1o,4 14g @2o,5 tp @16,6 @2c,5 10l @2c,5 ij @2u,5 3w @2u,5 to 1 a 4 1 0 th @6,5 11x @30,5 pd @2u,5 49 @3o,5 100 @30,5 e9 @30,5 4b @2i,5 9y @2c,5 1q 0 5 2 1 0 3n @6,5 4g @c,5 4n @i,5 50 @6i,5 4t @6o,5 bd @10,5 fv @16,5 ja @1c,5 qr @1i,5 ua @1o,5 jb @46,5 12v @1u,5 qn @40,5 fs @3i,5 1f @86,5 iu @5u,5 u3 @60,5 vy 1 8 3 1 0 wz @6,5 ws @c,5 ti @4i,5 57 @86,5 wc @u,5 hv @4o,5 4m @4o,5 io @5u,5 ii @60,5 i2 @66,5 b9 @7i,5 11a @5c,5 or @5c,5 5e @3i,5 yp @3c,5 dy @3c,5 48 @2c,5 7s @20,5 1k @20,5 n1 0 @7u,4 m0 @1i,5 sj 1 d 5 1 0 9t @1o,5 3b @1o,5 75 @1o,5 18 @1o,5 3w 0 @4i,4 4m @96,5 cx @c,5 o9 @26,5 57 @26,5 yi @26,5 cu @20,5 3v @1u,5 7e @1u,5 1f @1u,5 nn @2u,5 kx @20,5 hm @2u,5 8g @1o,5 2k @1o,5 6g @1o,5 s @1o,5 dc 0 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block003.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block003.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block003

namespace DiskCovering.N24.B16.FanRoutes.Block004
open RoutedFans CompactData
def data : Payload := ⟨31, "5 1 0 o0 1 1 0 1 0 ch @6,5 kk 1 b 4 1 0 8a @i,5 2e 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block004.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block004.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block004

namespace DiskCovering.N24.B16.FanRoutes.Block006
open RoutedFans CompactData
def data : Payload := ⟨127, "l 1 0 12f 1 8 3 1 0 sc @6,5 rt @c,5 pq @i,5 16s 0 5 2 1 0 16t 1 2 0 1 0 pr 0 f 6 1 0 pe 0 @16,4 11y @6,5 tm @i,5 48 0 6 2 1 0 dx @6,5 ou @c,5 fd @10,5 q1 @16,5 xt 1 9 3 1 0 xb @6,5 jx 1 b 4 1 0 14t @1c,5 xu @26,5 q2 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block006.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block006.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block006

namespace DiskCovering.N24.B16.FanRoutes.Block059
open RoutedFans CompactData
def data : Payload := ⟨7, "1 1 0 13 0 0 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block059.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block059.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block059

namespace DiskCovering.N24.B16.FanRoutes.Block060
open RoutedFans CompactData
def data : Payload := ⟨55, "9 1 0 5u 0 0 0 1 0 6c @6,5 6m @c,5 6x @i,5 77 @o,5 7a @u,5 7k @10,5 7f 1 4 2 1 0 6c 1 4 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block060.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block060.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block060

namespace DiskCovering.N24.B16.FanRoutes.Block061
open RoutedFans CompactData
def data : Payload := ⟨247, "15 1 0 94 0 0 0 1 0 9i @6,5 b2 @c,5 bp @i,5 db @o,5 do @u,5 eq @10,5 fk @16,5 gm @1c,5 hd @1c,5 j3 @1c,5 jq @1c,5 qd @1c,5 rr @1c,5 u9 @1c,5 v8 @1c,5 27 1 6 3 1 0 c7 0 4 2 1 0 he @6,5 np @c,5 si @i,5 v6 @o,5 x2 @u,5 y2 @10,5 yg @2o,5 l8 1 b 5 1 0 yo @2u,5 zg @2u,5 104 @2u,5 zj 1 5 2 1 0 v8 1 1 0 @16,4 c 5 1 0 wb 0 9 4 1 0 w5 1 @c,4 z1 @u,5 yg @10,5 hd @10,5 nq 1 7 3 1 0 n3 @6,5 mx @c,5 lx 1 7 3"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block061.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block061.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block061

namespace DiskCovering.N24.B16.FanRoutes.Block062
open RoutedFans CompactData
def data : Payload := ⟨577, "2o 1 0 8z 1 b 5 1 0 10w 0 0 0 1 0 123 @6,5 12i @c,5 133 @i,5 z1 0 c 5 1 0 jq 1 1 0 1 0 2u @16,5 wj 0 9 4 1 0 148 @1c,5 qb 1 @u,4 133 @u,5 rr @10,5 zj @1c,5 gm @1c,5 6c 0 d 5 1 0 50 0 a 4 1 0 lx @6,5 y2 1 @i,4 bp @26,5 107 @1o,5 148 @2i,5 fj @20,5 123 @2u,5 zg @30,5 eq @36,5 4g @2o,5 v6 @1i,5 77 @2u,5 1c 0 5 2 1 0 2a @6,5 3j @c,5 4g @i,5 54 @o,5 50 1 7 3 1 0 7b @10,5 84 @60,5 b0 @1c,5 fj @1i,5 mi @1o,5 qb @1o,5 u9 @4u,5 w5 @1u,5 j3 @4u,5 26 @7c,5 x1 @66,5 107 @1c,6 @66,5 12i @4u,5 qd @4o,5 104 @4i,5 fk @4i,5 7f @66,5 54 @76,5 mx @6c,5 x2 @66,5 b2 @56,5 7a @4u,5 5t @9o,5 ip 0 @46,4 x1 1 8 3 1 0 wj @6,5 wb @c,5 h @u,6 1 @80,4 b0 @96,5 10w @46,5 yo @40,5 do @3c,5 7k @3c,5 3j @a0,5 n3 @96,5 si @90,5 9i @3u,5 6x @3u,5 13 @36,5 27 0 b 4 1 0 5u @3c,5 7b @bc,5 yg @26,5 1c @a0,5 he @ai,5 6c @2i,5 h 0 6 2 1 0 26 @6,5 2u @c,5 5t @i,5 84 @o,5 8z @u,5 l8 @10,5 db @3o,5 2a @bi,5 nq @co,5 np @ci,5 94 @46,5 6m 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block062.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block062.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block062

namespace DiskCovering.N24.B16.FanRoutes.Block063
open RoutedFans CompactData
def data : Payload := ⟨7, "1 1 0 c7 1 d 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block063.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block063.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block063

namespace DiskCovering.N24.B16.FanRoutes.Block064
open RoutedFans CompactData
def data : Payload := ⟨31, "5 1 0 i9 1 5 2 1 0 ep @6,5 10v 1 c 5 1 0 og @6,5 12e 0 c 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block064.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block064.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block064

namespace DiskCovering.N24.B16.FanRoutes.Block065
open RoutedFans CompactData
def data : Payload := ⟨145, "o 1 0 bi 0 5 2 1 0 n0 @6,5 r8 @c,5 ln 1 c 5 1 0 132 @o,5 14b 1 6 2 1 0 12e @6,5 sl 1 8 3 1 0 9h @u,5 15s 1 d @10,4 @6,5 35 @1c,5 r8 @i,5 ep 0 @i,5 0 @1i,4 87 @20,5 9h @c,5 ln @i,5 og @o,5 sl 0 a 4 1 0 n0 @1u,5 10v @16,5 i9 @1i,5 bi 1 d 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block065.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block065.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block065

namespace DiskCovering.N24.B16.FanRoutes.Block119
open RoutedFans CompactData
def data : Payload := ⟨25, "4 1 0 5u 0 0 0 1 0 5x @6,5 62 @c,5 6i 1 4 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block119.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block119.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block119

namespace DiskCovering.N24.B16.FanRoutes.Block120
open RoutedFans CompactData
def data : Payload := ⟨211, "z 1 0 86 0 0 0 1 0 80 1 6 3 1 0 85 @6,5 7v @c,5 9p @o,5 ad @u,5 bc @10,5 bh @16,5 c0 @1c,5 c9 @1i,5 fx @1o,5 hk @1u,5 mw @1c,5 n2 @1c,5 sk @1c,5 2a @2c,5 27 @2i,5 22 @2o,5 26 @2u,5 21 @30,5 sv 0 4 2 1 0 v9 @6,5 x0 @c,5 y1 @i,5 vm 1 1 0 1 0 yd @u,5 ku @c,5 10g @3c,5 zh 1 5 2 1 0 yi 0 c 5 1 0 ka @10,5 nb 1 7 3 1 0 m2 @6,5 mh @c,5 lm 1 7 3"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block120.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block120.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block120

namespace DiskCovering.N24.B16.FanRoutes.Block121
open RoutedFans CompactData
def data : Payload := ⟨547, "2j 1 0 kx 1 7 3 1 0 l9 @6,5 kj 1 1 0 1 0 115 0 0 0 1 0 125 @6,5 12o 1 c 5 1 0 13x @i,5 ul @u,5 yq 0 @i,4 ji @16,5 2q 0 f 6 1 0 65 0 d 5 1 0 131 @1o,5 zt @u,5 gl @20,5 6e @o,5 10g @1u,5 149 0 @2u,4 106 @1o,5 ia @16,6 @30,5 ei @36,5 6y @1u,5 2a 0 5 2 1 0 3j @6,5 4g @c,5 55 @4c,5 4x @4i,5 4s @4o,5 4w @4u,5 4r @50,5 b3 @1c,5 fl @1i,5 mh @1o,5 qe @1u,5 u6 @20,5 w4 @26,5 j4 @5u,5 4n @56,5 7d @4o,5 1x @56,5 mw @60,5 12j @30,5 106 @56,5 fi @50,5 7e @5o,5 1q @4i,5 ir @50,5 tw @56,5 x0 1 8 3 1 0 wi @6,5 ta @56,5 w4 @i,5 hw @5c,5 4m @2u,5 7j @7c,5 1v @30,5 bc @8o,5 10u @30,5 oj @2o,5 yq @2o,5 dm @2i,5 44 @1u,5 7l @1o,5 1j @1o,5 6 0 e 5 1 0 sk 1 @96,4 9g @1u,5 6y @1o,5 12 @1o,5 7 @u,5 cw 0 @3o,4 yi @20,5 co @20,5 7e @20,5 1f @20,5 hk @1o,5 6e @1c,6 @1u,5 26 0 6 2 1 0 2t @6,5 3x @c,5 4w @i,5 58 @o,5 85 @u,5 95 @10,5 l9 @16,5 da @36,5 7j @36,5 1i @2u,5 6n 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block121.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block121.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block121

namespace DiskCovering.N24.B16.FanRoutes.Block122
open RoutedFans CompactData
def data : Payload := ⟨67, "b 1 0 d2 0 8 3 1 0 yd 1 9 3 1 0 cf 1 1 0 1 0 7d @6,5 1e @c,5 c9 1 d 5 1 0 8c @o,5 65 @u,5 o @10,5 6 @16,5 jy 0 2 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block122.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block122.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block122

namespace DiskCovering.N24.B16.FanRoutes.Block123
open RoutedFans CompactData
def data : Payload := ⟨145, "o 1 0 i 1 6 3 1 0 e @6,5 b @c,5 h7 1 5 2 1 0 ir @6,5 f3 @c,5 am @i,5 d2 @o,5 8y @u,5 er @10,5 cw @16,5 8p @1c,5 b3 1 7 3 1 0 9j @6,5 8k @c,5 95 @i,5 8b @o,5 115 1 c 5 1 0 15y 0 0 0 1 0 15d 1 8 3 1 0 10u 0 @i,4 14n @c,5 8c 0 d 5 1 0 11r 0 c 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block123.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block123.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block123

namespace DiskCovering.N24.B16.FanRoutes.Block124
open RoutedFans CompactData
def data : Payload := ⟨583, "2p 1 0 134 1 8 3 1 0 12j @6,5 10x @c,5 131 0 c 5 1 0 9g 0 d 5 1 0 3q 1 7 3 1 0 3d @6,5 3j @c,5 34 @i,5 2k @o,5 2t @u,5 2d @10,5 gk 0 5 2 1 0 nb @6,5 rl @c,5 uk @i,5 wi @o,5 xi @u,5 l3 0 f 6 1 0 cf @2i,5 l7 @c,5 134 @1i,5 149 1 6 2 1 0 126 @6,5 co @3c,5 mb @16,5 sv @4c,5 rl @4i,5 ph @4o,5 qe @4u,5 oi @50,5 o7 @56,5 da @4o,5 o1 @5c,5 9p 1 @56,4 15y 1 @56,4 16q 1 b 4 1 0 13x @c,5 16o 1 2 0 1 0 pi @3i,5 dm @60,5 pw @3u,5 o 0 e 5 1 0 rs @1c,5 ei @6o,5 er 0 @76,4 zh @6,5 126 @c,5 fi @7c,5 tx @56,5 fx @2i,5 gl @7u,5 12 @1o,5 i 0 @56,4 13 @6,5 27 @c,5 34 @i,5 43 @o,5 4x @u,5 59 @9i,5 57 @5o,5 58 @5o,5 56 @5o,5 86 @4u,5 9j @1u,5 dp @20,5 lm @26,5 oi @26,5 t9 @26,5 hw @au,5 vw @8o,5 1e @4u,5 n2 @66,5 10x @2u,5 ia @4c,6 1 0 6 1 0 1f @5o,5 5u @76,5 f3 @5i,5 pv @5o,5 y1 1 9 3 1 0 xi @6,5 x8 @c,5 j4 @2c,6 @1i,5 1i @76,5 jy @8c,5 bh @8o,5 14n @56,5 ji @86,6 @2i,5 1j @86,5 6i 0 @20,4 8p @6,5 ka @90,5 mb @3c,5 1q 0 e 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block124.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block124.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block124

namespace DiskCovering.N24.B16.FanRoutes.Block125
open RoutedFans CompactData
def data : Payload := ⟨91, "f 1 0 b 0 7 2 1 0 21 @6,5 2d @c,5 4r @i,5 56 @o,5 7v @u,5 8b @10,5 kj 0 d 5 1 0 o1 @1c,5 1v 0 e 5 1 0 62 1 @i,4 8y 0 9 3 1 0 ku @u,5 l7 1 0 6 1 0 1x 0 e 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block125.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block125.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block125

namespace DiskCovering.N24.B16.FanRoutes.Block126
open RoutedFans CompactData
def data : Payload := ⟨265, "18 1 0 13 1 7 3 1 0 tw 1 6 2 1 0 pv @6,5 gk 1 8 3 1 0 fl @6,5 dp @c,5 125 1 d 5 1 0 16q 0 3 1 1 0 oj 0 @c,4 3d 0 @1c,4 4g @16,5 43 @1c,5 3x @1i,5 m2 @o,5 ph @u,5 ta @16,5 x8 @16,5 h7 0 @2c,4 v9 1 9 3 1 0 uk @6,5 u6 @c,5 t9 @i,5 ad @2o,5 15d @2c,5 ul @2o,5 pi 1 0 6 1 0 44 0 e 5 1 0 e 0 7 2 1 0 22 @6,5 2k @c,5 4s @i,5 57 @o,5 80 @u,5 8k @10,5 kx @16,5 o7 @1c,5 4m @1o,5 5x @56,5 am 0 @3c,4 vm @56,5 l3 @2i,5 4n @2i,5 c0 1 @2o,4 2q 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block126.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block126.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block126

namespace DiskCovering.N24.B16.FanRoutes.Block177
open RoutedFans CompactData
def data : Payload := ⟨97, "g 1 0 1 0 0 0 1 0 2 @6,6 1 3 2 1 0 1 @6,5 f @o,5 g @u,5 k @10,5 t @16,5 v @1c,5 17 @1i,5 1a @1o,5 1b @1o,5 1d @1c,5 1n @1c,5 1s @1c,5 3g 0 0 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block177.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block177.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block177

namespace DiskCovering.N24.B16.FanRoutes.Block178
open RoutedFans CompactData
def data : Payload := ⟨205, "y 1 0 4e 0 0 0 1 0 3h 1 2 1 1 0 1a @6,5 5g @i,5 5i @o,5 5p @u,5 5s @10,5 5u @16,5 5x @1c,5 5z 1 4 2 1 0 62 @1o,5 66 @1u,5 6c @1i,5 6i @1i,5 62 @u,5 73 @1o,5 77 @16,5 5x @1c,5 7a @10,6 @1o,5 5s @1u,5 7f @2c,5 7a @26,5 7r @1i,6 @2i,5 5u @u,6 @1o,5 6c @1o,5 5p @1i,5 5g @1i,5 66 @1c,5 5i @1c,5 81 @40,5 83 0 0 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block178.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block178.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block178

namespace DiskCovering.N24.B16.FanRoutes.Block179
open RoutedFans CompactData
def data : Payload := ⟨655, "31 1 0 86 0 0 0 1 0 80 1 6 3 1 0 8j @c,5 8q @i,5 9q @o,5 ad @u,5 an @10,5 bc @16,5 bp @1c,5 c0 @1i,5 ct @1c,5 d0 @1c,5 du @1c,5 ep @1c,5 f7 @1c,5 fu @1c,5 fx @1c,5 h7 @1c,5 f 0 f 6 1 0 hl @1i,5 hr @1i,5 g @i,5 ih @1o,5 ir @1o,5 jw @1o,5 k2 @1o,5 kh @1o,5 ho 1 1 0 1 0 k @1o,5 lz @20,5 m9 @1u,5 nh @1u,5 ot @1o,5 po @1o,5 q6 @1o,5 qq @1o,5 rs @1o,5 sb @1c,5 t5 @1c,5 k8 @20,5 tn @1i,5 ux @1i,5 s0 @2i,5 vj @1o,5 gu @2u,5 19 @4i,5 1u 0 4 2 1 0 2b @7o,5 28 @7u,5 25 @80,5 27 @86,5 23 @8c,5 1z @8i,5 21 @8o,5 63 1 8 4 1 0 c8 @1i,5 hf @1o,5 kb @1u,5 kv @20,5 np @26,5 sw @2c,5 v7 @2i,5 vn @2o,5 x2 @1c,5 y3 @i,6 @6c,5 1z @80,5 yd @1o,6 @6u,5 yf 0 @2i,4 yg @60,5 yj 1 9 4 1 0 yd @7i,5 l8 1 b 5 1 0 z2 @6i,5 zf @6i,5 y3 @86,5 21 @9u,5 10g @o,6 1 5 @36,4 @8u,5 23 @ai,5 yj 0 c 5 1 0 kb @7c,5 25 @b0,5 wd 0 @2c,4 10g @16,5 x2 @7i,5 wd 1 @10,4 z2 @1o,5 sw @7o,5 27 @c6,5 yg @26,5 hf @4o,5 28 @c6,5 63 0 d 5 1 0 1u @40,6 0 a 4 1 0 np @4c,5 yf 1 @o,4 c8 @40,5 2b @c6,5 nj 1 7 3 1 0 mb @6,5 nb @c,5 m2 @i,5 l3 @o,5 mx @u,5 lx 1 7 3"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block179.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block179.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block179

namespace DiskCovering.N24.B16.FanRoutes.Block180
open RoutedFans CompactData
def data : Payload := ⟨1387, "6f 1 0 kz 1 7 3 1 0 kj 1 1 0 1 0 cz 1 9 4 1 0 cp @6,5 ci @c,5 8z 1 b 5 1 0 116 0 0 0 1 0 124 @6,5 xq @16,5 2f 0 f 6 1 0 12p @o,5 13y @u,5 uj @1u,5 2m @o,5 za 0 c 5 1 0 jr @2c,5 2q @16,5 67 0 d 5 1 0 wu 0 @2o,4 147 @26,5 wt @36,5 ql 1 @16,4 130 @3i,5 r9 @3o,5 39 @2i,5 zt @1u,5 gj @46,5 3d @30,5 6h @1u,5 1t @4o,5 m1 0 a 4 1 0 ne @3u,5 3o @3u,5 yc 1 @2o,4 bu @3o,5 3q @3c,5 6j @36,5 1d @2u,5 ig 0 @6c,4 ts @6,5 xa @30,5 10n @3c,5 14h @36,5 tq @2u,5 10l @50,5 il @2o,5 u4 1 @2o,4 tk @6,5 th @c,5 ft @4o,5 11s @36,5 p9 @2u,5 49 @76,5 zz @30,5 ea @2u,5 4b @2i,5 76 @6i,5 1o @2i,5 m8 @4o,5 m7 @2o,5 vi @4i,5 9z @2o,5 3h @20,5 78 @20,5 19 @1u,5 8t @1u,5 5 1 8 4 1 0 l 0 5 2 1 0 1c @6,5 1q @c,5 1x @i,5 2a @o,5 3j @u,5 4g @10,5 4n @16,5 55 @1c,5 50 @co,5 4t @cu,5 4q @d0,5 4w @d6,5 4r @dc,5 60 @26,5 7b @26,5 7g @di,5 7d @do,5 84 @dc,5 b1 @2o,5 fh @2o,5 j5 @2o,5 4r @dc,5 mj @2u,5 qc @2u,5 u7 @66,5 4t @e0,5 w5 @16,6 @6c,5 4n @66,5 7d @dc,5 1x @66,5 26 @fo,5 x3 @do,5 105 @3c,5 w5 @6o,5 4w @f0,5 mq @du,5 12h @70,5 qc @70,5 50 @f6,5 105 @76,5 fh @2u,5 4g @2i,5 7g @fo,5 1q @2o,5 54 @fc,5 mq @e0,5 mj @2u,5 55 @2c,5 x3 @e0,5 b1 @26,5 3j @26,5 7b @20,5 1c @20,5 5 0 e 5 1 0 26 0 b @6i,4 @6,5 2a @2i,5 60 @2c,5 l @20,5 1g @l0,5 1f @l6,5 iv @fc,5 tv @fi,5 vx 1 8 3 1 0 x1 @6,5 wj @c,5 t8 @36,5 57 @io,5 wb @u,5 hx @3c,5 4m @3c,5 ip @fo,5 ib @fu,5 i3 @g0,5 b9 @kc,5 10t @40,5 oh @40,5 5a @3i,5 yr @3i,5 dn @3i,5 42 @2c,5 7m @20,5 1j @20,5 3p @lu,5 mz @ki,5 lo @1o,5 4x @1o,5 sj @ki,5 9f @1u,5 35 @1u,5 6y @1u,5 12 @1u,5 7 @6i,5 27 @6i,5 87 @26,5 27 @26,5 5v @1u,5 i @1u,5 4 @1o,5 3w 0 @60,4 4m @ki,5 cx @c,5 o7 @26,5 57 @26,5 yi @26,5 cs @1u,5 3v @1u,5 7e @1u,5 1f @1u,5 nl @oo,5 kx @20,5 4s @1i,5 hk @oo,5 8f @1o,5 2k @1o,5 6e @1o,5 s @1o,5 7 @1o,5 28 @ao,5 82 @1u,5 22 @1o,5 5q @1o,5 e @1i,5 1 @1i,5 3 0 6 2 1 0 8 @6,5 h @c,5 y @i,5 1i @o,5 26 @u,5 2u @10,5 3x @16,5 4l @1c,5 4w @1c,5 58 @i,6 @3c,5 5t @1i,5 6n @1i,5 7j @1i,5 85 @1i,5 93 @1i,4 1 a @1c,6 @4c,5 la @i,6 @4i,5 3x @4c,5 7j @4c,5 1i @4c,5 2a @wo,5 nr @vc,5 la @4o,5 4w @4o,5 nr @vc,5 93 @30,5 2u @20,5 6n @1u,5 y @1u,5 8 @1o,6 @hc,5 85 @20,5 26 @1o,5 5t 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block180.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block180.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block180

namespace DiskCovering.N24.B16.FanRoutes.Block181
open RoutedFans CompactData
def data : Payload := ⟨439, "21 1 0 h 1 1 0 1 0 3 @6,5 1h 0 8 3 1 0 1w 1 a 4 1 0 1v @6,5 61 1 c 5 1 0 d2 @o,5 o2 @16,5 56 @1c,5 ye 1 9 3 1 0 cg @1o,5 3u @1u,5 7d @20,5 1e @26,5 l @1i,5 kr 1 b 4 1 0 kl @6,5 4r @2u,5 c9 1 d 5 1 1 5 @30,5 2d @26,5 65 @26,5 o @20,5 6 @20,5 2b 0 @1i,4 7v @26,5 21 @26,5 5j @1o,5 b @1i,5 0 @1i,5 88 @1i,5 7t @1i,5 5f @1i,5 9 @1c,5 a 0 7 2 1 0 n @6,5 20 @c,5 2c @i,5 5h @o,5 64 @u,5 7u @10,4 1 @20,6 2c @2c,5 64 @2c,5 n @2c,5 7u @2c,5 20 @2c,5 5h @2c,6 @16,5 1b 1 4 2 1 0 1s @6,5 1d @c,5 1n @i,5 1a @o,5 k @u,5 v @10,5 g @16,5 17 @1c,5 t @1c,5 f @1c,5 au 0 @3b,4 c3 @6,5 fc @c,5 h8 @i,5 hs @o,5 k7 @c,6 1 @aw,4 q7 @16,5 rz @o,6 @i,5 rz @o,5 h8 @u,5 c3 1 3 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block181.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block181.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block181

namespace DiskCovering.N24.B16.FanRoutes.Block182
open RoutedFans CompactData
def data : Payload := ⟨469, "26 1 0 q7 1 3 1 1 0 fc @6,5 au @c,5 uy @i,5 ra @o,5 gn @u,5 pc @10,5 et @16,5 af @1c,5 k 1 6 3 1 0 g @6,5 f @c,5 ho 0 4 2 1 0 hr 1 5 2 1 0 k2 @6,5 h7 @c,5 c0 @i,5 ir @o,5 f7 @u,5 an @10,5 kh @16,5 hl @1c,5 jw @1c,5 fx @1c,5 bp @1c,5 ih @1c,5 ep @1c,5 ad @1c,5 80 0 f 6 1 0 d0 @1i,5 8q @1i,5 83 @1i,5 fu @1i,5 bc @1i,5 du @1i,5 9q @1i,5 86 @1i,5 ct @1c,5 8j @1c,5 81 @1c,5 c4 1 7 3 1 0 aq @6,5 bv @c,5 a2 @i,5 8w @o,5 9x @u,5 8k @10,5 8x 1 9 4 1 0 8h @6,5 14s 0 0 0 1 0 158 @6,5 14r 0 e 6 1 0 11d 1 c 5 1 0 15z @o,5 15e 1 8 @1i,4 @4i,5 11c 0 @o,4 14r @i,5 8w @50,5 xw 0 @20,4 11j 1 a 4 1 0 11c @6,5 os @1o,5 16a 1 6 2 1 0 15z @6,5 9x @66,5 11j @1o,5 158 @o,5 a2 @6o,5 8h 0 d 5 1 0 aq @70,5 os 0 @1u,4 11d @6,5 xw 1 @o,4 14s @1u,5 bv @7u,5 8x @16,5 c4 0 f 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block182.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block182.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block182

namespace DiskCovering.N24.B16.FanRoutes.Block183
open RoutedFans CompactData
def data : Payload := ⟨1207, "5l 1 0 ut 0 7 3 1 0 140 1 8 3 1 0 12f @6,5 oz 1 a 4 1 0 16i 1 d 5 1 0 16r 1 4 1 1 0 13m 0 c 5 1 0 15r @c,5 ej 0 f 6 1 0 p0 0 @10,4 11k @6,5 us @16,5 153 @16,5 g7 @u,5 a3 0 @1o,4 gx @16,5 1d 0 5 2 1 0 1t @6,5 3q @c,5 3d 1 @36,4 2q @6,5 3o @c,5 39 @i,5 2m @o,5 2f @u,5 6j 1 9 4 1 0 6h @6,5 67 @c,5 bu @20,5 gj @26,5 jr @2c,5 kj @2i,5 ne @2o,5 r9 @2u,5 uj @2u,5 kz @4i,5 wt @30,5 xq @1i,5 l3 @50,5 ci @46,5 yc 0 @2i,4 zt @6c,5 za @6i,5 m1 1 @66,4 130 @2i,5 13y 1 6 2 1 0 lx @6c,5 147 @c,5 124 @i,5 m2 @6u,5 cp @60,5 mb @76,5 ql @76,5 12p @1c,5 mx @7o,5 wu @8i,5 116 @1u,5 nb @7c,5 cz @7c,5 nj @7c,5 8z 0 b 4 1 0 w @60,5 u @66,5 k5 @ai,5 s7 @ai,5 q3 @ao,5 t3 @au,5 rm @b0,5 pg @b6,5 oa @5o,5 qo @bi,5 op @i,6 @bo,5 fa @bo,5 ek @bu,5 dz @c0,5 9u @5i,5 15t @7u,5 16p @7u,5 op @6u,5 13d @co,5 16p 1 2 0 1 0 pg @60,5 dz @bi,5 q3 @5u,5 3c @70,5 qs @cu,5 13d @d0,5 qo @66,5 qs @e6,5 15t @1i,5 rm @66,5 ek @d0,5 s7 @60,5 u 0 e 5 1 0 3c @5u,5 9u @60,5 t3 @6c,5 fa @e0,5 k5 1 0 6 1 0 w @10,5 4c @gc,5 eb 0 @6c,4 ox @6,5 101 @c,5 11z @i,5 tm @66,5 rw @gc,5 uw 1 @80,4 g5 @hi,5 154 @4u,5 uv @5c,5 g8 @gc,5 rx @2c,5 a0 @90,5 vh @5i,5 gy @h0,5 gv @30,5 4 0 @c6,4 7 @fo,5 i @c,5 12 @i,5 1j @o,5 27 @u,5 35 @10,5 42 @16,5 4m @1c,5 4x @1i,5 5a @1c,5 57 @au,5 5v @1i,5 6y @1i,5 7m @1i,5 87 @1i,5 9f @1i,5 dn @1i,5 hx @1i,5 lo @1i,5 oh @1c,5 t8 @1c,5 i3 @gu,5 vx @9i,5 27 @gi,5 sj @mc,5 yr @20,5 wb @9i,5 mz @no,5 10t @2c,5 wj @9i,5 ib @gi,5 tv @8i,5 1f @9i,5 3p @fc,5 b9 @fi,5 x1 @a6,5 ip @g6,5 iv @9i,5 1g @ai,5 1p @pu,5 1o @q0,5 1l @ju,5 5w @jo,5 f3 @a0,5 pu @a6,5 vz @ac,5 ya 1 9 3 1 0 xj @6,5 x8 @c,5 jc @e6,5 vz @bo,5 j @l6,5 jy @ai,5 jj @ao,5 jc @au,5 bi @sc,5 14o @fo,5 xj @d6,5 jj @e6,5 pu @d6,5 1l @e6,5 3r @tc,5 bi @k6,5 ya @co,5 jy @e6,5 f3 @e6,5 1o @f6,5 j 0 c @4c,4 @6,5 1p @fo,5 w 0 @40,4 2r @6,5 6k @c,5 8u @i,5 l5 @o,5 kg @do,5 md @g0,5 c5 @mo,5 vt 1 @1u,4 hp 1 @hc,4 ar @ec,5 1t 0 e 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block183.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block183.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block183

namespace DiskCovering.N24.B16.FanRoutes.Block184
open RoutedFans CompactData
def data : Payload := ⟨325, "1i 1 0 0 0 7 2 1 0 6 @6,5 b @c,5 o @i,5 1e @o,5 21 @u,5 2d @10,5 3u @16,5 4r @1c,5 56 @1c,5 5j @1c,5 65 @1c,5 7d @1c,5 7v @1c,4 1 5 @1c,5 cg @1c,5 kl 0 d 5 1 0 o2 @1i,5 1v 0 e 5 1 0 2b 1 @i,4 c9 0 b 4 1 0 ye 0 f 6 1 0 kr @10,5 d2 1 0 6 1 0 1w @10,5 l 0 c 4 1 0 61 @6,5 1h @o,5 x 0 9 3 1 0 1y 1 @1i,4 62 @1u,5 8y @i,5 l7 @o,5 kw @2u,5 l7 @1u,5 m @2o,5 ce @2o,5 kw 1 @20,4 ce 1 @3c,4 8y @2o,5 1y @3o,5 m @2o,5 62 @2u,5 x @3c,5 1a 0 3 1 1 0 3h @6,5 4e 1 5 2 1 0 3g @6,5 af @o,5 et @u,5 gn @10,5 pc @16,5 ra @1c,5 uy 0 3 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block184.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block184.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block184

namespace DiskCovering.N24.B16.FanRoutes.Block185
open RoutedFans CompactData
def data : Payload := ⟨703, "39 1 0 19 1 7 3 1 0 gu 0 5 2 1 0 k8 @6,5 s0 @c,5 sb 1 6 2 1 0 q6 @6,5 vj @c,5 t5 @i,5 ux @o,5 rs @u,5 nh @10,5 tn @16,5 po @1c,5 m9 @1c,5 qq @1c,5 ot @1c,5 lz @1c,5 gx 1 8 3 1 0 g7 @6,5 ej @c,5 a3 1 a 4 1 0 153 0 3 1 1 0 15r @6,5 11k 1 d 5 1 0 16r @i,5 12f 0 f 6 1 0 us 0 @10,4 13m 1 b 4 1 0 p0 @u,5 16i @i,5 140 @u,5 oz 0 @1c,4 ut 1 0 6 1 0 19 0 @40,4 1o @6,5 3h @c,5 4b @i,5 49 @3c,5 78 @u,5 76 @36,5 9z @16,5 ea @1c,5 il @1i,5 m7 @1o,5 p9 @1o,5 tq @1o,5 th @2i,5 xa @1u,5 vi @3o,5 zz @1u,5 10l @3u,5 m8 @4o,5 11s @20,5 14h @20,5 tk @3u,5 ts @3u,5 ft 0 @4u,4 10n @6,5 u4 @4i,5 ig @4i,5 gv 0 @76,4 rx @6,5 vh 1 9 3 1 0 uv @6,5 tm @c,5 gy @6c,5 g8 @6i,5 a0 @7c,5 154 @4c,5 11z @66,5 uw @6i,5 ox @6i,5 g5 @2o,5 101 @6u,5 rw 1 e 5 1 0 eb @76,5 4c 0 @c,4 1 0 7 2 1 0 e @6,5 s @c,5 1f @i,5 22 @o,5 2k @u,5 3v @10,5 4s @16,5 57 @1c,5 5q @1c,5 6e @1c,5 7e @1c,5 82 @1c,5 8f @1c,5 cs @1c,5 kx @1c,5 o7 @1c,5 4m @30,5 28 @c0,5 hk @6o,5 yi @1u,5 nl @40,5 cx @b6,5 3w @bc,5 1t @cc,5 ar 0 @6o,4 md @6,5 vt @c6,5 l5 @8c,5 hp @8c,5 kg 1 c 4 1 0 c5 @5o,5 8u @8c,5 2r @6u,5 6k @6o,5 w @6i,5 9 0 8 2 1 0 5f @6,5 7t @c,5 88 0 8 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block185.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block185.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block185

namespace DiskCovering.N24.B16.FanRoutes.Block186
open RoutedFans CompactData
def data : Payload := ⟨7, "1 1 0 8t 0 7 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block186.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block186.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block186

namespace DiskCovering.N24.B16.FanRoutes.Block197
open RoutedFans CompactData
def data : Payload := ⟨341, "u 2 0 sy 0 4 2 0 sx 0 4 2 3 0 5r 0 0 0 @5,6 5o 0 0 0 3 0 5y @g,4 @5,5 5x 0 0 0 2 0 77 1 4 2 0 77 0 0 0 1 0 ac @h,5 va @1o,4 @5,4 1 0 h6 1 5 2 2 0 y5 @25,4 y4 0 4 2 2 0 z7 @25,4 z8 @20,5 6d @2g,4 @5,5 6c @2g,5 6l @2w,4 @5,5 6i @2g,5 79 @37,4 @5,4 3 0 73 @2r,4 74 @5,8 1 0 eo @3d,5 zq @3t,4 zr @3d,5 fw @2w,5 y4 1 1 0 0 y5 1 1 0 3 0 74 @4g,4 @5,5 73 @25,6 @4l,4 @5,4 3 0 6i @4w,4 6l @5,8 3 0 6c @5c,4 6d @5,8 1 0 fw @5y,5 zr 1 5 2 0 zq 1 5 @32,4 @5h,5 @6f,9 3 0 5x @3z,4 5y @5,8 3 0 5o @2l,4 5r @5,8 1 0 h6 @7b,6 @3y,4 @5,4 1 0 ac 1 5 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block197.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block197.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block197

namespace DiskCovering.N24.B16.FanRoutes.Block198
open RoutedFans CompactData
def data : Payload := ⟨40, "4 2 0 z8 1 5 2 0 z7 1 5 2 2 0 sx 1 1 0 0 sy 1 1 0 1 0 ad 0 0 0 2 0 m6 1 7 3 @5,5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block198.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block198.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block198

namespace DiskCovering.N24.B16.FanRoutes.Block199
open RoutedFans CompactData
def data : Payload := ⟨463, "16 3 0 8l 0 0 0 0 8m @5,4 8j 0 0 0 3 0 8r @g,4 8s @l,4 8n 0 0 0 2 0 aj @w,4 ak @b,5 ey @17,4 ez @m,5 pn @1i,4 po @x,5 12b @1t,4 12c 0 0 0 1 0 155 @1u,5 9r @2a,4 9s @2a,4 9o @1u,5 ah @2a,4 ai @2l,5 bq @2g,4 br @2a,4 bn @2l,5 g2 @2a,4 g3 @2w,5 ru @2a,4 rv @37,5 145 @2a,4 146 @2a,5 15u @3o,5 ag @2a,4 @5,4 3 0 ao @2g,4 ap @2a,4 al @4v,5 c1 @2a,4 c2 @2a,4 bz @4k,5 hb @2a,4 @5,4 2 0 sd @2a,4 se @4k,5 um 1 1 0 0 un 1 1 0 1 0 15b 0 e 6 1 0 ep @4a,5 14c @2x,4 @5,4 3 0 dv @2r,4 dw @2l,4 du @4a,5 ew @2r,4 ex @4a,5 g0 @2r,4 g1 @4a,5 135 @20,4 136 @20,5 167 @4a,5 ev @3e,4 eu @8p,5 f8 @3e,4 f9 @38,4 f7 @3u,5 ha @2l,4 @5,4 3 0 k3 @2l,4 k4 @2l,4 k2 @4a,5 rc @3z,4 rd @3z,5 162 @3z,5 fx @4m,5 zx 0 c 5 @5,5 2 0 fz @3j,4 fy @4l,5 h9 @3j,4 @5,4 2 0 go @5j,4 gp @5j,5 157 1 6 2 1 0 h5 @4h,5 3f 0 f 6 @5,5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block199.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block199.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block199

namespace DiskCovering.N24.B16.FanRoutes.Block202
open RoutedFans CompactData
def data : Payload := ⟨1335, "3b 3 0 3k 0 5 2 @5,6 3i 0 5 2 3 0 28 1 6 3 0 29 @5,8 3 0 23 @g,4 24 @5,8 1 0 v5 0 4 2 1 0 m2 1 7 3 3 0 4h @1o,4 @5,5 4f 0 5 2 1 0 3d 1 7 3 1 0 xy 0 4 2 3 0 4z 1 7 3 0 53 @5,8 2 0 hi 0 4 2 0 hj 0 4 2 2 0 t1 @b,4 t2 @b,5 z5 0 0 0 0 z6 0 0 0 1 0 113 0 0 0 3 0 b4 @3z,4 b5 @44,4 av @2b,5 bt @45,5 hg @1p,4 hh @1u,4 hc @2l,5 ke @25,4 kf @2a,4 k9 @2a,5 vf @2l,4 vg @2l,5 zo @2a,4 zp @2a,5 120 @2a,5 fm @69,4 fn @6e,4 fe @4l,5 gh 0 5 2 2 0 kc @3z,4 kd @3z,5 vq @4a,4 vr @4a,5 y7 1 1 0 0 y6 1 1 0 1 0 xp 1 1 0 3 0 j6 @7y,4 j7 @7y,4 iy @6a,5 jp @6g,5 st @5j,5 10k @58,4 @5,4 3 0 mk @7d,4 @5,5 mf @91,5 sz @6a,4 t0 @51,4 su @6q,5 vd @57,4 ve @7s,5 y8 @57,4 y9 @57,4 xz @7h,5 zk 1 5 2 0 zl 1 @8v,4 13u @76,5 qf @76,4 qg @76,4 q8 @9h,5 r7 @4w,5 vb @6a,4 vc @9m,5 vo @57,4 vp @51,4 vl @a2,5 vl @51,4 vp @56,4 vo 1 1 0 2 0 vc @5h,4 vb @5h,5 uh @5h,5 ub @5y,4 uc @63,4 ub @br,5 uh @bx,5 y0 @br,5 w6 @7y,4 @5,5 w2 @7s,5 y6 @56,4 y7 @bg,5 vr @7h,4 vq @2b,5 kd @7s,4 kc @7s,5 jp @7s,5 iy @89,4 j7 @3d,4 j6 @8e,6 @e8,5 yz @cj,5 x5 0 9 4 @5,6 x3 0 9 4 3 0 yh @dg,4 @5,5 yg @df,5 yj 1 9 4 0 yk @5,8 1 0 zf @e1,5 10g @7c,4 10i @7h,4 10h @7h,5 147 @en,5 108 @ao,4 109 @ao,4 103 @en,5 zs 1 a 4 1 0 y0 @bg,5 w2 @6r,4 w6 @5,8 1 0 z0 0 0 0 2 0 10j @gi,4 @5,4 3 0 mq 1 c 5 0 mt @5,8 3 0 z3 @h9,4 z4 @he,4 yy @17,5 zm @hp,4 zn @1i,5 zn @au,4 zm 1 @ld,4 yy @b5,4 z4 @ba,4 z3 @ba,5 12y @eh,5 12k @90,4 12l @90,4 12k @g6,5 12y @g6,5 zl @h9,4 zk @h3,5 xz @8e,4 y9 @88,4 y8 @au,5 ve @82,4 vd @g5,5 su @88,4 t0 @4u,4 sz @gr,5 r7 @gr,5 q8 @56,4 qg @2f,4 qf @hd,5 13u 1 6 2 1 0 xy @hj,5 53 0 f 6 @5,6 4z 0 f 6 3 0 10h @h7,4 10i @94,4 10g @mk,5 zf @4q,5 yk 0 c 5 @5,6 yj 0 @68,4 yg @gb,4 yh @5,8 1 0 zs @m,5 103 @51,4 109 @4e,4 108 @k9,5 147 1 6 2 2 0 zp @hj,4 zo 1 @ln,4 vg @51,4 vf @kv,5 k9 @51,4 kf @4v,4 ke @fu,5 hc @51,4 hh @4p,4 hg @lx,5 gh @e5,5 fe @51,4 fn @2f,4 fm @h2,5 120 @56,5 v5 @b9,5 24 @56,4 @5,5 23 @56,5 29 @5m,4 @5,5 28 0 f 6 1 0 3d @5s,5 4f @3z,4 4h @5,8 1 0 m2 0 f 6 2 0 10j @eb,4 @5,4 1 0 z0 @az,5 mt 0 a 4 @5,6 mq 0 a 4 2 0 10k @f3,4 @5,4 1 0 st @ba,5 mf @4w,4 mk @5,8 1 0 yz @ci,5 x3 1 d 5 0 x5 @5,8 2 0 z6 @d9,4 z5 @6k,5 t2 @5t,4 t1 @mf,5 hj @5z,4 hi @fu,5 bt @br,5 av @5z,4 b5 @5z,4 b4 @br,5 113 @b5,5 ss @bx,5 3i @4x,4 3k @5,8"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block202.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block202.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block202

namespace DiskCovering.N24.B16.FanRoutes.Block203
open RoutedFans CompactData
def data : Payload := ⟨1151, "2s 3 0 nj 1 7 3 0 nk @5,8 3 0 mb @g,4 mc @5,8 2 0 m3 @w,4 @5,4 1 0 121 0 0 0 2 0 tt 0 7 3 @5,5 3 0 ty @b,4 tz @g,4 tv 0 @x,4 s7 1 8 3 3 0 n9 @2a,4 nd @2f,4 nc @1u,5 m4 @2q,4 @5,4 3 0 lv @31,4 ly @5,8 1 0 13v @2a,5 14f 1 1 0 0 14i @2a,5 wg 1 8 3 0 wp @5,4 wo 1 8 3 1 0 rj 1 8 3 2 0 m5 @44,4 @5,4 3 0 l3 @4a,4 l4 @5,8 3 0 kz @31,4 l2 @5,8 1 0 ug 1 1 0 2 0 tr @2a,4 @5,4 3 0 t7 @2l,4 tc @2q,4 tb 1 1 0 1 0 pg @4k,5 cz 1 9 4 0 d1 @5,8 3 0 cn @g,4 cq @5,8 1 0 122 @6j,5 14e 1 a 4 @5,5 2 0 tl @b,4 @5,4 3 0 i8 @m,4 if @5,8 1 0 eh @m,5 117 0 0 0 0 118 @5,4 112 @87,5 129 @g,4 12a @8i,5 143 @r,4 144 @8t,5 138 @6j,4 137 @4k,5 11u @6u,4 11t @4k,5 10o @75,4 10z @7a,4 10y @4k,5 15q 0 5 2 2 0 128 @2a,4 127 0 0 0 3 0 xo @82,4 xs @5x,4 xr @68,5 up @5x,4 uo @6j,5 rf @63,4 re @6u,5 p8 @2l,4 p7 @6u,5 ob @2l,4 ol @2f,4 ok @6u,5 16h 1 b 4 3 0 12s 1 c 5 0 12r @4p,4 12q 0 0 0 1 0 13w @2l,5 zd 0 c 5 0 ze @5,4 z9 0 c 5 2 0 zw @g,4 @5,4 2 0 zz @44,4 @5,4 3 0 yl @3n,4 yt @3n,4 ys @94,5 13d 1 d 5 2 0 142 @6u,4 141 @ew,5 ur @44,4 uq @ac,5 jo @44,4 jt @3y,4 js @b3,5 gr @3y,4 gq @be,5 ed @44,4 ec @be,5 dh @2l,4 dr @2f,4 dq @be,5 16j 1 2 0 1 0 uf @c6,5 2p 0 f 6 @5,6 2m 0 f 6 3 0 2s @g,4 @5,5 2q 0 f 6 2 0 3e @w,4 @5,4 2 0 4d @17,4 4e @12,5 42 @4f,4 45 @5,8 1 0 pf @1o,5 ww 0 9 4 0 wy @5,4 wr 0 9 4 2 0 14d @d2,4 147 @75,5 12x @f7,5 n6 0 a 4 0 n7 @5,4 mz 0 @cx,4 qs 0 @du,4 @13,9 3 0 wq @5s,4 wx @5s,4 wv @g4,5 r6 @gq,5 ne @5y,4 ng @5s,4 nf @cm,5 lj @5s,4 lq @5s,4 lp @h6,5 13c 0 @fi,4 ql @ac,4 qm @5,8 1 0 12w @ip,5 zv @ac,4 zu 0 c 5 3 0 sh 1 d 5 0 sp @5,4 so 1 d 5 1 0 qs @9l,5 13a @5n,4 139 @jx,5 rh @5t,4 rg @fo,5 gt @3t,4 gs @de,5 bs @3z,4 by @3n,4 bx @er,5 aa @3t,4 a8 @bv,5 9a @3t,4 9l @3t,4 9k @kz,5 15m @9l,5 r5 @bf,5 3a @9l,4 @5,5 39 @95,5 3d @a1,4 @5,4 3 0 3s @a7,4 3t @3c,4 3s @bk,5 31 @3c,4 36 @5,8 1 0 ri @ai,5 zy @fi,4 @5,4 1 0 gg @bv,5 6u @3t,4 6z @5,8 1 0 eg 0 @5i,4 gf @il,5 @2m,b 12 @4g,4 14 @5,8 1 0 s7 0 f 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block203.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block203.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block203

namespace DiskCovering.N24.B16.FanRoutes.Block204
open RoutedFans CompactData
def data : Payload := ⟨34, "3 2 0 11w 1 1 0 0 11v 1 1 0 2 0 pb @b,4 pa @b,5 ef @m,4 ee 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block204.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block204.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block204

namespace DiskCovering.N24.B16.FanRoutes.Block205
open RoutedFans CompactData
def data : Payload := ⟨1689, "4e 2 0 3m 0 5 @5,6 1 0 aw @6,5 is 0 7 3 3 0 1c @n,4 @5,9 3 0 1r @13,4 @5,5 1q 0 5 2 2 0 4k @1j,4 @5,4 1 0 ff @1p,5 tu 0 7 3 4 0 z 0 6 2 @5,6 y @5,8 1 0 12 0 6 2 @1k,6 @1p,7 4p @38,4 @5,4 1 0 iz @3e,5 vu 1 8 3 1 0 1j 0 6 2 3 0 3l @41,4 @5,5 3j @2y,5 4j @3p,4 @5,4 3 0 4y 1 7 3 0 51 @5,8 1 0 q9 @53,5 wf 1 8 3 4 0 2x @3e,4 2y @3j,4 2w @3o,4 2v @3e,5 33 @3e,5 4i @58,4 @5,4 3 0 4o @5e,4 @5,5 4n @5z,5 4t @2a,4 4u @5,8 1 0 u5 @7d,5 t8 1 1 0 4 0 3z @5o,4 @5,5 3y @5,8 1 0 42 @5o,5 52 @3t,4 @5,4 2 0 4v @44,4 @5,4 1 0 j2 1 1 0 1 0 hu @6,5 5d @5u,5 ax @8c,5 x4 0 9 4 @5,5 1 0 im 1 a 4 3 0 7c @7f,4 @5,5 7b @9p,5 7g 1 9 4 0 7h @5,8 1 0 fg @9v,5 10e @7d,4 10f @be,5 i7 1 a 4 4 0 6q @9k,4 6r @9k,4 6p @6l,4 6o @9p,5 6w @9p,5 7i @1u,4 @5,4 1 0 j0 @bk,5 w8 1 1 0 0 w7 @41,5 i1 1 a 4 1 0 7q @6,5 ay @cd,5 mn @9q,4 mo @co,5 mv 1 c 5 0 mu 1 c 5 3 0 b6 @a1,4 b7 @8c,4 az @df,5 fq @8c,4 fr @c1,5 qj @8i,4 qk @b3,5 12m @58,4 12n @fe,5 10s @87,5 97 @dg,4 6 @dl,4 7 @am,4 96 @dv,5 9e @dv,5 fo @6b,4 fp @g0,5 j8 @5p,4 j9 @3c,4 j1 @7o,5 ud @31,4 ue @6g,5 qi @4r,4 qh @8s,5 of @ah,5 de @fq,4 8 @fv,4 9 @cr,4 dd @cr,5 dl @an,5 j2 @65,5 4v 0 f 6 @5,5 2 0 52 @b,4 @5,4 1 0 5d @6,5 hu @g5,5 ml @5j,4 mm @5d,4 mg @is,5 qa @jp,5 w9 @5j,4 wa @5d,4 w3 @7c,5 10b @85,4 10a @c6,5 yn @dv,5 ld @dv,4 le @dv,4 lc @dv,4 lb @9u,5 ll @jj,5 qh @5o,4 qi @8k,5 ue @9o,4 ud 1 1 0 3 0 j1 @9z,4 j9 @a4,4 j8 1 1 0 2 0 fp @af,4 fo @eg,5 dl @g5,5 dd @es,4 9 @ex,4 8 @b6,4 de @6f,6 @84,5 u5 @1u,5 4u @5o,4 @5,5 4t 0 f 6 3 0 4n @c9,4 4o @5,8 2 0 4i @4k,4 @5,4 1 0 42 @if,5 3y @3i,4 @5,5 3z @5,8 1 0 t8 @o3,5 w7 @9x,4 w8 @pb,5 j0 @3z,5 7i 0 d 5 @5,5 1 0 7q @6,5 i1 @c,5 iz @4s,5 4p @4s,4 @5,4 2 0 1q @4c,4 @5,4 1 0 1j @7j,5 vu @3w,5 x6 @jd,4 x7 @ji,4 x3 0 9 4 2 0 10c @cg,4 10d @qg,5 12g @t2,5 mr 0 a 4 0 ms @5,4 mp 0 @h1,4 mz 0 @iw,4 nw @m,4 nx @r,4 nu @w,4 nv @r,5 sg 0 a 4 2 0 10a @dz,4 10b @uq,5 w3 @6h,4 wa @6h,4 w9 @8g,5 qa @9d,5 mg @6n,4 mm @6b,4 ml @8b,5 ll @p7,5 lb @6n,4 lc @6n,4 le @51,4 ld @92,5 yn @tr,5 mp @jl,4 ms @jq,4 mr 1 c 5 1 0 12g @aw,5 10d @5t,4 10c @bn,5 x3 1 d 5 0 x7 @5,4 x6 1 @7d,4 sg 1 d 5 4 0 nv @m,4 nu @r,4 nx @w,4 nw @r,5 mz 1 d @kd,4 @49,4 12m @cv,5 qk @4f,4 qj @d6,5 fr @49,4 fq @dx,5 az @4f,4 b7 @43,4 b6 @cv,5 9e @tr,5 96 @bo,4 7 @b2,4 6 @4p,4 97 @9a,5 10s @lq,5 q9 @fg,5 51 @ja,4 @5,5 4y @jf,5 4j @5n,4 @5,4 3 0 3j @4v,4 3l @5,8 1 0 33 @w1,5 2v @3i,4 2w @3c,4 2y @36,4 2x @87,5 wf @l3,5 10f @3i,4 10e @82,5 fg @i1,5 7h @dm,4 @5,5 7g 0 d 5 3 0 7b @3o,4 7c @5,8 1 0 6w @q4,5 6o @2w,4 6p @2w,4 6r @2k,4 6q @5b,5 i7 @f4,5 ff @jk,5 4k @32,4 @5,4 3 @es,6 1r @5,8 3 0 1c @2a,4 @5,9 1 0 12 @q4,5 y @2a,4 @5,5 z @5,8 1 0 tu 1 @x6,4 mu @f1,4 mv @dz,5 mo @2f,4 mn @7m,5 ay @k6,5 x4 @b9,4 @5,4 1 0 ax @6q,5 aw @j4,5 3m @38,4 @5,4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block205.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block205.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block205

namespace DiskCovering.N24.B16.FanRoutes.Block206
open RoutedFans CompactData
def data : Payload := ⟨1092, "2t 1 0 tv 0 7 3 1 0 i6 1 a 4 3 0 iw 0 7 3 0 ix @5,4 it 0 7 3 2 0 u1 @g,4 u2 @b,5 wk 1 8 3 0 wl 1 8 3 1 0 10r 1 1 0 2 0 cy 0 8 3 @5,5 4 0 d5 @b,4 d6 @g,4 d3 @l,4 d4 0 @12,4 f1 0 8 3 2 0 u0 @2a,4 @5,4 3 0 vv @1u,4 w1 @1z,4 w0 1 @r,4 te 1 1 0 0 td 1 1 0 1 0 oe @2a,5 o8 @h,4 @5,4 4 0 o3 @s,4 o4 @x,4 o6 @12,4 o5 @12,5 pu @2g,5 wh 1 8 3 3 0 wb @3z,4 we @5,8 1 0 ym @20,5 ya 1 9 3 2 0 wn @4r,4 wm @2s,5 tg @2s,4 tf 1 1 0 3 0 ht @33,4 hz @38,4 hy @38,5 dk @5i,5 cs @3p,4 cr @38,5 cj @3j,4 ck @3d,4 cm @3d,4 cl @4a,5 xf 1 9 3 1 0 t8 @4m,5 42 @4s,5 x8 0 f 6 3 0 in 1 a 4 0 iq @5,8 2 0 ic @g,4 id 1 a 4 1 0 10q @7z,5 n5 0 a 4 0 n4 0 @s,4 nl @b,4 @5,4 4 0 kr 1 b 4 0 kq @5,4 kt @a,4 ks 1 b 4 1 0 jy 1 b 4 2 0 ie @2a,4 @5,4 3 0 i0 @2l,4 i5 @2q,4 i4 @2a,5 od @a9,5 ls @7e,4 lr @ak,5 ky @5z,4 @5,4 4 0 kn @2a,4 km @2f,4 kp @2k,4 ko @2a,5 jg 1 b 4 3 0 b8 1 c 5 0 bb @5,4 ba 1 c 5 1 0 10p @c8,5 yv @7c,4 yu @cj,5 sr 1 d 5 0 sq 1 d 5 2 0 hk @b,4 @5,4 4 0 cb @m,4 ca @r,4 cd @w,4 cc 1 d 5 1 0 bg @12,5 111 @8v,4 110 @e7,5 on @8p,4 om @c8,5 dt @8p,4 ds @9b,5 9n @8v,4 9m @75,5 8e @91,4 8d @cu,4 1 1 @dh,4 4 @dm,4 3 @cp,4 2 @bw,5 14k 1 2 0 1 0 oc @bg,5 5b @63,4 @5,5 5c 0 f 6 2 0 46 @4k,4 @5,4 2 0 37 @37,4 @5,4 2 0 2l @37,4 @5,4 4 0 2g @37,4 2h @31,4 2j @2v,4 2i @cy,5 xd @1o,5 yx @24,4 yw @cd,5 dj @e1,5 7o @2g,4 7n @2a,4 7p 0 @6j,4 70 @2a,4 @5,4 2 0 6f @2a,4 @5,4 4 0 68 @2a,4 69 @2a,4 6b @2a,4 6a @du,5 je 0 @70,4 di @8d,5 47 @2g,4 @5,4 3 0 1j @2a,4 1m @5,8 2 0 15 @2a,4 @5,4 2 0 s @2a,4 @5,4 4 0 p @2a,4 q @2a,4 r @5,8 1 0 ps 1 0 6 1 0 my 0 @fd,4 sf @ai,5 n8 @fd,4 @5,4 2 0 lu @2r,4 lt @7y,5 9d @lj,5 7w @2x,4 7x @2x,4 7z @2r,4 7y @8p,5 be 0 @fp,4 lk @91,5 32 @97,5 ya @8l,5 sm @cu,4 sn @by,5 9c @b1,5 72 @3w,4 71 @nk,5 5k @3w,4 5l @3w,4 5n @3w,4 5m @8g,5 jy @66,5 9b @by,5 38 @3f,4 @5,4 2 0 16 @39,4 @5,4 4 0 c @3f,4 @5,5 d @5,8 1 0 f0 @5f,5 6v @81,5 12 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block206.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block206.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block206

namespace DiskCovering.N24.B16.FanRoutes.Block207
open RoutedFans CompactData
def data : Payload := ⟨393, "16 2 0 11 0 6 @5,6 2 0 30 @b,4 @5,4 1 0 90 @h,5 10 @s,4 @5,4 2 0 41 @13,4 @5,4 1 0 d7 @19,5 2z @1k,4 @5,4 2 0 40 @1v,4 @5,4 1 0 d9 1 1 0 2 0 6t @2c,4 @5,4 1 0 91 @2i,5 nt 0 a 4 0 ns 0 a 4 2 0 6s @34,4 @5,4 1 0 d8 @3a,5 lg 1 1 0 0 lf 1 1 0 1 0 92 @3r,5 lh @42,4 li @42,5 nz 1 d 5 0 ny 1 d 5 2 0 98 @4d,4 99 @47,5 df @47,4 dg @47,5 dg @1p,4 df @39,5 99 @20,4 98 @20,5 89 @6,6 0 7 @42,4 @4j,6 @2t,4 @5,4 2 0 2z @34,4 @5,4 2 0 lf @5x,4 lg @3w,6 @55,5 6s @3w,4 @5,4 1 0 d7 @5m,5 41 @4d,4 @5,4 2 0 10 @4o,4 @5,4 2 0 ny @5r,4 nz @5r,5 li @5a,4 lh @5a,6 @70,5 ns @4z,4 nt 1 d 5 1 0 91 @48,5 6t @4j,4 @5,4 1 0 90 @3l,5 30 @4p,4 @5,4 2 0 11 @47,4 @5,4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block207.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block207.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block207

namespace DiskCovering.N24.B16.FanRoutes.Block214
open RoutedFans CompactData
def data : Payload := ⟨227, "l 1 0 h5 1 5 2 2 0 3f 1 7 3 @5,5 2 0 h9 1 5 @5,6 2 0 fy @b,4 fz 1 5 2 1 0 157 0 0 0 2 0 gp 0 5 2 0 go 0 5 2 3 0 k2 @13,4 k4 @18,4 k3 @1u,5 ha @1j,4 @5,4 3 0 f7 @1u,4 f9 @1z,4 f8 @2l,5 eu @2a,4 ev @1z,5 162 1 8 3 2 0 rd @1z,4 rc 0 @3d,4 hb @32,4 @5,4 3 0 bz @32,4 c2 @2f,4 c1 @1z,5 al @2l,4 ap @2f,4 ao @4k,5 ag @2f,4 @5,4 1 0 15b @1z,5 un @3y,4 um @1z,5 se 1 6 2 0 sd 1 6 2 1 0 fx @5t,5 zx 1 a 4 @5,5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block214.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block214.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block214

namespace DiskCovering.N24.B16.FanRoutes.Block215
open RoutedFans CompactData
def data : Payload := ⟨454, "17 2 0 g1 1 5 2 0 g0 1 5 2 2 0 ex @b,4 ew 1 5 2 3 0 du @m,4 dw @r,4 dv 1 5 2 1 0 167 1 6 2 2 0 136 0 5 2 0 135 0 @18,4 g3 @1j,4 g2 @18,5 bn @1u,4 br @1z,4 bq @1z,5 ai @2a,4 ah @1z,5 9o @2l,4 9s @2f,4 9r @1z,5 15u @1z,5 146 1 6 2 0 145 @2a,5 rv @b,4 ru 1 6 2 1 0 ep @3o,5 14c @s,4 @5,4 2 0 ez @3o,4 ey @4a,5 ak @3u,4 aj @4a,5 8n @3d,4 8s @37,4 8r @4q,5 8j @3d,4 8m @37,4 8l @4q,5 155 @4q,5 12c @2r,4 12b @51,5 po @32,4 pn @2r,5 ad @6f,5 m6 0 f 6 @5,5 1 0 160 1 8 3 2 0 rq 1 8 3 @5,5 1 0 159 @h,5 pm @h,4 @5,4 2 0 14w 1 a 4 0 158 0 0 0 2 0 161 @13,4 15w @b,5 168 @5e,4 169 @m,5 15j 1 d 5 0 15n @7o,5 14z @18,4 156 @18,5 15a @2b,4 15c 0 e 6 2 0 15v @6m,4 163 @b,5 16g 1 b 4 0 16k 0 @9d,4 15x @2b,5 13g @1p,4 @5,4 2 0 163 @3p,4 15v @2x,5 15c @40,4 15a @1p,5 156 @8b,4 14z 0 c 5 2 0 16k 1 2 0 0 16g 0 c 5 1 0 159 @2h,5 pm @5k,4 @5,4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block215.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block215.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block215

namespace DiskCovering.N24.B16.FanRoutes.Block216
open RoutedFans CompactData
def data : Payload := ⟨79, "8 1 0 15x 1 6 2 2 0 13g 0 a 4 @5,5 2 0 169 1 6 2 0 168 0 0 0 2 0 15w @b,4 161 0 e 6 2 0 158 @m,4 14w 0 c 5 2 0 15n 1 2 0 0 15j 0 a 4 1 0 160 @s,5 rq 0 f 6 @5,5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block216.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block216.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block216

namespace DiskCovering.N24.B16.FanRoutes.Block217
open RoutedFans CompactData
def data : Payload := ⟨642, "1k 2 0 3d 1 7 3 @5,5 1 0 gf 0 5 2 1 0 s7 1 8 3 3 0 14 0 6 2 @5,6 12 0 6 2 3 0 3s 0 5 2 0 3t @5,4 3s 1 7 3 @1j,b 3 0 39 @1u,4 3a @5,8 1 0 r5 @1z,5 ri @1z,5 36 @1z,4 @5,5 31 0 6 2 2 0 3e @32,4 @5,4 3 0 2q @3d,4 2s @5,8 3 0 2m @3t,4 2p @5,8 1 0 uf @3y,5 pf @3y,5 45 @3y,4 @5,5 42 @1z,5 4e 1 8 3 0 4d 1 8 3 1 0 gg 0 5 2 2 0 zy 1 a 4 @5,5 1 0 eg 1 a 4 3 0 6z @5c,4 @5,5 6u @5c,5 bx @5c,4 by @5h,4 bs @1d,5 gs @5s,4 gt @1o,5 rg @63,4 rh @1z,5 139 @6e,4 13a @7b,5 15m 0 5 2 3 0 9k @7b,4 9l @7b,4 9a @5c,5 a8 @5s,4 aa @5n,5 gq @7m,4 gr @12,5 js @7x,4 jt @7x,4 jo @3y,5 uq @31,4 ur @49,5 141 1 6 2 0 142 1 6 2 1 0 16j @2a,5 dq @7h,4 dr @5s,4 dh @7m,5 ec @5y,4 ed @9w,5 nf @4f,4 ng @49,4 ne @ay,5 r6 @3n,5 wv @4f,4 wx @49,4 wq @6j,5 147 @2a,4 14d 0 c 5 1 0 13c 1 d 5 3 0 lp @6j,4 lq @6j,4 lj @9w,5 re @49,4 rf @7r,5 uo @49,4 up @5m,5 xr @4f,4 xs @49,4 xo @8i,5 127 @49,4 128 @49,5 16h 0 c 5 3 0 ok @6j,4 ol @6j,4 ob @bv,5 p7 @6j,4 p8 0 @56,4 ug @7g,5 l2 0 f 6 @5,6 kz 0 f 6 3 0 l4 @g,4 @5,5 l3 0 f 6 2 0 m5 @w,4 @5,4 1 0 pg @x,5 tb @6j,4 tc @6j,4 t7 @e5,5 tr @6j,4 @5,4 2 0 zu @c0,4 zv 1 a 4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block217.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block217.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block217

namespace DiskCovering.N24.B16.FanRoutes.Block218
open RoutedFans CompactData
def data : Payload := ⟨1172, "2y 1 0 12w 0 5 2 3 0 qm 0 a 4 @5,6 ql 0 a 4 1 0 qs 0 a 4 3 0 so @m,4 sp @r,4 sh 0 a 4 2 0 zw 1 a 4 @5,5 3 0 z9 @b,4 ze @g,4 zd 1 @1d,4 13w 1 6 2 3 0 12q 1 6 2 0 12r @5,4 12s @1z,5 13d @1z,5 ys 0 6 2 0 yt @5,4 yl 0 6 2 2 0 zz @g,4 @5,4 1 0 12x 0 5 2 2 0 147 @1j,4 14d 0 c 5 3 0 wr 1 d 5 0 wy @5,4 ww 1 d 5 1 0 qs 1 d 5 3 0 mz @m,4 n7 @r,4 n6 1 d 5 2 0 137 0 5 2 0 138 @1o,5 144 @37,4 143 1 @2g,4 12a @3i,4 129 @3t,5 112 @3t,4 118 @3y,4 117 1 @2w,4 15q 1 2 0 3 0 10y @3t,4 10z @3y,4 10o @3t,5 11t @49,4 11u @3t,5 13v @5c,5 ly 0 f 6 @5,6 lv 0 f 6 2 0 m4 @g,4 @5,4 3 0 nc @r,4 nd @w,4 n9 0 f 6 1 0 rj @m,5 wo @1d,4 wp @1i,4 wg @1d,5 14i 1 0 6 0 14f @6e,5 14e 0 c 5 @5,5 1 0 122 @7x,5 cq 0 d 5 @5,6 cn 0 @5x,4 d1 @g,4 @5,5 cz 0 @6j,4 eh @m,5 if @12,4 @5,5 i8 0 @6j,4 tl @1i,4 @5,4 1 0 121 @6e,5 m3 @4k,4 @5,4 3 0 mc @4v,4 @5,5 mb @4k,5 nk @4v,4 @5,5 nj @4k,5 s7 @56,5 tv @44,4 tz @49,4 ty 1 @ay,4 tt @4k,4 @5,4 2 0 s8 1 8 3 @5,5 2 0 rn @b,4 ro 1 8 3 1 0 15o @er,5 f4 0 8 3 0 f5 @5,4 f2 0 @x,4 s9 @18,4 @5,4 2 0 pj @1j,4 pk @18,5 16l @fz,5 px @18,4 py @1d,4 pu 0 @1u,4 rk @20,5 13b @bw,5 rp @2s,4 @5,4 2 0 pl @33,4 @5,4 1 0 16n @b5,5 xe 1 9 3 0 xn @5,4 xm 1 9 3 1 0 pg @3k,5 pg @a9,5 x9 @a4,4 x9 @x,4 @5,4 2 0 el @hp,4 em @h9,5 15i @ed,5 qt @j8,4 @5,4 3 0 jy 1 b 4 0 k1 @5,4 k0 1 b 4 2 0 en @ix,4 @5,4 1 0 16e @h,5 13f @kg,4 13e @k5,5 jf @18,4 jn @1d,4 jm 1 b 4 1 0 15g @gi,5 13i @hk,4 13h @gt,5 qu @hv,4 @5,4 3 0 bf @i6,4 bm @ib,4 bl @hk,5 15h @im,4 15p @j8,5 16f @37,4 16m @jj,5 16m 1 2 0 0 16f 0 c 5 2 0 15p @b,4 15h @ml,5 14y @m,4 14x 0 8 3 3 0 14p @x,4 14q @12,4 14p @ld,5 14x @fa,4 14y @ld,5 16n @ld,5 pl @g7,4 @5,4 2 0 rp @gd,4 @5,4 3 0 xm @dm,4 xn @dg,4 xe @i6,5 13e @lz,4 13f @lz,5 16e @32,5 en @gi,4 @5,4 3 0 jm @gt,4 jn @gt,4 jf @gd,5 16l 1 2 0 2 0 pk @f0,4 pj @jv,5 s9 @f0,4 @5,4 3 0 pu @it,4 py @iy,4 px @ep,5 qu @sd,4 @5,4 2 0 13h @so,4 13i @sj,5 15g @sj,5 bl 0 b 4 0 bm @5,4 bf 0 @8e,4 13b @tb,5 rk @m6,5 qt @pi,4 @5,4 1 0 15i @tc,5 em @k2,4 el @kd,5 k0 @k8,4 k1 @jw,4 jy @kd,5 15o @40,5 ro @ik,4 rn @nv,5 s8 @db,4 @5,4 3 0 f2 @mt,4 f5 @my,4 f4 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block218.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block218.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block218

namespace DiskCovering.N24.B16.FanRoutes.Block219
open RoutedFans CompactData
def data : Payload := ⟨1104, "2v 1 0 12 0 6 2 1 0 6v 0 6 2 2 0 16 0 6 @5,6 2 0 38 @b,4 @5,4 1 0 9b @y,5 f0 0 8 3 4 0 d 0 7 2 @5,6 c @5,8 2 0 15 @1j,4 @5,4 3 0 1m @1u,4 @5,5 1j @2a,5 47 @2a,4 @5,4 1 0 di @2x,5 ps @1z,5 r @1z,4 @5,5 q @29,4 p @1z,5 s @2k,4 @5,4 1 0 32 @45,5 lk @4b,5 ya 1 9 3 2 0 37 @4b,4 @5,4 2 0 46 @4m,4 @5,4 3 0 5c 1 8 3 0 5b @52,4 @5,4 1 0 oc @5p,5 xd 1 9 3 4 0 2i @4r,4 2j @4w,4 2h @4w,4 2g @4r,5 2l @52,4 @5,4 1 0 42 @65,5 t8 @65,5 x8 @2s,5 71 @6s,4 72 @4t,5 9c @7k,5 sn 0 a 4 0 sm 0 a 4 1 0 jy 1 b 4 4 0 5m @54,4 5n @54,4 5l @54,4 5k @73,5 70 @73,4 @5,4 3 0 7p 1 a 4 0 7n @78,4 7o @6m,5 dj @9j,5 yw @7k,4 yx @5v,5 je @1z,5 6a @6i,4 6b @4g,4 69 @4g,4 68 @92,5 6f @4m,4 @5,4 1 0 9d @b2,5 lt @8s,4 lu @bd,5 n8 1 d 5 @5,5 1 0 be 1 d 5 4 0 7y @5k,4 7z @3y,4 7x @3y,4 7w @aw,5 9m @84,4 9n @cq,5 ds @84,4 dt @cq,5 om @7z,4 on @b2,5 110 @69,4 111 @9i,5 14k 0 6 2 4 1 2 @a6,4 3 @ab,4 4 @ag,4 1 @cv,5 8d @63,4 8e @aw,5 dk @d1,5 hy @69,4 hz @5y,4 ht @ap,5 tf @5s,4 tg @82,5 wm 0 f 6 0 wn 0 f 6 1 0 xf 0 f 6 4 0 cl @63,4 cm @63,4 ck @63,4 cj @f5,5 cr @63,4 cs @fg,5 lr @5x,4 ls @bx,5 od @fm,5 i4 0 d 5 0 i5 @5,4 i0 0 d 5 2 0 ie @g,4 @5,4 1 0 jg 0 @6j,4 ko @x,4 kp @12,4 km @17,4 kn @12,5 ky @74,4 @5,4 1 0 oe @9w,5 td @70,4 te @hw,5 w0 @44,4 w1 @49,4 vv 0 f 6 2 0 u0 1 0 6 @5,5 1 0 pu 1 0 6 4 0 o5 @8o,4 o6 @8o,4 o4 @6j,4 o3 @hq,5 o8 @55,4 @5,4 1 0 sf @du,5 my 1 @3z,4 sq @eb,4 sr 0 a 4 2 0 yu @9g,4 yv @gy,5 10p @kt,5 ba 0 b 4 0 bb @5,4 b8 0 b 4 1 0 bg 0 @f8,4 cc @m,4 cd @r,4 ca @w,4 cb 0 b 4 2 0 hk @17,4 @5,4 1 0 ym @mh,5 we @8p,4 @5,5 wb @8u,5 wh @90,5 ya @4x,5 n4 @dq,4 n5 @dq,5 10q @ei,5 id @84,4 ic 0 d 5 3 0 iq @8f,4 @5,5 in @84,5 jy @84,5 ks @8w,4 kt @8q,4 kq @8e,4 kr @96,5 nl 1 e 5 @5,5 1 0 10r @g6,5 wl @bx,4 wk @7o,5 u2 @7o,4 u1 1 0 6 3 0 it @7z,4 ix @84,4 iw @84,5 f1 @84,5 d4 @8l,4 d3 @8q,4 d6 @8v,4 d5 1 @g6,4 cy @96,4 @5,4 1 0 i6 @bm,5 tv @9i,5 pt 0 8 3 1 0 jd 1 b 4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block219.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block219.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block219

namespace DiskCovering.N24.B16.FanRoutes.Block220
open RoutedFans CompactData
def data : Payload := ⟨217, "q 2 0 f6 0 8 3 @5,5 2 0 pz @b,4 q0 @b,5 xk 1 9 3 0 xl 1 9 3 1 0 14l 0 6 2 1 0 pu 0 8 3 1 0 xg 0 f 6 1 0 xh @o,5 jh 0 d 5 1 0 xg @10,5 pu 1 0 6 2 0 jz 1 b 4 @5,5 2 0 jk @b,4 jl 1 b 4 1 0 14m 0 6 2 2 0 bk 0 b 4 0 bj 0 @h,4 jh @n,5 xh 0 f 6 2 0 bj 1 d 5 0 bk 1 @22,4 14m 1 2 0 2 0 jl 0 d 5 0 jk 0 d 5 2 0 jz @b,4 @5,4 1 0 14l @s,5 xl 0 f 6 0 xk @1k,5 q0 1 0 6 0 pz @3a,5 f6 @b,4 @5,4 1 0 jd @43,5 pt 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block220.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block220.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block220

namespace DiskCovering.N24.B16.FanRoutes.Block226
open RoutedFans CompactData
def data : Payload := ⟨34, "3 2 0 ee 0 6 2 0 ef 0 6 2 2 0 pa @b,4 pb @b,5 11v @m,4 11w 0 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block226.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block226.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block226

namespace DiskCovering.N24.B16.FanRoutes.Block331
open RoutedFans CompactData
def data : Payload := ⟨49, "8 1 0 u 0 0 0 1 0 18 @6,5 19 @c,5 2o @i,5 2r @o,5 3c @u,5 3h @10,5 3r 1 2 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block331.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block331.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block331

namespace DiskCovering.N24.B16.FanRoutes.Block332
open RoutedFans CompactData
def data : Payload := ⟨97, "g 1 0 4a 0 0 0 1 0 4c 1 2 1 1 0 3h @6,5 19 @c,5 2r @i,5 4a @o,5 3c @u,5 18 @10,5 2o @16,5 u @1c,5 6h @1o,5 76 @1u,5 78 1 4 2 1 0 76 @6,5 6h @c,5 82 0 0 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block332.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block332.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block332

namespace DiskCovering.N24.B16.FanRoutes.Block333
open RoutedFans CompactData
def data : Payload := ⟨547, "2j 1 0 82 1 6 3 1 0 8i 0 0 0 1 0 8v @6,5 9v @c,5 a1 @i,5 as @o,5 bw @u,5 c6 @10,5 cv @16,5 d0 @1c,5 e0 @1c,5 e2 @1c,5 fb @1c,5 ft @1c,5 g6 @1c,5 gw @1c,5 hn @1c,5 hq @1c,5 ig @1c,5 jv @1c,5 k6 @1c,5 kg @u,6 1 1 0 1 0 l1 @1i,5 l5 @1i,5 m1 @1i,5 m8 @1i,5 md @1i,5 ni @1i,5 no @1i,5 oa @6,6 1 9 4 1 0 oq @1i,5 oy @1i,5 q4 @1i,5 qp @1i,5 qy @1i,5 ry @1i,5 u 0 f 6 1 0 t4 @1o,5 k6 @30,5 tj @1u,5 tk @1o,5 u4 @1o,5 u8 1 c 5 1 0 uu @1i,6 @40,5 18 @1i,5 vi @26,5 gw @4i,5 19 @20,5 l1 0 a 4 1 0 no @50,5 vt @2u,5 c6 @2c,7 7 3 1 0 wu @2c,6 @5u,5 xc 1 @16,4 xx @3c,5 q4 @6c,5 yc @3c,5 fb @6o,5 l5 @20,5 md @20,6 1 d 5 1 0 as @3c,5 hn 0 4 2 @7u,4 @6,4 t4 @c,5 vi @i,5 vt @o,5 yc @c,6 @40,5 zc @5c,5 102 @5c,5 yc @40,5 10n @i,6 1 5 @1i,4 @46,5 kg @o,6 @i,5 zc @o,5 t4 @2u,6 @3o,5 no 1 @50,4 md @6,5 ni @c,5 m8 @i,5 l5 @o,5 m1 1 7 3"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block333.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block333.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block333

namespace DiskCovering.N24.B16.FanRoutes.Block334
open RoutedFans CompactData
def data : Payload := ⟨595, "2r 1 0 l1 1 7 3 1 0 d0 1 9 4 1 0 cv @6,5 11b 0 0 0 1 0 11i @6,5 xx 1 1 0 1 0 12t 1 c 5 1 0 13n @o,5 uu @i,5 2o 0 f 6 1 0 zc 0 @o,4 jv @10,5 2r @i,5 wu 0 @20,4 14j 1 a 4 1 0 wu @1o,5 qp @1o,6 @20,5 qy @26,5 3c @1o,5 102 @1o,5 g6 @2o,5 3h @26,5 6h 0 d 5 1 0 m1 0 @1o,4 ni @3c,5 yc 1 @i,4 bw @3o,5 3r @3c,5 ig 0 @4u,4 tk @6,5 xc @3c,5 10n @4c,5 14j @30,5 tk @i,6 @46,5 ig @30,5 u4 @3u,5 tk @40,5 tj @46,5 ft @5o,5 11i @3c,5 oy @2u,5 4a @40,6 @2u,5 e2 @2u,5 4c @2i,5 76 @40,5 m8 @40,5 m8 @2o,5 vi @40,5 a1 @2u,5 3h @2o,5 78 @20,5 19 @20,5 82 0 b @90,4 0 8 3 1 0 oa @6,5 d0 @2c,5 md @5u,5 l5 @2i,5 kg @5u,5 8v @2o,5 2r @2c,5 ft 0 5 2 1 0 qp @6,5 u8 @2i,5 10n @i,5 12t @2o,5 qp @i,6 @16,6 @26,5 u4 @76,5 wu 1 @2u,4 tj @2c,5 ig @a6,5 11b @2c,5 oq @2c,5 zc @20,5 e0 @1u,5 4a @1u,5 ni @9i,5 m1 @20,5 t4 @9i,5 9v @26,5 3c @1u,5 76 @1o,5 18 @1o,5 d0 @5c,6 @1u,5 cv @1u,5 no @b6,5 l1 @20,5 hn @b6,5 8i @20,5 2o @1u,5 6h @1u,5 u @1u,5 82 1 1 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block334.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block334.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block334

namespace DiskCovering.N24.B16.FanRoutes.Block335
open RoutedFans CompactData
def data : Payload := ⟨121, "k 1 0 19 1 4 2 1 0 18 @6,5 u @c,5 as 0 2 1 1 0 c6 @6,5 fb @c,5 gw @i,5 hq @o,5 k6 @c,6 1 3 1 1 0 md @16,5 no @1c,5 q4 @1i,5 ry @10,6 @u,5 u4 @i,6 @16,5 gw @1c,5 no @1i,5 c6 1 3 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block335.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block335.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block335

namespace DiskCovering.N24.B16.FanRoutes.Block336
open RoutedFans CompactData
def data : Payload := ⟨691, "37 1 0 u4 1 3 1 1 0 q4 @6,5 fb @c,5 md @i,5 as @o,5 vt 0 6 3 1 0 vt @10,5 yc @16,5 vi @1c,5 kg @1i,5 t4 @1i,5 hn @1i,5 l5 1 9 4 1 0 l1 @6,5 xx @1u,5 uu @1u,5 jv @1o,5 wu @1o,5 qy @1o,5 g6 @1o,5 6h 0 f 6 1 0 ni @1u,5 bw @1u,5 xc @1i,5 tk @1i,5 ig @1i,5 tj 1 c 5 1 0 oy @1o,5 e2 @1o,5 76 @1i,5 m8 @1u,5 a1 @1o,5 78 @1o,5 82 0 d 5 1 0 oa 0 a 4 1 0 d0 @20,5 l5 @20,5 8v @20,5 u8 @1u,5 qp @1u,5 ft @1o,5 tj @1o,5 oq @1o,5 e0 @1c,5 m1 @1c,5 9v @1c,5 76 @1c,5 oa @1c,5 cv @1c,5 l1 @1c,5 8i @1c,5 6h @1c,5 82 @1c,5 hq 0 4 2 1 0 hq 1 5 2 1 0 k6 @6,5 gw @c,5 c6 @i,5 fb @o,5 as @u,5 kg @10,5 hn @16,5 jv @1c,5 g6 @1c,5 bw @1c,5 ig @1c,5 e2 @1c,5 a1 @1c,5 82 @80,5 d0 @1i,5 8v @1i,5 ft @1i,5 e0 @1i,5 9v @1i,5 cv @1i,5 8i @1c,6 @1i,5 c6 1 7 3 @cc,4 @6,4 bw @c,5 a1 @i,5 8v @o,5 9v @u,5 8i @i,7 @c0,4 8i @c6,4 2 0 @a0,4 2 2 0 0 0 @c,4 @90,4 11b @i,5 3 1 8 3 @o,4 e 6 1 0 8i @c0,5 11b 0 @16,4 0 @o,4 0 8v @ci,5 xx 0 @e0,4 11i @1i,7 @ao,4 oq @26,5 4 1 6 2 @1u,4 6 @4u,4 @do,5 11i @1o,5 2 @1u,4 0 a1 @e6,5 8i @c6,5 as @ei,5 oq @cc,5 11b @ci,5 xx 1 d @2u,5 @1o,4 bw @fc,5 8v @dc,5 c6 0 f 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block336.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block336.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block336

namespace DiskCovering.N24.B16.FanRoutes.Block337
open RoutedFans CompactData
def data : Payload := ⟨1255, "5t 1 0 2r 1 9 4 1 0 2o @6,5 jv 0 7 3 1 0 uu @6,5 xx @c,5 zc 1 c 5 1 0 13n 1 8 3 1 0 11i @6,5 cv 0 f 6 1 0 12t @i,5 11b @o,5 d0 @i,5 q4 1 a 4 1 0 oy @6,5 oq @c,5 e0 @1o,4 2 4 1 d @6,5 4 1 1 0 e0 @1o,5 13n 0 @o,4 3 @i,5 e2 @26,5 9v 0 d 5 1 0 fb @2i,5 4a @36,5 oy 0 @26,4 11i @6,5 ft @36,5 uu @20,5 2 @o,5 g6 @3o,5 a1 @1i,5 gw @40,5 2o 0 b 4 1 0 8i @6,5 hn @4i,5 as @2c,5 hq @2c,6 0 @5c,4 e0 @6,5 oq @c,5 zc @i,5 11b @o,5 ig @46,5 q4 @36,5 xx 1 @20,4 jv @50,5 0 @50,5 jv @4i,5 bw @4i,5 k6 @4i,5 2r @30,5 8v @36,5 kg @4c,5 c6 @30,6 1 0 6 1 0 3r 1 @90,4 3h @6,5 2r @c,5 3c @i,5 2o @o,5 6h @a6,5 bw 0 5 2 @5i,4 @6,4 jv @c,5 ni @i,5 qy @o,5 uu @u,5 l1 @6c,5 wu @16,5 xx @1c,5 l5 @6i,5 yc 0 @c0,4 102 @a6,5 zc @ac,5 m1 @bo,6 @2c,5 13n 1 6 2 1 0 m1 @76,5 14j @c,5 11i @i,5 m8 @7c,5 cv @a0,5 md @6o,5 qp @9u,5 12t @1c,5 wu @bo,4 0 11b @1o,5 ni @6o,5 d0 @b6,5 no @6o,5 u @f6,5 k6 @f0,5 ry @ei,5 q4 @eo,5 t4 @eu,5 qy @f0,5 oy @f6,5 oa @2i,6 @fc,5 oq @i,6 @f6,5 fb @f0,5 e2 @eu,7 @d0,4 9v @f0,5 3 @f0,7 @cc,4 oq @6o,5 13n @fi,7 2 0 @ec,4 @6o,4 e0 @f0,5 q4 @5u,5 3c @i6,5 qy @f0,5 13n @f6,5 qp @60,5 qy @h0,5 3 @1i,5 qy @66,5 e2 @gi,5 ry @5c,6 0 e 5 1 0 3c @f6,5 9v @fc,5 t4 @60,5 fb @d0,6 @c6,5 4c @ji,5 4a @ji,5 76 @l0,5 e2 @fo,5 oy @fu,5 tj @60,5 102 @g6,5 11i @gc,5 tk @4u,5 ft @h0,5 u4 @4o,5 18 @mi,5 ry @jc,5 uu @g6,5 u8 @gc,5 g6 @jc,7 @80,4 uu @5i,5 g6 @4c,6 @fi,5 18 @4c,5 3h @ji,5 a1 @jo,5 vi @5u,5 gw @gi,5 gw @gi,5 19 @5c,5 u 0 9 @g6,4 @6,5 6h @c,5 8i @i,5 l1 @o,5 hn @c0,6 @hu,5 as @lo,5 vt @7c,5 hq @co,5 c6 @30,7 @f0,4 3c @6,5 4a @c,5 76 @i,5 9v @o,5 e0 @u,5 m1 @10,5 oq @16,5 tj @1c,5 t4 @p6,5 zc @1i,5 ni @fc,6 @1o,5 wu @9o,5 ig @76,6 @l6,5 fb @nu,5 q4 @nu,5 yc 1 @4u,4 xx @6,5 xc @c,5 k6 @nu,7 @au,4 bw @o0,7 @di,4 xx @b0,5 jv @c0,5 q4 @n6,7 @9i,4 bw @r0,5 yc @ai,5 k6 @bu,5 fb @o0,5 2r @7c,5 8v @7i,5 l5 @7o,5 kg @au,5 md @co,5 c6 @70,6 1 c 4 @pc,4 @e0,4 as 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block337.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block337.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block337

namespace DiskCovering.N24.B16.FanRoutes.Block338
open RoutedFans CompactData
def data : Payload := ⟨529, "2g 1 0 19 0 3 1 1 0 2r @6,5 3h @c,5 3r 1 5 2 1 0 4c @6,5 3h @c,5 2r @i,5 4a @o,5 3c @u,5 2o @10,5 78 1 7 3 1 0 76 @6,5 6h @c,5 82 1 9 4 1 0 8v @2c,5 a1 @2i,5 bw @2o,5 d0 @2u,5 e2 @30,5 g6 @36,5 hn @36,5 ig @36,5 jv @1c,5 kg @1c,5 l5 @1c,5 m8 @1c,5 ni @1c,5 oa 1 c 5 1 0 oy @1i,5 qy @1i,5 t4 @1i,5 tk @1i,5 uu @1i,5 vi @1i,5 l1 0 d 5 1 0 vt @1o,5 tj 0 a 4 1 0 wu @1u,5 xc 1 @o,4 xx @1u,5 yc @1u,5 l5 @16,6 1 0 6 @3c,4 @5i,4 vi @6,5 yc @c,5 102 @2o,5 102 1 8 3 1 0 10n @6,5 zc @c,5 md 1 @2c,4 m8 @6,5 m1 @c,5 cv @4c,5 11i @3u,5 13n @3u,5 zc 0 f 6 1 0 14j @36,5 13n 1 4 @20,4 @i,5 m1 @4c,5 yc @36,5 tk @4c,5 14j @u,5 10n @1c,5 tk @4i,5 11i @1c,6 @1i,5 m8 @5o,5 vi @4i,5 cv 0 b 4 1 0 md @66,5 kg @50,5 ft 0 @4c,4 qp @6,5 10n @c,5 12t @26,6 @36,5 u4 @70,6 1 @1i,4 ig @70,5 11b @3u,5 zc @40,5 ni @86,5 t4 @70,5 d0 @2i,5 no @8o,5 hn 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block338.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block338.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block338

namespace DiskCovering.N24.B16.FanRoutes.Block339
open RoutedFans CompactData
def data : Payload := ⟨1213, "5m 1 0 19 1 7 3 1 0 18 @6,5 u @c,5 c6 0 5 2 1 0 gw @6,5 k6 @c,5 no @i,5 ry @6,6 1 6 @i,4 @6,5 u4 @c,5 q4 @i,5 md @o,5 vt @u,5 vi @10,5 t4 @16,5 l1 1 c 5 1 0 uu @1i,5 qy @1i,5 ni @1i,5 tk @1i,5 oy @1i,5 m8 @1i,5 oa 0 d 5 1 0 l5 @1o,5 u8 @1o,5 qp @1i,5 tj @1i,5 oq @1i,5 m1 @16,6 @1i,5 l1 @1i,5 hq 1 8 3 1 0 gw @6,5 fb @c,5 hn @i,5 g6 @o,5 e2 @u,5 d0 @10,5 ft @16,5 e0 @1c,5 cv @1c,5 as 1 a 4 1 0 a1 @6,5 9v @c,5 8i @4u,4 2 2 0 3 1 1 2 3 1 b 4 1 0 11b 0 f 6 1 0 11i 1 d 5 1 2 4 1 9 3 1 0 11i @i,5 oq @4u,5 xx 1 0 6 1 0 2o @6c,6 0 @26,4 13n @1i,5 12t @1o,5 oy @1i,7 @10,4 13n @20,5 oy @6c,5 uu @1i,6 0 e 5 1 0 4a 0 @2u,4 e0 @6,5 zc @c,5 q4 @7c,5 jv @2i,5 2r @10,5 3h @4o,5 3c @4u,5 6h @9c,5 g6 0 @6i,4 qy @6,5 wu @c,5 102 @4i,4 0 13n @o,5 14j @4o,5 qp @9c,5 wu @4i,5 u @au,5 ry @5u,5 qy @60,5 qp @66,5 e2 @60,5 3 @4i,6 @5o,5 qy @au,5 qy @60,5 3c @4i,5 4c @2i,5 e2 @4o,5 102 @4u,5 ry @bu,5 g6 @70,5 3h @5i,5 u 0 c @4c,4 @6,5 18 0 @86,4 3c @6,5 76 @c,5 9v @i,5 m1 @o,5 t4 @di,5 ni @7o,5 fb @70,5 yc 1 @1o,4 k6 1 @7i,4 bw @7u,5 3r @70,5 19 0 @ei,4 3h @6,5 4c @d6,5 4a @d6,5 78 @c6,5 76 @cc,5 82 @gu,5 a1 @16,5 e2 @1c,5 ig @1i,5 m8 @1o,5 oy @1u,5 tk @20,5 tj @gu,5 xc @7i,5 vi @bu,5 102 @2o,5 10n @di,5 m8 @8u,5 11i @30,5 14j @7i,5 tk @dc,5 tk @7o,5 ft @bo,5 10n @bu,5 u4 @ci,5 ig @4i,6 @g0,5 18 @g6,5 gw @b6,5 ry @bc,5 u4 @fc,5 vi @fi,5 uu @fo,5 tk @fu,5 u8 @g0,5 tj @g6,5 gw @gu,5 g6 @h0,5 ft @fo,5 a1 @h0,5 2 @5o,5 11i @9o,5 uu @ei,5 oy @8c,5 4a @ei,7 @ai,5 @b0,6 @8c,5 ry @8o,5 e2 @8i,5 4c @66,5 18 @b0,5 76 @b6,5 19 @b0,5 3h @b6,5 78 @f6,5 a1 @bi,5 m8 @bo,5 vi @f6,5 m8 @5o,7 @80,4 gw @i0,5 vi @b6,5 gw @b6,5 a1 @76,5 3h @6o,6 @di,5 78 @1c,7 @46,4 82 0 a @u0,4 0 7 2 @k0,4 @6,4 6h @c,5 82 @i,5 8i @o,5 cv @u,5 l1 @10,5 oa @16,5 hn @ko,5 no @du,5 d0 @5i,5 as @fi,5 md @fi,5 vt @hu,5 l5 @5u,5 hq @hi,5 kg @f6,5 c6 @f6,5 8v @6c,5 2r 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block339.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block339.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block339

namespace DiskCovering.N24.B16.FanRoutes.Block340
open RoutedFans CompactData
def data : Payload := ⟨583, "2p 1 0 u 0 4 1 1 0 18 @6,5 2o @c,5 3c @i,5 4a @o,5 6h @u,5 76 @10,5 82 @16,5 8i @1c,5 9v @1c,5 cv @1c,5 e0 @1c,5 ft @1c,5 l1 @1c,5 m1 @1c,5 oa @1c,5 oq @1c,5 qp @1c,5 tj @1c,5 u8 1 0 6 1 0 hn 0 8 3 1 0 t4 @6,5 zc @1u,5 10n @1u,5 no 1 b 4 1 0 ni @6,5 d0 1 d 5 1 0 11b @2c,5 12t @1i,5 wu 0 @i,4 qp @1u,5 ig 0 @16,4 10n @26,5 u4 1 e 5 1 0 ft @2i,5 as 0 6 2 1 0 fb @6,5 md @c,5 q4 @i,5 u4 @o,5 vt 0 a 4 1 0 yc 1 7 2 1 0 l5 @2o,5 xx @c,5 wu @i,5 xc @o,5 tj @4i,5 hq @4i,5 k6 1 9 3 1 0 kg @6,5 jv @c,5 ig @i,5 c6 @4o,5 bw @4u,5 8v @4o,4 2 0 @60,5 11b @66,5 xx @4o,5 oq @6i,5 2r @5i,5 jv @4u,5 zc @5i,5 q4 @4u,5 e0 @5i,5 4a @5c,5 3r @26,6 0 @30,4 ni @6,5 yc @6i,5 m1 @5u,5 k6 @6i,5 t4 1 c 4 1 0 fb @6i,5 9v @4i,5 3c @36,5 76 @36,5 18 @30,6 0 @60,4 8v @6,5 d0 @c,5 l5 @i,5 oa @3c,5 kg @8i,5 md @8c,5 cv @3i,5 c6 @36,5 no @3c,5 vt 1 a 3 1 0 l1 @40,5 hq @30,5 hn @36,5 as @9o,5 8i @3u,5 2o @3c,5 6h @3c,5 u @3c,5 82 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block340.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block340.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block340

namespace DiskCovering.N24.B16.FanRoutes.Block348
open RoutedFans CompactData
def data : Payload := ⟨13, "2 1 0 qv 0 0 0 1 0 qv 1 3 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block348.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block348.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block348

namespace DiskCovering.N24.B16.FanRoutes.Block353
open RoutedFans CompactData
def data : Payload := ⟨325, "y 2 0 a6 0 0 0 0 a7 0 0 0 2 0 e7 @b,4 e8 @b,5 p5 @m,4 p6 @m,5 11p @x,4 11q 0 0 0 1 0 150 @13,5 a9 @1e,4 ab @1e,5 gd @1p,4 ge @1p,5 r3 @20,4 r4 @20,5 13s @2b,4 13t @1e,5 15k @2h,5 a5 @2s,4 a4 @2s,5 h3 @2s,4 h4 @2s,5 s5 @2s,4 s6 @2s,5 uz 1 1 0 0 v0 1 1 0 1 0 151 0 e 6 1 0 e1 @34,5 11h 1 a 4 2 0 e5 @3l,4 e6 @3f,5 gb @3f,4 gc @3f,5 v3 @3f,4 v4 @3f,5 13o @1q,4 13p @1q,5 16b @3l,5 e4 @3w,4 e3 @3f,5 h1 @3w,4 h2 @3f,5 s2 @2t,4 s1 1 1 0 2 0 qz @34,4 r0 @34,5 15l @34,5 g4 @68,5 11g 0 c 5 2 0 ga @4u,4 g9 @4j,5 gz @4u,4 h0 @4j,5 h0 @4j,4 gz @1q,5 g9 @4u,4 ga @4u,5 152 1 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block353.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block353.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block353

namespace DiskCovering.N24.B16.FanRoutes.Block354
open RoutedFans CompactData
def data : Payload := ⟨241, "p 1 0 qw 0 0 0 1 0 13k 1 8 3 3 0 ov 0 0 0 0 ow @5,4 oo 0 0 0 2 0 p3 @g,4 p4 @b,5 r1 @r,4 r2 @m,5 v1 @12,4 v2 @x,5 11l 1 1 0 0 11m 1 1 0 1 0 16d 0 7 3 2 0 p2 @1u,4 p1 @1p,5 s3 @25,4 s4 @20,5 s4 @13,4 s3 1 1 0 2 0 p1 @1e,4 p2 @1e,5 16c 1 4 1 1 0 qx @3k,5 13j 0 c 5 2 0 r0 @3k,4 qz @3f,5 s1 @3v,4 s2 @3q,5 h2 @2t,4 h1 @1q,5 e3 @34,4 e4 @34,5 15l 1 4 1 2 0 v0 @4t,4 uz @4t,5 s6 @3w,4 s5 @2t,5 h4 @47,4 h3 @34,5 a4 @4i,4 a5 @4i,5 151 1 4 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block354.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block354.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block354

namespace DiskCovering.N24.B16.FanRoutes.Block356
open RoutedFans CompactData
def data : Payload := ⟨61, "a 1 0 11g 0 0 0 1 0 g4 0 5 2 1 0 13j @c,5 qx @c,5 13l 1 1 0 1 0 13l @o,5 qx @c,5 13j 1 6 2 1 0 g4 @o,5 11g 1 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block356.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block356.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block356

namespace DiskCovering.N24.B16.FanRoutes.Block357
open RoutedFans CompactData
def data : Payload := ⟨333, "11 1 0 13k 0 0 0 1 0 qw 1 8 3 1 0 11h @c,5 e1 1 a 4 3 0 11e 0 0 0 0 11f @5,4 119 0 0 0 2 0 11n @g,4 11o @b,5 13q @r,4 13r @m,5 13r 1 1 0 0 13q 1 1 0 2 0 11o @b,4 11n 1 1 0 3 0 119 @m,4 11f @r,4 11e 1 1 0 1 0 166 1 d 5 2 0 11m @2a,4 11l @25,5 v2 @1j,4 v1 @1j,5 r2 @1u,4 r1 @1u,5 p4 @25,4 p3 @1u,5 oo @2g,4 ow @2l,4 ov @1u,5 16d 1 b 4 1 0 13l @4s,5 13l @26,5 13p @4g,4 13o @4b,5 v4 @3e,4 v3 @3p,5 gc @3e,4 gb @40,5 e6 @3k,4 e5 @3k,5 16b 1 2 0 1 0 13k @3w,5 qw 0 a 4 @6o,4 @48,4 13k @c,5 13j @4k,5 qx @4k,5 13t @49,4 13s @5s,5 r4 @49,4 r3 @63,5 ge @49,4 gd @6e,5 ab @49,4 a9 @5y,5 15k @2e,5 qv @6a,5 qv 0 f 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block357.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block357.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block357

namespace DiskCovering.N24.B16.FanRoutes.Block358
open RoutedFans CompactData
def data : Payload := ⟨87, "b 1 0 11h 1 1 0 1 0 e1 0 8 3 1 0 e1 @c,5 11h @c,5 11g @o,5 g4 1 d 5 2 0 11q 1 1 0 0 11p 1 1 0 2 0 p6 @b,4 p5 @b,5 e8 @m,4 e7 @m,5 a7 @x,4 a6 @22,5 150 1 2 0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block358.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block358.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block358

namespace DiskCovering.N24.B16.FanRoutes.Block365
open RoutedFans CompactData
def data : Payload := ⟨301, "u 2 0 h3 0 2 1 0 h4 0 2 1 2 0 s5 @b,4 s6 @b,5 uz 1 3 1 0 v0 1 3 1 1 0 151 0 0 0 2 0 a5 0 3 1 0 a4 0 3 1 2 0 h1 @1e,4 h2 @1e,5 s2 @13,4 s1 1 @m,4 qz @1e,4 r0 @1e,5 15l @1e,5 e4 @1e,4 e3 @1e,5 gz @2s,4 h0 @2s,5 h0 @2h,4 gz @1e,5 g9 @2s,4 ga @2s,5 152 1 8 3 2 0 ga @2s,4 g9 @2s,5 s3 @46,4 s4 @46,5 s4 @3v,4 s3 @2s,5 p1 @46,4 p2 @46,5 16c 1 6 2 2 0 p2 @46,4 p1 @46,5 s1 @5k,4 s2 @5k,5 h2 @59,4 h1 @46,5 e3 @5k,4 e4 @46,6 @1e,5 r0 @5k,4 qz @5k,5 s6 @59,4 s5 @59,5 h4 @59,4 h3 @5k,5 a4 @4h,4 a5 @6y,6 @2s,5 v0 @6y,4 uz 0 3 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block365.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block365.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block365

namespace DiskCovering.N24.B16.FanRoutes.Block366
open RoutedFans CompactData
def data : Payload := ⟨265, "t 1 0 qx 1 3 1 1 0 13j 1 8 3 1 0 g4 @c,5 11g 1 8 3 2 0 v2 1 3 1 0 v1 1 3 1 2 0 r2 @b,4 r1 @b,5 p4 @m,4 p3 1 3 1 3 0 oo @x,4 ow @12,4 ov @1v,5 16d 1 d 5 2 0 11m 0 3 1 0 11l 0 @1j,4 v4 @1u,4 v3 @1u,5 gc @25,4 gb @25,5 e6 @2g,4 e5 @39,5 16b 1 4 1 2 0 13p @1e,4 13o 0 @3q,4 qw @3w,5 13k 0 c 5 2 0 r4 @3k,4 r3 @3k,5 ge @3k,4 gd @3v,5 ab @3k,4 a9 @4z,5 15k @1q,5 13t 1 4 1 0 13s 1 4 1 1 0 e1 @5m,5 11h 0 a 4 2 0 p6 @4d,4 p5 @5a,5 e8 @4j,4 e7 @5l,5 a7 @42,4 a6 @6p,5 150 @3g,5 11q @1q,4 11p 1 4 1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block366.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block366.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block366

namespace DiskCovering.N24.B16.FanRoutes.Block368
open RoutedFans CompactData
def data : Payload := ⟨163, "h 2 0 h0 1 5 2 0 gz 1 5 2 2 0 g9 @b,4 ga 1 5 2 1 0 152 1 a 4 2 0 ga 0 5 2 0 g9 0 @s,4 gz @b,4 h0 @b,5 h2 @1e,4 h1 @1e,5 e3 @1p,4 e4 @1e,5 15l 1 8 3 2 0 r0 @1e,4 qz @1e,5 s1 @1p,4 s2 @1p,5 h4 @2s,4 h3 @2s,5 a4 @33,4 a5 @2s,5 151 @1e,5 v0 @2s,4 uz @2s,5 s6 1 6 2 0 s5 1 6 2 1 0 g4 @3q,5 11g 1 a 4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block368.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block368.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block368

namespace DiskCovering.N24.B16.FanRoutes.Block369
open RoutedFans CompactData
def data : Payload := ⟨741, "1y 2 0 gc 1 5 2 0 gb 1 5 2 2 0 e6 @b,4 e5 1 5 2 1 0 16b 1 6 2 2 0 13p 0 5 2 0 13o 0 @s,4 v4 1 6 2 0 v3 @m,5 ge @1e,4 gd @1e,5 ab @1p,4 a9 @1e,5 15k @1e,5 13t @13,4 13s @1p,5 r4 @1e,4 r3 1 6 2 1 0 e1 @2c,5 11h 0 c 5 2 0 e8 @34,4 e7 @34,5 a7 @3f,4 a6 @34,5 150 @34,5 11q @2t,4 11p @3f,5 p6 @34,4 p5 @3q,5 a4 1 7 3 0 a5 1 7 3 1 0 151 1 a 4 2 0 v0 0 7 3 0 uz 0 7 3 2 0 s6 1 8 3 0 s5 1 8 3 2 0 h4 @b,4 h3 @b,5 ab @1e,4 a9 @1e,5 15k @s,5 13t @13,4 13s @13,5 r4 @1e,4 r3 @1e,5 ge @1p,4 gd @1p,5 a7 @2s,4 a6 @2s,5 150 @26,5 11q @2h,4 11p @2h,5 p6 @2s,4 p5 @2s,5 e8 @33,4 e7 1 8 @13,5 @3v,4 11q 1 a 4 0 11p @46,5 p6 @b,4 p5 @4h,5 e8 @m,4 e7 @4s,5 a7 @x,4 a6 1 a 4 3 0 14u 1 c 5 0 14v @5,4 14u 0 0 0 2 0 15f @5p,4 1 @5u,5 164 @5j,4 165 @m,5 16u @a1,4 16v @x,5 16v 1 d 5 0 16u @6g,5 165 @b,4 164 @ay,4 2 1 0 3 1 0 15f 0 3 1 @b,4 0 0 0 15f 0 0 0 @2l,4 a 4 0 14v @3y,4 14u 0 e 6 @2l,4 8 3 2 1 @71,5 164 @cb,4 165 @m,5 16u 1 4 1 0 16v @x,5 16v 1 b 4 0 16u @d8,5 165 @b,4 164 0 3 1 3 0 119 @4k,4 11f @4p,4 11e 1 c 5 1 0 166 1 8 3 3 0 11e 0 @m,4 @5,4 119 @ck,5 11n @g,4 11o @cv,5 13q @r,4 13r @d6,5 13r @4v,4 13q 1 d 5 2 0 11o @56,4 11n @b,5 165 @bb,4 164 @6p,4 2 1 0 e 6 0 15f 0 e 6 @7g,4 8 3 0 14v @az,4 14u @eu,5 15f @hc,4 1 @hh,5 164 @4k,4 165 @fg,5 16u 1 2 0 0 16v @fr,5 16v 1 9 3 0 16u 0 3 1 1 0 150 @69,5 a6 0 f 6 0 a7 0 f 6 2 0 e7 @b,4 e8 @b,5 p5 @m,4 p6 @m,5 11p @x,4 11q 0 f 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block369.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block369.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block369

namespace DiskCovering.N24.B16.FanRoutes.Block370
open RoutedFans CompactData
def data : Payload := ⟨1229, "3a 2 0 11l 1 a 4 0 11m 1 a 4 1 0 16d 0 0 0 3 0 ov 0 a 4 0 ow @5,4 oo 0 a 4 2 0 p3 @g,4 p4 @b,5 r1 @r,4 r2 @m,5 v1 @12,4 v2 @x,5 11o @1u,4 11n 1 a 4 3 0 119 @25,4 11f @2a,4 11e @2a,5 166 1 6 2 3 0 11e @2a,4 11f @2f,4 119 @2a,5 11n @2q,4 11o @2l,5 13q @31,4 13r @2w,5 13r 1 b 4 0 13q 1 b 4 3 0 oo 1 c 5 0 ow @5,4 ov 1 c 5 1 0 16d 1 6 2 2 0 11m 0 c 5 0 11l 0 c 5 2 0 v2 1 d 5 0 v1 1 d 5 2 0 r2 @b,4 r1 @b,5 p4 @m,4 p3 @m,5 16v 1 6 2 0 16u 0 0 0 2 0 165 @b,4 164 0 e 6 2 2 1 @1u,4 15f 0 c 5 3 0 14u @x,4 14v @12,4 14u @6e,5 15f 1 4 1 2 1 @5,4 0 164 1 2 0 0 165 @70,5 16u 1 0 6 0 16v 0 @7x,4 15k @1u,4 0 a9 0 f 6 0 ab 0 f 6 2 0 gd @b,4 ge @b,5 r3 @m,4 r4 @m,5 13s @x,4 13t @x,5 11p @4w,4 11q 0 @5d,4 150 @52,5 a6 0 d 5 0 a7 0 @52,4 e7 @b,4 e8 @b,5 p5 @m,4 p6 0 d 5 1 0 151 @65,5 a5 @2s,4 a4 @2s,5 h3 @33,4 h4 @33,5 s5 @3e,4 s6 @3e,5 uz @46,4 v0 1 0 6 2 0 v3 0 7 3 0 v4 0 7 3 2 0 13o 1 8 3 0 13p 1 8 3 1 0 16b @h,5 e5 0 8 3 0 e6 0 8 3 2 0 gb @b,4 gc @b,5 v1 @1e,4 v2 @1e,5 11l @1e,4 11m @1e,5 16d 0 e 6 @e3,4 8 3 0 ow @1j,4 oo @1j,5 p3 @1u,4 p4 @1u,5 r1 @25,4 r2 0 @2m,4 13l @2s,5 13l @ax,5 13r @39,4 13q 1 @2s,4 11o @3k,4 11n 1 8 3 @ef,4 8 3 0 11f @40,4 11e @40,5 166 1 4 1 @ef,4 @m,4 @45,4 119 @45,5 11n @4g,4 11o @4g,5 13q @4g,4 13r @2m,5 11h @5e,5 e1 @9v,5 p1 @ik,4 p2 @ik,5 16c @dp,5 p2 @if,4 p1 @i4,5 s3 @if,4 s4 @i4,5 s4 @fu,4 s3 1 b 4 @eb,4 a 4 0 p3 @i4,5 oo @k9,4 ow @ke,4 ov @ke,6 @d9,5 11m @jn,4 11l @jc,5 v2 @hd,4 v1 @1j,5 r2 @ho,4 r1 1 b 4 1 0 16b @gm,5 13p @h8,4 13o @h8,5 v4 @h8,4 v3 @h8,5 gc @hj,4 gb @hj,5 e6 @hu,4 e5 @hu,5 16u @i5,4 16v @as,5 16v 1 4 1 0 16u @fe,5 165 @b,4 164 @j2,4 2 1 @mk,4 15f 0 @m9,4 14u @x,4 14v @12,4 14u @bd,5 15f 1 2 0 2 1 @5,4 0 164 @h8,4 165 @9u,5 16b @h8,5 e5 @h8,4 e6 @h8,5 gb @hj,4 gc @h8,5 v3 @hj,4 v4 @h8,5 13o @im,4 13p @eg,5 13s @m4,4 13t @h8,5 15k @ma,5 a9 @h8,4 ab @h8,5 gd @hj,4 ge @hj,5 r3 @hu,4 r4 @h8,5 15l @nd,5 e4 @je,4 e3 @j3,5 h1 @je,4 h2 @hj,5 s2 @l3,4 s1 @gx,5 qz @le,4 r0 @h8,5 p5 @qv,4 p6 @qq,5 11p @r1,4 11q @m0,5 150 @qw,5 a6 0 b 4 0 a7 0 @ar,4 e7 @b,4 e8 0 @98,4 11g @my,5 g4 @j9,7 d 5 0 v0 1 @kn,6 @s0,4 a5 @lq,4 a4 @lq,5 h3 @m1,4 h4 @m1,5 s5 @mc,4 s6 @lq,5 152 @pa,5 ga @lq,4 g9 @l4,5 gz @lq,4 h0 @ey,5 h0 @pl,4 gz @lf,5 g9 @pw,4 ga 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block370.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block370.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block370

namespace DiskCovering.N24.B16.FanRoutes.Block371
open RoutedFans CompactData
def data : Payload := ⟨191, "k 1 0 qv 0 5 2 1 0 qv 1 8 3 2 0 gd 0 5 2 0 ge 0 5 2 2 0 r3 @b,4 r4 @b,5 13s @m,4 13t @13,5 15k @s,5 a9 0 6 2 0 ab 0 6 2 2 0 gb @1e,4 gc @1e,5 v3 @1p,4 v4 @1p,5 13o 1 6 2 0 13p 1 6 2 1 0 16b @26,5 e5 @1e,4 e6 0 @h,4 qw @34,5 13k 1 d 5 2 0 r1 @34,4 r2 @34,5 v1 @3f,4 v2 @3f,5 11l @1q,4 11m @1q,5 16d 0 c 5 3 0 ov @34,4 ow @39,4 oo @39,5 p3 @3k,4 p4 0 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block371.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block371.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block371

namespace DiskCovering.N24.B16.FanRoutes.Block372
open RoutedFans CompactData
def data : Payload := ⟨955, "2r 1 0 13j 0 5 2 1 0 qx 0 a 4 1 0 13l 1 6 2 1 0 13l @c,5 13k @o,5 qw 1 d 5 2 0 13q 0 5 2 0 13r 0 5 2 2 0 13r 1 6 2 0 13q 1 6 2 2 0 11o @b,4 11n 1 6 2 3 0 119 @m,4 11f @r,4 11e @1v,5 166 1 2 0 3 0 11e 0 @m,4 @5,4 119 0 @1d,4 11n @g,4 11o 0 @2s,4 13k @2y,5 qw 0 f 6 1 0 11h @3a,5 e1 0 @2y,4 s2 1 8 3 0 s1 1 8 3 2 0 qz @b,4 r0 1 8 3 1 0 15l @3f,5 e4 0 8 3 0 e3 0 @s,4 h1 @b,4 h2 @b,5 s4 @1e,4 s3 @1e,5 p1 @1p,4 p2 @1e,5 16c 1 b 4 2 0 p2 @1e,4 p1 @1e,5 s3 @1p,4 s4 0 @26,4 qx @2c,5 13j @62,5 r2 @34,4 r1 @34,5 p4 @3f,4 p3 1 8 3 3 0 oo @3q,4 ow @3v,4 ov @3k,5 16d 1 2 0 2 0 11m @3k,4 11l @3k,5 v2 1 9 3 0 v1 1 9 3 2 0 e3 1 a 4 0 e4 1 @8v,4 15l @8d,5 r0 0 a 4 0 qz 0 a 4 2 0 s1 @b,4 s2 @b,5 h2 1 b 4 0 h1 @46,5 e6 @1e,4 e5 @1e,5 16b @4n,5 13p @1e,4 13o @1e,5 v4 @13,4 v3 @59,5 gc @1e,4 gb 1 b 4 1 0 15k @au,5 13t 1 d 5 0 13s @b5,5 r4 @b,4 r3 @bg,5 ge @m,4 gd @br,5 ab @x,4 a9 @c2,5 164 @18,4 165 @c2,5 16u @3e,4 16v @cd,5 16v 1 2 0 0 16u 0 c 5 2 0 165 @b,4 164 @4m,4 2 1 @9k,4 15f 0 @6x,4 14u @x,4 14v @12,4 14u @c2,5 15f 1 @by,4 1 0 6 1 0 16d 0 5 2 3 0 ov 0 f 6 0 ow @5,4 oo 0 f 6 2 0 p3 @g,4 p4 @b,5 r1 @r,4 r2 @m,5 v1 @12,4 v2 @x,5 11l 1 0 6 0 11m @1z,4 0 13o @5c,4 13p 1 d 5 1 0 16b @3o,5 e5 0 d 5 0 e6 @e0,5 gb @b,4 gc @eb,5 v3 @m,4 v4 0 @13,4 16c @ag,5 p2 @38,4 p1 @33,5 s3 @3j,4 s4 @3e,5 s4 @2h,4 s3 @2h,5 p1 @2s,4 p2 @4m,5 qv @js,5 qv @ja,5 r3 @ax,4 r4 @ax,5 13s @b8,4 13t @kk,5 15k @be,5 a9 0 b 4 0 ab 0 @f9,4 gd @b,4 ge 0 @a0,4 13j @li,5 qx @62,5 qz @a6,4 r0 @4u,5 15l @ct,5 e4 @4u,4 e3 @iu,5 h1 @55,4 h2 @j5,7 e 5 0 s1 1 e @13,4 @fa,5 r0 @82,4 qz @7x,5 s1 @8d,4 s2 @88,5 h2 @7b,4 h1 @7b,5 e3 @7m,4 e4 @7m,5 e7 @k2,4 e8 @k2,5 p5 @kd,4 p6 @kd,5 11p @ko,4 11q @iz,5 150 @ku,5 a6 0 9 3 0 a7 0 9 3 1 0 11g @jm,5 g4 0 d 5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block372.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block372.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block372

namespace DiskCovering.N24.B16.FanRoutes.Block373
open RoutedFans CompactData
def data : Payload := ⟨151, "f 2 0 s5 0 a 4 0 s6 0 a 4 2 0 uz 1 b 4 0 v0 1 b 4 1 0 151 0 8 3 2 0 a5 0 b 4 0 a4 0 b 4 2 0 h3 @b,4 h4 @b,5 g9 1 d 5 0 ga 1 d 5 1 0 152 1 2 0 2 0 ga 0 d 5 0 g9 0 d 5 2 0 gz @b,4 h0 @b,5 h0 1 e 5 0 gz 1 e 5 1 0 151 @13,5 v0 0 f 6 0 uz 0 f 6 2 0 s6 1 0 6 0 s5 1 0 6 2 0 h4 @b,4 h3 @b,5 a4 @m,4 a5 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block373.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block373.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block373

namespace DiskCovering.N24.B16.FanRoutes.Block376
open RoutedFans CompactData
def data : Payload := ⟨13, "2 1 0 qv 0 3 1 1 0 qv 1 6 2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block376.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block376.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block376

namespace DiskCovering.N24.B16.FanRoutes.Block377
open RoutedFans CompactData
def data : Payload := ⟨467, "1k 2 0 a6 0 3 1 0 a7 0 3 1 2 0 e7 @b,4 e8 @b,5 p5 @m,4 p6 @m,5 11p @x,4 11q 0 3 1 1 0 150 @13,5 a9 @1e,4 ab @1e,5 gd @1p,4 ge @1p,5 r3 @20,4 r4 @20,5 13s @2b,4 13t @1e,5 15k @1k,5 e1 @1q,5 11h 1 d 5 2 0 e5 @34,4 e6 @34,5 gb @34,4 gc @3f,5 v3 @34,4 v4 @3f,5 13o 1 4 1 0 13p 1 4 1 1 0 16b @3a,5 g4 @3g,5 11g 0 f 6 1 0 qw @3s,5 13k 1 b 4 2 0 p3 @49,4 p4 @4k,5 r1 @43,4 r2 @4e,5 v1 @43,4 v2 @4e,5 11l @22,4 11m @22,5 16d 0 a 4 3 0 ov 0 4 1 0 ow @5,4 oo 0 @2o,4 qx @5y,5 13j @2i,5 11g @30,7 8 3 @i,4 @58,4 qx @c,5 13l @3u,5 13l @o,5 13k @5q,5 qw 1 b 4 1 0 11h @5w,5 e1 @5w,5 11n @70,4 11o @7b,5 13q @70,4 13r @7b,5 13r @5l,4 13q 1 4 1 2 0 11o @5w,4 11n 1 4 1 3 0 119 @67,4 11f @6c,4 11e @6c,5 166 1 0 6 3 0 11e @4a,4 11f @4f,4 119 @4a,5 13l @6y,5 13l 1 0 6 @6m,4 @7g,4 qw 0 d 5 1 0 13j @7s,5 qx @o,5 11h @84,5 e1 0 @3y,4 11g @8g,5 g4 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block377.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block377.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block377

namespace DiskCovering.N24.B16.FanRoutes.Block379
open RoutedFans CompactData
def data : Payload := ⟨1023, "2u 2 0 h3 0 5 2 0 h4 0 5 2 2 0 s5 @b,4 s6 @b,5 uz 1 6 2 0 v0 1 6 2 1 0 151 0 3 1 2 0 a5 0 6 2 0 a4 0 6 2 2 0 h1 @1e,4 h2 @1e,5 s2 @13,4 s1 1 @m,4 qz @1e,4 r0 @1e,5 15l @1e,5 e4 @1e,4 e3 @1e,5 s3 @2s,4 s4 @2s,5 s4 @2h,4 s3 @1e,5 p1 @2s,4 p2 @2s,5 16c 1 9 3 2 0 p2 @2s,4 p1 0 @39,4 qx @3f,5 13j 1 b 4 2 0 v2 @3w,4 v1 @2t,5 r2 @47,4 r1 @34,5 p4 @4i,4 p3 1 6 2 3 0 oo @4t,4 ow @3v,4 ov @4y,5 16d 1 @4t,4 11m @4y,4 11l @26,5 qw @5l,5 13k 0 f 6 2 0 h0 1 8 3 0 gz 1 8 3 2 0 g9 @b,4 ga 1 8 3 1 0 152 1 d 5 2 0 ga 0 8 3 0 g9 0 @s,4 gz @b,4 h0 @b,5 h2 @1e,4 h1 @1e,5 e3 @1p,4 e4 @1e,5 15l @4c,5 r0 @1e,4 qz @1e,5 s1 @1p,4 s2 0 @26,4 g4 @2c,5 11g @2c,5 gc @34,4 gb @34,5 e6 @3f,4 e5 @34,5 16b @6p,5 13p @34,4 13o @34,5 v4 1 9 3 0 v3 1 9 3 1 0 e1 @42,5 11h @4u,5 a4 1 a 4 0 a5 1 a 4 1 0 151 @4j,5 v0 0 a 4 0 uz 0 a 4 2 0 s6 1 b 4 0 s5 @83,5 h4 @b,4 h3 @8e,5 ab @1e,4 a9 @1e,5 15k @8v,5 13t @13,4 13s @96,5 r4 @1e,4 r3 @9h,5 ge @1p,4 gd 1 b 4 1 0 150 @70,5 11q 1 d 5 0 11p @7b,5 p6 @b,4 p5 @7m,5 e8 @m,4 e7 @7x,5 a7 @x,4 a6 @88,5 15f @8e,4 1 @67,5 164 @3p,4 165 @f7,5 16u @5f,4 16v @fi,5 16v 1 0 6 0 16u @4m,5 165 @b,4 164 @9g,4 2 @bb,5 15f 0 @c3,4 14u @x,4 14v @12,4 14u 0 4 1 1 0 166 1 b 4 3 0 11e 0 f 6 0 11f @5,4 119 @bw,5 11n @g,4 11o @c7,5 13q @r,4 13r @ci,5 13r @2l,4 13q @dg,5 11o @2w,4 11n 1 0 6 3 0 119 @37,4 11f @3c,4 11e @e7,5 11l @5s,4 11m 1 d 5 1 0 16d 0 3 1 3 0 ov 0 d 5 0 ow @5,4 oo 0 @bd,4 p3 @g,4 p4 @b,5 r1 @r,4 r2 @m,5 v1 @12,4 v2 0 @1j,5 @id,5 11m @44,4 11l @fv,5 v2 @5y,4 v1 @gt,5 r2 @5y,4 r1 @h4,5 p4 @5n,4 p3 @3o,5 oo @5t,4 ow @4f,4 ov @hv,5 v3 @bx,4 v4 @bx,5 13o @bx,4 13p @a8,5 16b @ce,5 e5 0 b 4 0 e6 0 @kh,4 gb @b,4 gc 0 @b0,4 13l @b6,5 13l @iy,5 p1 @b6,4 p2 @5e,5 16c @k2,5 p2 @5e,4 p1 @59,5 s3 @5p,4 s4 @5k,5 s4 1 e 5 0 s3 1 e 5 @gm,4 @l0,4 13p @92,4 13o @kt,5 v4 @80,4 v3 @ag,5 gc @80,4 gb @8m,5 e6 @86,4 e5 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block379.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block379.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block379

namespace DiskCovering.N24.B16.FanRoutes.Block380
open RoutedFans CompactData
def data : Payload := ⟨347, "15 1 0 qv 0 8 3 1 0 qv 1 b 4 2 0 gd 0 8 3 0 ge 0 8 3 2 0 r3 @b,4 r4 @b,5 13s @m,4 13t @13,5 15k @s,5 a9 0 9 3 0 ab 0 9 3 1 0 qw @1q,5 13k 1 0 6 1 0 13j @22,5 qx 0 d 5 1 0 13k @2e,5 qw 1 0 6 2 0 s2 1 b 4 0 s1 @2p,5 qz @b,4 r0 1 b 4 1 0 15l @2v,5 e4 0 b 4 0 e3 0 @3h,4 h1 @b,4 h2 0 @s,4 qx @y,5 13j @1q,5 e3 1 d 5 0 e4 1 @2d,4 15l @27,5 r0 0 d 5 0 qz 0 d 5 2 0 s1 @b,4 s2 @b,5 h2 1 e 5 0 h1 1 e 5 1 0 15k @3a,5 13t 1 0 6 0 13s @3l,5 r4 @b,4 r3 @3w,5 ge @m,4 gd @47,5 ab @x,4 a9 @56,5 qv @50,5 qv @4u,5 a6 @4z,4 a7 0 6 2 2 0 e7 @3k,4 e8 @b,5 p5 @3e,4 p6 @m,5 11p @2m,4 11q 0 6 2 1 0 150 @6,5 e1 @c,5 11h @78,5 11g @o,5 g4 0 b 4"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block380.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block380.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block380

namespace DiskCovering.N24.B16.FanRoutes.Block381
open RoutedFans CompactData
def data : Payload := ⟨225, "o 1 0 11h 0 6 2 1 0 e1 1 0 6 2 0 h3 0 8 3 0 h4 0 8 3 2 0 s5 @b,4 s6 @b,5 uz 1 9 3 0 v0 1 9 3 1 0 151 0 6 2 2 0 a5 0 9 3 0 a4 0 9 3 2 0 h0 1 b 4 0 gz 1 b 4 2 0 g9 @b,4 ga 1 b 4 1 0 152 @26,5 ga 0 b 4 0 g9 0 @s,4 gz @b,4 h0 0 @s,4 g4 @y,5 11g @34,5 a4 1 d 5 0 a5 1 d 5 1 0 151 @3l,5 v0 0 d 5 0 uz 0 d 5 2 0 s6 1 e 5 0 s5 1 e 5 2 0 h4 @b,4 h3 1 e 5 1 0 150 @4o,5 11q 1 0 6 0 11p @4z,5 p6 @b,4 p5 @5a,5 e8 @m,4 e7 @5l,5 a7 @x,4 a6 1 0 6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block381.rows routes=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block381.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.B16.FanRoutes.Block381

namespace DiskCovering.N24.B16.FanRoutes.Empty001
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block001.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block001.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty001

namespace DiskCovering.N24.B16.FanRoutes.Empty005
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block005.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block005.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty005

namespace DiskCovering.N24.B16.FanRoutes.Empty007
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block007.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block007.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty007

namespace DiskCovering.N24.B16.FanRoutes.Empty008
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block008.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block008.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty008

namespace DiskCovering.N24.B16.FanRoutes.Empty009
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block009.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block009.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty009

namespace DiskCovering.N24.B16.FanRoutes.Empty010
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block010.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block010.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty010

namespace DiskCovering.N24.B16.FanRoutes.Empty011
open RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block011.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block011.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty011

namespace DiskCovering.N24.B16.FanRoutes.Directory00
open ProfileDirectory
def rows := Profiles.Block000.rows ++
  Profiles.Block001.rows ++
  Profiles.Block002.rows ++
  Profiles.Block003.rows ++
  Profiles.Block004.rows ++
  Profiles.Block005.rows ++
  Profiles.Block006.rows ++
  Profiles.Block007.rows ++
  Profiles.Block008.rows ++
  Profiles.Block009.rows ++
  Profiles.Block010.rows ++
  Profiles.Block011.rows
theorem facts : familyFacts Profiles.Family00.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block000.accepted Block000.covers)
  apply appendFacts (localFacts Profiles.Block001.accepted Empty001.covers)
  apply appendFacts (localFacts Profiles.Block002.accepted Block002.covers)
  apply appendFacts (localFacts Profiles.Block003.accepted Block003.covers)
  apply appendFacts (localFacts Profiles.Block004.accepted Block004.covers)
  apply appendFacts (localFacts Profiles.Block005.accepted Empty005.covers)
  apply appendFacts (localFacts Profiles.Block006.accepted Block006.covers)
  apply appendFacts (localFacts Profiles.Block007.accepted Empty007.covers)
  apply appendFacts (localFacts Profiles.Block008.accepted Empty008.covers)
  apply appendFacts (localFacts Profiles.Block009.accepted Empty009.covers)
  apply appendFacts (localFacts Profiles.Block010.accepted Empty010.covers)
  exact localFacts Profiles.Block011.accepted Empty011.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family00.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family00.source.ears = 16) (sy : y.sum = Profiles.Family00.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family00.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory00

namespace DiskCovering.N24.B16.FanRoutes.Empty012
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block012.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block012.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty012

namespace DiskCovering.N24.B16.FanRoutes.Empty013
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block013.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block013.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty013

namespace DiskCovering.N24.B16.FanRoutes.Empty014
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block014.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block014.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty014

namespace DiskCovering.N24.B16.FanRoutes.Empty015
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block015.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block015.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty015

namespace DiskCovering.N24.B16.FanRoutes.Empty016
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block016.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block016.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty016

namespace DiskCovering.N24.B16.FanRoutes.Empty017
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block017.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block017.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty017

namespace DiskCovering.N24.B16.FanRoutes.Empty018
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block018.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block018.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty018

namespace DiskCovering.N24.B16.FanRoutes.Empty019
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block019.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block019.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty019

namespace DiskCovering.N24.B16.FanRoutes.Empty020
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block020.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block020.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty020

namespace DiskCovering.N24.B16.FanRoutes.Empty021
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block021.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block021.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty021

namespace DiskCovering.N24.B16.FanRoutes.Empty022
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block022.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block022.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty022

namespace DiskCovering.N24.B16.FanRoutes.Empty023
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block023.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block023.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty023

namespace DiskCovering.N24.B16.FanRoutes.Empty024
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block024.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block024.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty024

namespace DiskCovering.N24.B16.FanRoutes.Empty025
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block025.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block025.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty025

namespace DiskCovering.N24.B16.FanRoutes.Empty026
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block026.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block026.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty026

namespace DiskCovering.N24.B16.FanRoutes.Empty027
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block027.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block027.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty027

namespace DiskCovering.N24.B16.FanRoutes.Empty028
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block028.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block028.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty028

namespace DiskCovering.N24.B16.FanRoutes.Empty029
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block029.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block029.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty029

namespace DiskCovering.N24.B16.FanRoutes.Empty030
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block030.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block030.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty030

namespace DiskCovering.N24.B16.FanRoutes.Empty031
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block031.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block031.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty031

namespace DiskCovering.N24.B16.FanRoutes.Empty032
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block032.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block032.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty032

namespace DiskCovering.N24.B16.FanRoutes.Empty033
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block033.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block033.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty033

namespace DiskCovering.N24.B16.FanRoutes.Empty034
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block034.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block034.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty034

namespace DiskCovering.N24.B16.FanRoutes.Empty035
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block035.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block035.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty035

namespace DiskCovering.N24.B16.FanRoutes.Empty036
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block036.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block036.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty036

namespace DiskCovering.N24.B16.FanRoutes.Empty037
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block037.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block037.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty037

namespace DiskCovering.N24.B16.FanRoutes.Empty038
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block038.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block038.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty038

namespace DiskCovering.N24.B16.FanRoutes.Empty039
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block039.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block039.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty039

namespace DiskCovering.N24.B16.FanRoutes.Empty040
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block040.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block040.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty040

namespace DiskCovering.N24.B16.FanRoutes.Empty041
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block041.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block041.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty041

namespace DiskCovering.N24.B16.FanRoutes.Empty042
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block042.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block042.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty042

namespace DiskCovering.N24.B16.FanRoutes.Empty043
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block043.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block043.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty043

namespace DiskCovering.N24.B16.FanRoutes.Empty044
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block044.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block044.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty044

namespace DiskCovering.N24.B16.FanRoutes.Empty045
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block045.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block045.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty045

namespace DiskCovering.N24.B16.FanRoutes.Empty046
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block046.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block046.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty046

namespace DiskCovering.N24.B16.FanRoutes.Empty047
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block047.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block047.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty047

namespace DiskCovering.N24.B16.FanRoutes.Empty048
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block048.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block048.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty048

namespace DiskCovering.N24.B16.FanRoutes.Empty049
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block049.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block049.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty049

namespace DiskCovering.N24.B16.FanRoutes.Empty050
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block050.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block050.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty050

namespace DiskCovering.N24.B16.FanRoutes.Empty051
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block051.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block051.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty051

namespace DiskCovering.N24.B16.FanRoutes.Empty052
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block052.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block052.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty052

namespace DiskCovering.N24.B16.FanRoutes.Empty053
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block053.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block053.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty053

namespace DiskCovering.N24.B16.FanRoutes.Empty054
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block054.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block054.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty054

namespace DiskCovering.N24.B16.FanRoutes.Empty055
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block055.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block055.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty055

namespace DiskCovering.N24.B16.FanRoutes.Empty056
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block056.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block056.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty056

namespace DiskCovering.N24.B16.FanRoutes.Empty057
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block057.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block057.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty057

namespace DiskCovering.N24.B16.FanRoutes.Empty058
open RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block058.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block058.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty058

namespace DiskCovering.N24.B16.FanRoutes.Directory01
open ProfileDirectory
def rows := Profiles.Block012.rows ++
  Profiles.Block013.rows ++
  Profiles.Block014.rows ++
  Profiles.Block015.rows ++
  Profiles.Block016.rows ++
  Profiles.Block017.rows ++
  Profiles.Block018.rows ++
  Profiles.Block019.rows ++
  Profiles.Block020.rows ++
  Profiles.Block021.rows ++
  Profiles.Block022.rows ++
  Profiles.Block023.rows ++
  Profiles.Block024.rows ++
  Profiles.Block025.rows ++
  Profiles.Block026.rows ++
  Profiles.Block027.rows ++
  Profiles.Block028.rows ++
  Profiles.Block029.rows ++
  Profiles.Block030.rows ++
  Profiles.Block031.rows ++
  Profiles.Block032.rows ++
  Profiles.Block033.rows ++
  Profiles.Block034.rows ++
  Profiles.Block035.rows ++
  Profiles.Block036.rows ++
  Profiles.Block037.rows ++
  Profiles.Block038.rows ++
  Profiles.Block039.rows ++
  Profiles.Block040.rows ++
  Profiles.Block041.rows ++
  Profiles.Block042.rows ++
  Profiles.Block043.rows ++
  Profiles.Block044.rows ++
  Profiles.Block045.rows ++
  Profiles.Block046.rows ++
  Profiles.Block047.rows ++
  Profiles.Block048.rows ++
  Profiles.Block049.rows ++
  Profiles.Block050.rows ++
  Profiles.Block051.rows ++
  Profiles.Block052.rows ++
  Profiles.Block053.rows ++
  Profiles.Block054.rows ++
  Profiles.Block055.rows ++
  Profiles.Block056.rows ++
  Profiles.Block057.rows ++
  Profiles.Block058.rows
theorem facts : familyFacts Profiles.Family01.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block012.accepted Empty012.covers)
  apply appendFacts (localFacts Profiles.Block013.accepted Empty013.covers)
  apply appendFacts (localFacts Profiles.Block014.accepted Empty014.covers)
  apply appendFacts (localFacts Profiles.Block015.accepted Empty015.covers)
  apply appendFacts (localFacts Profiles.Block016.accepted Empty016.covers)
  apply appendFacts (localFacts Profiles.Block017.accepted Empty017.covers)
  apply appendFacts (localFacts Profiles.Block018.accepted Empty018.covers)
  apply appendFacts (localFacts Profiles.Block019.accepted Empty019.covers)
  apply appendFacts (localFacts Profiles.Block020.accepted Empty020.covers)
  apply appendFacts (localFacts Profiles.Block021.accepted Empty021.covers)
  apply appendFacts (localFacts Profiles.Block022.accepted Empty022.covers)
  apply appendFacts (localFacts Profiles.Block023.accepted Empty023.covers)
  apply appendFacts (localFacts Profiles.Block024.accepted Empty024.covers)
  apply appendFacts (localFacts Profiles.Block025.accepted Empty025.covers)
  apply appendFacts (localFacts Profiles.Block026.accepted Empty026.covers)
  apply appendFacts (localFacts Profiles.Block027.accepted Empty027.covers)
  apply appendFacts (localFacts Profiles.Block028.accepted Empty028.covers)
  apply appendFacts (localFacts Profiles.Block029.accepted Empty029.covers)
  apply appendFacts (localFacts Profiles.Block030.accepted Empty030.covers)
  apply appendFacts (localFacts Profiles.Block031.accepted Empty031.covers)
  apply appendFacts (localFacts Profiles.Block032.accepted Empty032.covers)
  apply appendFacts (localFacts Profiles.Block033.accepted Empty033.covers)
  apply appendFacts (localFacts Profiles.Block034.accepted Empty034.covers)
  apply appendFacts (localFacts Profiles.Block035.accepted Empty035.covers)
  apply appendFacts (localFacts Profiles.Block036.accepted Empty036.covers)
  apply appendFacts (localFacts Profiles.Block037.accepted Empty037.covers)
  apply appendFacts (localFacts Profiles.Block038.accepted Empty038.covers)
  apply appendFacts (localFacts Profiles.Block039.accepted Empty039.covers)
  apply appendFacts (localFacts Profiles.Block040.accepted Empty040.covers)
  apply appendFacts (localFacts Profiles.Block041.accepted Empty041.covers)
  apply appendFacts (localFacts Profiles.Block042.accepted Empty042.covers)
  apply appendFacts (localFacts Profiles.Block043.accepted Empty043.covers)
  apply appendFacts (localFacts Profiles.Block044.accepted Empty044.covers)
  apply appendFacts (localFacts Profiles.Block045.accepted Empty045.covers)
  apply appendFacts (localFacts Profiles.Block046.accepted Empty046.covers)
  apply appendFacts (localFacts Profiles.Block047.accepted Empty047.covers)
  apply appendFacts (localFacts Profiles.Block048.accepted Empty048.covers)
  apply appendFacts (localFacts Profiles.Block049.accepted Empty049.covers)
  apply appendFacts (localFacts Profiles.Block050.accepted Empty050.covers)
  apply appendFacts (localFacts Profiles.Block051.accepted Empty051.covers)
  apply appendFacts (localFacts Profiles.Block052.accepted Empty052.covers)
  apply appendFacts (localFacts Profiles.Block053.accepted Empty053.covers)
  apply appendFacts (localFacts Profiles.Block054.accepted Empty054.covers)
  apply appendFacts (localFacts Profiles.Block055.accepted Empty055.covers)
  apply appendFacts (localFacts Profiles.Block056.accepted Empty056.covers)
  apply appendFacts (localFacts Profiles.Block057.accepted Empty057.covers)
  exact localFacts Profiles.Block058.accepted Empty058.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family01.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family01.source.ears = 16) (sy : y.sum = Profiles.Family01.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family01.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory01

namespace DiskCovering.N24.B16.FanRoutes.Empty066
open RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block066.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block066.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty066

namespace DiskCovering.N24.B16.FanRoutes.Empty067
open RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block067.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block067.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty067

namespace DiskCovering.N24.B16.FanRoutes.Empty068
open RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block068.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block068.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty068

namespace DiskCovering.N24.B16.FanRoutes.Empty069
open RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block069.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block069.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty069

namespace DiskCovering.N24.B16.FanRoutes.Empty070
open RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block070.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block070.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty070

namespace DiskCovering.N24.B16.FanRoutes.Directory02
open ProfileDirectory
def rows := Profiles.Block059.rows ++
  Profiles.Block060.rows ++
  Profiles.Block061.rows ++
  Profiles.Block062.rows ++
  Profiles.Block063.rows ++
  Profiles.Block064.rows ++
  Profiles.Block065.rows ++
  Profiles.Block066.rows ++
  Profiles.Block067.rows ++
  Profiles.Block068.rows ++
  Profiles.Block069.rows ++
  Profiles.Block070.rows
theorem facts : familyFacts Profiles.Family02.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block059.accepted Block059.covers)
  apply appendFacts (localFacts Profiles.Block060.accepted Block060.covers)
  apply appendFacts (localFacts Profiles.Block061.accepted Block061.covers)
  apply appendFacts (localFacts Profiles.Block062.accepted Block062.covers)
  apply appendFacts (localFacts Profiles.Block063.accepted Block063.covers)
  apply appendFacts (localFacts Profiles.Block064.accepted Block064.covers)
  apply appendFacts (localFacts Profiles.Block065.accepted Block065.covers)
  apply appendFacts (localFacts Profiles.Block066.accepted Empty066.covers)
  apply appendFacts (localFacts Profiles.Block067.accepted Empty067.covers)
  apply appendFacts (localFacts Profiles.Block068.accepted Empty068.covers)
  apply appendFacts (localFacts Profiles.Block069.accepted Empty069.covers)
  exact localFacts Profiles.Block070.accepted Empty070.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family02.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family02.source.ears = 16) (sy : y.sum = Profiles.Family02.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family02.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory02

namespace DiskCovering.N24.B16.FanRoutes.Empty071
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block071.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block071.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty071

namespace DiskCovering.N24.B16.FanRoutes.Empty072
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block072.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block072.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty072

namespace DiskCovering.N24.B16.FanRoutes.Empty073
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block073.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block073.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty073

namespace DiskCovering.N24.B16.FanRoutes.Empty074
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block074.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block074.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty074

namespace DiskCovering.N24.B16.FanRoutes.Empty075
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block075.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block075.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty075

namespace DiskCovering.N24.B16.FanRoutes.Empty076
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block076.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block076.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty076

namespace DiskCovering.N24.B16.FanRoutes.Empty077
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block077.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block077.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty077

namespace DiskCovering.N24.B16.FanRoutes.Empty078
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block078.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block078.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty078

namespace DiskCovering.N24.B16.FanRoutes.Empty079
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block079.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block079.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty079

namespace DiskCovering.N24.B16.FanRoutes.Empty080
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block080.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block080.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty080

namespace DiskCovering.N24.B16.FanRoutes.Empty081
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block081.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block081.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty081

namespace DiskCovering.N24.B16.FanRoutes.Empty082
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block082.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block082.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty082

namespace DiskCovering.N24.B16.FanRoutes.Empty083
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block083.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block083.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty083

namespace DiskCovering.N24.B16.FanRoutes.Empty084
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block084.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block084.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty084

namespace DiskCovering.N24.B16.FanRoutes.Empty085
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block085.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block085.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty085

namespace DiskCovering.N24.B16.FanRoutes.Empty086
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block086.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block086.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty086

namespace DiskCovering.N24.B16.FanRoutes.Empty087
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block087.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block087.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty087

namespace DiskCovering.N24.B16.FanRoutes.Empty088
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block088.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block088.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty088

namespace DiskCovering.N24.B16.FanRoutes.Empty089
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block089.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block089.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty089

namespace DiskCovering.N24.B16.FanRoutes.Empty090
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block090.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block090.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty090

namespace DiskCovering.N24.B16.FanRoutes.Empty091
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block091.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block091.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty091

namespace DiskCovering.N24.B16.FanRoutes.Empty092
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block092.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block092.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty092

namespace DiskCovering.N24.B16.FanRoutes.Empty093
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block093.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block093.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty093

namespace DiskCovering.N24.B16.FanRoutes.Empty094
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block094.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block094.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty094

namespace DiskCovering.N24.B16.FanRoutes.Empty095
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block095.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block095.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty095

namespace DiskCovering.N24.B16.FanRoutes.Empty096
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block096.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block096.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty096

namespace DiskCovering.N24.B16.FanRoutes.Empty097
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block097.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block097.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty097

namespace DiskCovering.N24.B16.FanRoutes.Empty098
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block098.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block098.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty098

namespace DiskCovering.N24.B16.FanRoutes.Empty099
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block099.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block099.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty099

namespace DiskCovering.N24.B16.FanRoutes.Empty100
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block100.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block100.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty100

namespace DiskCovering.N24.B16.FanRoutes.Empty101
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block101.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block101.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty101

namespace DiskCovering.N24.B16.FanRoutes.Empty102
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block102.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block102.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty102

namespace DiskCovering.N24.B16.FanRoutes.Empty103
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block103.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block103.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty103

namespace DiskCovering.N24.B16.FanRoutes.Empty104
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block104.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block104.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty104

namespace DiskCovering.N24.B16.FanRoutes.Empty105
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block105.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block105.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty105

namespace DiskCovering.N24.B16.FanRoutes.Empty106
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block106.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block106.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty106

namespace DiskCovering.N24.B16.FanRoutes.Empty107
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block107.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block107.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty107

namespace DiskCovering.N24.B16.FanRoutes.Empty108
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block108.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block108.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty108

namespace DiskCovering.N24.B16.FanRoutes.Empty109
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block109.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block109.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty109

namespace DiskCovering.N24.B16.FanRoutes.Empty110
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block110.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block110.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty110

namespace DiskCovering.N24.B16.FanRoutes.Empty111
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block111.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block111.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty111

namespace DiskCovering.N24.B16.FanRoutes.Empty112
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block112.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block112.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty112

namespace DiskCovering.N24.B16.FanRoutes.Empty113
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block113.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block113.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty113

namespace DiskCovering.N24.B16.FanRoutes.Empty114
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block114.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block114.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty114

namespace DiskCovering.N24.B16.FanRoutes.Empty115
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block115.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block115.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty115

namespace DiskCovering.N24.B16.FanRoutes.Empty116
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block116.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block116.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty116

namespace DiskCovering.N24.B16.FanRoutes.Empty117
open RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block117.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block117.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty117

namespace DiskCovering.N24.B16.FanRoutes.Directory03
open ProfileDirectory
def rows := Profiles.Block071.rows ++
  Profiles.Block072.rows ++
  Profiles.Block073.rows ++
  Profiles.Block074.rows ++
  Profiles.Block075.rows ++
  Profiles.Block076.rows ++
  Profiles.Block077.rows ++
  Profiles.Block078.rows ++
  Profiles.Block079.rows ++
  Profiles.Block080.rows ++
  Profiles.Block081.rows ++
  Profiles.Block082.rows ++
  Profiles.Block083.rows ++
  Profiles.Block084.rows ++
  Profiles.Block085.rows ++
  Profiles.Block086.rows ++
  Profiles.Block087.rows ++
  Profiles.Block088.rows ++
  Profiles.Block089.rows ++
  Profiles.Block090.rows ++
  Profiles.Block091.rows ++
  Profiles.Block092.rows ++
  Profiles.Block093.rows ++
  Profiles.Block094.rows ++
  Profiles.Block095.rows ++
  Profiles.Block096.rows ++
  Profiles.Block097.rows ++
  Profiles.Block098.rows ++
  Profiles.Block099.rows ++
  Profiles.Block100.rows ++
  Profiles.Block101.rows ++
  Profiles.Block102.rows ++
  Profiles.Block103.rows ++
  Profiles.Block104.rows ++
  Profiles.Block105.rows ++
  Profiles.Block106.rows ++
  Profiles.Block107.rows ++
  Profiles.Block108.rows ++
  Profiles.Block109.rows ++
  Profiles.Block110.rows ++
  Profiles.Block111.rows ++
  Profiles.Block112.rows ++
  Profiles.Block113.rows ++
  Profiles.Block114.rows ++
  Profiles.Block115.rows ++
  Profiles.Block116.rows ++
  Profiles.Block117.rows
theorem facts : familyFacts Profiles.Family03.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block071.accepted Empty071.covers)
  apply appendFacts (localFacts Profiles.Block072.accepted Empty072.covers)
  apply appendFacts (localFacts Profiles.Block073.accepted Empty073.covers)
  apply appendFacts (localFacts Profiles.Block074.accepted Empty074.covers)
  apply appendFacts (localFacts Profiles.Block075.accepted Empty075.covers)
  apply appendFacts (localFacts Profiles.Block076.accepted Empty076.covers)
  apply appendFacts (localFacts Profiles.Block077.accepted Empty077.covers)
  apply appendFacts (localFacts Profiles.Block078.accepted Empty078.covers)
  apply appendFacts (localFacts Profiles.Block079.accepted Empty079.covers)
  apply appendFacts (localFacts Profiles.Block080.accepted Empty080.covers)
  apply appendFacts (localFacts Profiles.Block081.accepted Empty081.covers)
  apply appendFacts (localFacts Profiles.Block082.accepted Empty082.covers)
  apply appendFacts (localFacts Profiles.Block083.accepted Empty083.covers)
  apply appendFacts (localFacts Profiles.Block084.accepted Empty084.covers)
  apply appendFacts (localFacts Profiles.Block085.accepted Empty085.covers)
  apply appendFacts (localFacts Profiles.Block086.accepted Empty086.covers)
  apply appendFacts (localFacts Profiles.Block087.accepted Empty087.covers)
  apply appendFacts (localFacts Profiles.Block088.accepted Empty088.covers)
  apply appendFacts (localFacts Profiles.Block089.accepted Empty089.covers)
  apply appendFacts (localFacts Profiles.Block090.accepted Empty090.covers)
  apply appendFacts (localFacts Profiles.Block091.accepted Empty091.covers)
  apply appendFacts (localFacts Profiles.Block092.accepted Empty092.covers)
  apply appendFacts (localFacts Profiles.Block093.accepted Empty093.covers)
  apply appendFacts (localFacts Profiles.Block094.accepted Empty094.covers)
  apply appendFacts (localFacts Profiles.Block095.accepted Empty095.covers)
  apply appendFacts (localFacts Profiles.Block096.accepted Empty096.covers)
  apply appendFacts (localFacts Profiles.Block097.accepted Empty097.covers)
  apply appendFacts (localFacts Profiles.Block098.accepted Empty098.covers)
  apply appendFacts (localFacts Profiles.Block099.accepted Empty099.covers)
  apply appendFacts (localFacts Profiles.Block100.accepted Empty100.covers)
  apply appendFacts (localFacts Profiles.Block101.accepted Empty101.covers)
  apply appendFacts (localFacts Profiles.Block102.accepted Empty102.covers)
  apply appendFacts (localFacts Profiles.Block103.accepted Empty103.covers)
  apply appendFacts (localFacts Profiles.Block104.accepted Empty104.covers)
  apply appendFacts (localFacts Profiles.Block105.accepted Empty105.covers)
  apply appendFacts (localFacts Profiles.Block106.accepted Empty106.covers)
  apply appendFacts (localFacts Profiles.Block107.accepted Empty107.covers)
  apply appendFacts (localFacts Profiles.Block108.accepted Empty108.covers)
  apply appendFacts (localFacts Profiles.Block109.accepted Empty109.covers)
  apply appendFacts (localFacts Profiles.Block110.accepted Empty110.covers)
  apply appendFacts (localFacts Profiles.Block111.accepted Empty111.covers)
  apply appendFacts (localFacts Profiles.Block112.accepted Empty112.covers)
  apply appendFacts (localFacts Profiles.Block113.accepted Empty113.covers)
  apply appendFacts (localFacts Profiles.Block114.accepted Empty114.covers)
  apply appendFacts (localFacts Profiles.Block115.accepted Empty115.covers)
  apply appendFacts (localFacts Profiles.Block116.accepted Empty116.covers)
  exact localFacts Profiles.Block117.accepted Empty117.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family03.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family03.source.ears = 16) (sy : y.sum = Profiles.Family03.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family03.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory03

namespace DiskCovering.N24.B16.FanRoutes.Empty118
open RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block118.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block118.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty118

namespace DiskCovering.N24.B16.FanRoutes.Empty127
open RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block127.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block127.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty127

namespace DiskCovering.N24.B16.FanRoutes.Empty128
open RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block128.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block128.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty128

namespace DiskCovering.N24.B16.FanRoutes.Empty129
open RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block129.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block129.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty129

namespace DiskCovering.N24.B16.FanRoutes.Directory04
open ProfileDirectory
def rows := Profiles.Block118.rows ++
  Profiles.Block119.rows ++
  Profiles.Block120.rows ++
  Profiles.Block121.rows ++
  Profiles.Block122.rows ++
  Profiles.Block123.rows ++
  Profiles.Block124.rows ++
  Profiles.Block125.rows ++
  Profiles.Block126.rows ++
  Profiles.Block127.rows ++
  Profiles.Block128.rows ++
  Profiles.Block129.rows
theorem facts : familyFacts Profiles.Family04.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block118.accepted Empty118.covers)
  apply appendFacts (localFacts Profiles.Block119.accepted Block119.covers)
  apply appendFacts (localFacts Profiles.Block120.accepted Block120.covers)
  apply appendFacts (localFacts Profiles.Block121.accepted Block121.covers)
  apply appendFacts (localFacts Profiles.Block122.accepted Block122.covers)
  apply appendFacts (localFacts Profiles.Block123.accepted Block123.covers)
  apply appendFacts (localFacts Profiles.Block124.accepted Block124.covers)
  apply appendFacts (localFacts Profiles.Block125.accepted Block125.covers)
  apply appendFacts (localFacts Profiles.Block126.accepted Block126.covers)
  apply appendFacts (localFacts Profiles.Block127.accepted Empty127.covers)
  apply appendFacts (localFacts Profiles.Block128.accepted Empty128.covers)
  exact localFacts Profiles.Block129.accepted Empty129.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family04.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family04.source.ears = 16) (sy : y.sum = Profiles.Family04.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family04.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory04

namespace DiskCovering.N24.B16.FanRoutes.Empty130
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block130.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block130.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty130

namespace DiskCovering.N24.B16.FanRoutes.Empty131
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block131.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block131.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty131

namespace DiskCovering.N24.B16.FanRoutes.Empty132
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block132.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block132.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty132

namespace DiskCovering.N24.B16.FanRoutes.Empty133
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block133.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block133.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty133

namespace DiskCovering.N24.B16.FanRoutes.Empty134
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block134.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block134.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty134

namespace DiskCovering.N24.B16.FanRoutes.Empty135
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block135.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block135.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty135

namespace DiskCovering.N24.B16.FanRoutes.Empty136
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block136.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block136.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty136

namespace DiskCovering.N24.B16.FanRoutes.Empty137
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block137.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block137.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty137

namespace DiskCovering.N24.B16.FanRoutes.Empty138
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block138.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block138.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty138

namespace DiskCovering.N24.B16.FanRoutes.Empty139
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block139.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block139.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty139

namespace DiskCovering.N24.B16.FanRoutes.Empty140
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block140.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block140.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty140

namespace DiskCovering.N24.B16.FanRoutes.Empty141
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block141.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block141.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty141

namespace DiskCovering.N24.B16.FanRoutes.Empty142
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block142.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block142.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty142

namespace DiskCovering.N24.B16.FanRoutes.Empty143
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block143.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block143.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty143

namespace DiskCovering.N24.B16.FanRoutes.Empty144
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block144.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block144.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty144

namespace DiskCovering.N24.B16.FanRoutes.Empty145
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block145.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block145.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty145

namespace DiskCovering.N24.B16.FanRoutes.Empty146
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block146.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block146.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty146

namespace DiskCovering.N24.B16.FanRoutes.Empty147
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block147.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block147.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty147

namespace DiskCovering.N24.B16.FanRoutes.Empty148
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block148.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block148.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty148

namespace DiskCovering.N24.B16.FanRoutes.Empty149
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block149.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block149.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty149

namespace DiskCovering.N24.B16.FanRoutes.Empty150
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block150.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block150.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty150

namespace DiskCovering.N24.B16.FanRoutes.Empty151
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block151.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block151.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty151

namespace DiskCovering.N24.B16.FanRoutes.Empty152
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block152.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block152.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty152

namespace DiskCovering.N24.B16.FanRoutes.Empty153
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block153.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block153.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty153

namespace DiskCovering.N24.B16.FanRoutes.Empty154
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block154.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block154.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty154

namespace DiskCovering.N24.B16.FanRoutes.Empty155
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block155.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block155.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty155

namespace DiskCovering.N24.B16.FanRoutes.Empty156
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block156.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block156.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty156

namespace DiskCovering.N24.B16.FanRoutes.Empty157
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block157.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block157.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty157

namespace DiskCovering.N24.B16.FanRoutes.Empty158
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block158.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block158.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty158

namespace DiskCovering.N24.B16.FanRoutes.Empty159
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block159.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block159.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty159

namespace DiskCovering.N24.B16.FanRoutes.Empty160
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block160.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block160.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty160

namespace DiskCovering.N24.B16.FanRoutes.Empty161
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block161.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block161.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty161

namespace DiskCovering.N24.B16.FanRoutes.Empty162
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block162.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block162.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty162

namespace DiskCovering.N24.B16.FanRoutes.Empty163
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block163.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block163.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty163

namespace DiskCovering.N24.B16.FanRoutes.Empty164
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block164.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block164.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty164

namespace DiskCovering.N24.B16.FanRoutes.Empty165
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block165.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block165.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty165

namespace DiskCovering.N24.B16.FanRoutes.Empty166
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block166.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block166.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty166

namespace DiskCovering.N24.B16.FanRoutes.Empty167
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block167.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block167.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty167

namespace DiskCovering.N24.B16.FanRoutes.Empty168
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block168.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block168.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty168

namespace DiskCovering.N24.B16.FanRoutes.Empty169
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block169.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block169.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty169

namespace DiskCovering.N24.B16.FanRoutes.Empty170
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block170.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block170.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty170

namespace DiskCovering.N24.B16.FanRoutes.Empty171
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block171.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block171.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty171

namespace DiskCovering.N24.B16.FanRoutes.Empty172
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block172.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block172.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty172

namespace DiskCovering.N24.B16.FanRoutes.Empty173
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block173.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block173.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty173

namespace DiskCovering.N24.B16.FanRoutes.Empty174
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block174.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block174.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty174

namespace DiskCovering.N24.B16.FanRoutes.Empty175
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block175.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block175.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty175

namespace DiskCovering.N24.B16.FanRoutes.Empty176
open RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block176.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block176.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty176

namespace DiskCovering.N24.B16.FanRoutes.Directory05
open ProfileDirectory
def rows := Profiles.Block130.rows ++
  Profiles.Block131.rows ++
  Profiles.Block132.rows ++
  Profiles.Block133.rows ++
  Profiles.Block134.rows ++
  Profiles.Block135.rows ++
  Profiles.Block136.rows ++
  Profiles.Block137.rows ++
  Profiles.Block138.rows ++
  Profiles.Block139.rows ++
  Profiles.Block140.rows ++
  Profiles.Block141.rows ++
  Profiles.Block142.rows ++
  Profiles.Block143.rows ++
  Profiles.Block144.rows ++
  Profiles.Block145.rows ++
  Profiles.Block146.rows ++
  Profiles.Block147.rows ++
  Profiles.Block148.rows ++
  Profiles.Block149.rows ++
  Profiles.Block150.rows ++
  Profiles.Block151.rows ++
  Profiles.Block152.rows ++
  Profiles.Block153.rows ++
  Profiles.Block154.rows ++
  Profiles.Block155.rows ++
  Profiles.Block156.rows ++
  Profiles.Block157.rows ++
  Profiles.Block158.rows ++
  Profiles.Block159.rows ++
  Profiles.Block160.rows ++
  Profiles.Block161.rows ++
  Profiles.Block162.rows ++
  Profiles.Block163.rows ++
  Profiles.Block164.rows ++
  Profiles.Block165.rows ++
  Profiles.Block166.rows ++
  Profiles.Block167.rows ++
  Profiles.Block168.rows ++
  Profiles.Block169.rows ++
  Profiles.Block170.rows ++
  Profiles.Block171.rows ++
  Profiles.Block172.rows ++
  Profiles.Block173.rows ++
  Profiles.Block174.rows ++
  Profiles.Block175.rows ++
  Profiles.Block176.rows
theorem facts : familyFacts Profiles.Family05.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block130.accepted Empty130.covers)
  apply appendFacts (localFacts Profiles.Block131.accepted Empty131.covers)
  apply appendFacts (localFacts Profiles.Block132.accepted Empty132.covers)
  apply appendFacts (localFacts Profiles.Block133.accepted Empty133.covers)
  apply appendFacts (localFacts Profiles.Block134.accepted Empty134.covers)
  apply appendFacts (localFacts Profiles.Block135.accepted Empty135.covers)
  apply appendFacts (localFacts Profiles.Block136.accepted Empty136.covers)
  apply appendFacts (localFacts Profiles.Block137.accepted Empty137.covers)
  apply appendFacts (localFacts Profiles.Block138.accepted Empty138.covers)
  apply appendFacts (localFacts Profiles.Block139.accepted Empty139.covers)
  apply appendFacts (localFacts Profiles.Block140.accepted Empty140.covers)
  apply appendFacts (localFacts Profiles.Block141.accepted Empty141.covers)
  apply appendFacts (localFacts Profiles.Block142.accepted Empty142.covers)
  apply appendFacts (localFacts Profiles.Block143.accepted Empty143.covers)
  apply appendFacts (localFacts Profiles.Block144.accepted Empty144.covers)
  apply appendFacts (localFacts Profiles.Block145.accepted Empty145.covers)
  apply appendFacts (localFacts Profiles.Block146.accepted Empty146.covers)
  apply appendFacts (localFacts Profiles.Block147.accepted Empty147.covers)
  apply appendFacts (localFacts Profiles.Block148.accepted Empty148.covers)
  apply appendFacts (localFacts Profiles.Block149.accepted Empty149.covers)
  apply appendFacts (localFacts Profiles.Block150.accepted Empty150.covers)
  apply appendFacts (localFacts Profiles.Block151.accepted Empty151.covers)
  apply appendFacts (localFacts Profiles.Block152.accepted Empty152.covers)
  apply appendFacts (localFacts Profiles.Block153.accepted Empty153.covers)
  apply appendFacts (localFacts Profiles.Block154.accepted Empty154.covers)
  apply appendFacts (localFacts Profiles.Block155.accepted Empty155.covers)
  apply appendFacts (localFacts Profiles.Block156.accepted Empty156.covers)
  apply appendFacts (localFacts Profiles.Block157.accepted Empty157.covers)
  apply appendFacts (localFacts Profiles.Block158.accepted Empty158.covers)
  apply appendFacts (localFacts Profiles.Block159.accepted Empty159.covers)
  apply appendFacts (localFacts Profiles.Block160.accepted Empty160.covers)
  apply appendFacts (localFacts Profiles.Block161.accepted Empty161.covers)
  apply appendFacts (localFacts Profiles.Block162.accepted Empty162.covers)
  apply appendFacts (localFacts Profiles.Block163.accepted Empty163.covers)
  apply appendFacts (localFacts Profiles.Block164.accepted Empty164.covers)
  apply appendFacts (localFacts Profiles.Block165.accepted Empty165.covers)
  apply appendFacts (localFacts Profiles.Block166.accepted Empty166.covers)
  apply appendFacts (localFacts Profiles.Block167.accepted Empty167.covers)
  apply appendFacts (localFacts Profiles.Block168.accepted Empty168.covers)
  apply appendFacts (localFacts Profiles.Block169.accepted Empty169.covers)
  apply appendFacts (localFacts Profiles.Block170.accepted Empty170.covers)
  apply appendFacts (localFacts Profiles.Block171.accepted Empty171.covers)
  apply appendFacts (localFacts Profiles.Block172.accepted Empty172.covers)
  apply appendFacts (localFacts Profiles.Block173.accepted Empty173.covers)
  apply appendFacts (localFacts Profiles.Block174.accepted Empty174.covers)
  apply appendFacts (localFacts Profiles.Block175.accepted Empty175.covers)
  exact localFacts Profiles.Block176.accepted Empty176.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family05.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family05.source.ears = 16) (sy : y.sum = Profiles.Family05.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family05.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory05

namespace DiskCovering.N24.B16.FanRoutes.Empty187
open RoutedFans
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block187.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block187.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty187

namespace DiskCovering.N24.B16.FanRoutes.Empty188
open RoutedFans
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block188.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block188.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty188

namespace DiskCovering.N24.B16.FanRoutes.Directory06
open ProfileDirectory
def rows := Profiles.Block177.rows ++
  Profiles.Block178.rows ++
  Profiles.Block179.rows ++
  Profiles.Block180.rows ++
  Profiles.Block181.rows ++
  Profiles.Block182.rows ++
  Profiles.Block183.rows ++
  Profiles.Block184.rows ++
  Profiles.Block185.rows ++
  Profiles.Block186.rows ++
  Profiles.Block187.rows ++
  Profiles.Block188.rows
theorem facts : familyFacts Profiles.Family06.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block177.accepted Block177.covers)
  apply appendFacts (localFacts Profiles.Block178.accepted Block178.covers)
  apply appendFacts (localFacts Profiles.Block179.accepted Block179.covers)
  apply appendFacts (localFacts Profiles.Block180.accepted Block180.covers)
  apply appendFacts (localFacts Profiles.Block181.accepted Block181.covers)
  apply appendFacts (localFacts Profiles.Block182.accepted Block182.covers)
  apply appendFacts (localFacts Profiles.Block183.accepted Block183.covers)
  apply appendFacts (localFacts Profiles.Block184.accepted Block184.covers)
  apply appendFacts (localFacts Profiles.Block185.accepted Block185.covers)
  apply appendFacts (localFacts Profiles.Block186.accepted Block186.covers)
  apply appendFacts (localFacts Profiles.Block187.accepted Empty187.covers)
  exact localFacts Profiles.Block188.accepted Empty188.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family06.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family06.source.ears = 16) (sy : y.sum = Profiles.Family06.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family06.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory06

namespace DiskCovering.N24.B16.FanRoutes.Empty189
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block189.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block189.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty189

namespace DiskCovering.N24.B16.FanRoutes.Empty190
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block190.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block190.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty190

namespace DiskCovering.N24.B16.FanRoutes.Empty191
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block191.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block191.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty191

namespace DiskCovering.N24.B16.FanRoutes.Empty192
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block192.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block192.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty192

namespace DiskCovering.N24.B16.FanRoutes.Empty193
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block193.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block193.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty193

namespace DiskCovering.N24.B16.FanRoutes.Empty194
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block194.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block194.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty194

namespace DiskCovering.N24.B16.FanRoutes.Empty195
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block195.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block195.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty195

namespace DiskCovering.N24.B16.FanRoutes.Empty196
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block196.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block196.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty196

namespace DiskCovering.N24.B16.FanRoutes.Empty200
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block200.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block200.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty200

namespace DiskCovering.N24.B16.FanRoutes.Empty201
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block201.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block201.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty201

namespace DiskCovering.N24.B16.FanRoutes.Empty208
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block208.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block208.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty208

namespace DiskCovering.N24.B16.FanRoutes.Empty209
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block209.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block209.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty209

namespace DiskCovering.N24.B16.FanRoutes.Empty210
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block210.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block210.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty210

namespace DiskCovering.N24.B16.FanRoutes.Empty211
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block211.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block211.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty211

namespace DiskCovering.N24.B16.FanRoutes.Empty212
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block212.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block212.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty212

namespace DiskCovering.N24.B16.FanRoutes.Empty213
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block213.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block213.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty213

namespace DiskCovering.N24.B16.FanRoutes.Empty221
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block221.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block221.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty221

namespace DiskCovering.N24.B16.FanRoutes.Empty222
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block222.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block222.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty222

namespace DiskCovering.N24.B16.FanRoutes.Empty223
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block223.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block223.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty223

namespace DiskCovering.N24.B16.FanRoutes.Empty224
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block224.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block224.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty224

namespace DiskCovering.N24.B16.FanRoutes.Empty225
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block225.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block225.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty225

namespace DiskCovering.N24.B16.FanRoutes.Empty227
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block227.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block227.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty227

namespace DiskCovering.N24.B16.FanRoutes.Empty228
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block228.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block228.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty228

namespace DiskCovering.N24.B16.FanRoutes.Empty229
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block229.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block229.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty229

namespace DiskCovering.N24.B16.FanRoutes.Empty230
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block230.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block230.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty230

namespace DiskCovering.N24.B16.FanRoutes.Empty231
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block231.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block231.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty231

namespace DiskCovering.N24.B16.FanRoutes.Empty232
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block232.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block232.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty232

namespace DiskCovering.N24.B16.FanRoutes.Empty233
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block233.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block233.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty233

namespace DiskCovering.N24.B16.FanRoutes.Empty234
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block234.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block234.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty234

namespace DiskCovering.N24.B16.FanRoutes.Empty235
open RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block235.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block235.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty235

namespace DiskCovering.N24.B16.FanRoutes.Directory07
open ProfileDirectory
def rows := Profiles.Block189.rows ++
  Profiles.Block190.rows ++
  Profiles.Block191.rows ++
  Profiles.Block192.rows ++
  Profiles.Block193.rows ++
  Profiles.Block194.rows ++
  Profiles.Block195.rows ++
  Profiles.Block196.rows ++
  Profiles.Block197.rows ++
  Profiles.Block198.rows ++
  Profiles.Block199.rows ++
  Profiles.Block200.rows ++
  Profiles.Block201.rows ++
  Profiles.Block202.rows ++
  Profiles.Block203.rows ++
  Profiles.Block204.rows ++
  Profiles.Block205.rows ++
  Profiles.Block206.rows ++
  Profiles.Block207.rows ++
  Profiles.Block208.rows ++
  Profiles.Block209.rows ++
  Profiles.Block210.rows ++
  Profiles.Block211.rows ++
  Profiles.Block212.rows ++
  Profiles.Block213.rows ++
  Profiles.Block214.rows ++
  Profiles.Block215.rows ++
  Profiles.Block216.rows ++
  Profiles.Block217.rows ++
  Profiles.Block218.rows ++
  Profiles.Block219.rows ++
  Profiles.Block220.rows ++
  Profiles.Block221.rows ++
  Profiles.Block222.rows ++
  Profiles.Block223.rows ++
  Profiles.Block224.rows ++
  Profiles.Block225.rows ++
  Profiles.Block226.rows ++
  Profiles.Block227.rows ++
  Profiles.Block228.rows ++
  Profiles.Block229.rows ++
  Profiles.Block230.rows ++
  Profiles.Block231.rows ++
  Profiles.Block232.rows ++
  Profiles.Block233.rows ++
  Profiles.Block234.rows ++
  Profiles.Block235.rows
theorem facts : familyFacts Profiles.Family07.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block189.accepted Empty189.covers)
  apply appendFacts (localFacts Profiles.Block190.accepted Empty190.covers)
  apply appendFacts (localFacts Profiles.Block191.accepted Empty191.covers)
  apply appendFacts (localFacts Profiles.Block192.accepted Empty192.covers)
  apply appendFacts (localFacts Profiles.Block193.accepted Empty193.covers)
  apply appendFacts (localFacts Profiles.Block194.accepted Empty194.covers)
  apply appendFacts (localFacts Profiles.Block195.accepted Empty195.covers)
  apply appendFacts (localFacts Profiles.Block196.accepted Empty196.covers)
  apply appendFacts (localFacts Profiles.Block197.accepted Block197.covers)
  apply appendFacts (localFacts Profiles.Block198.accepted Block198.covers)
  apply appendFacts (localFacts Profiles.Block199.accepted Block199.covers)
  apply appendFacts (localFacts Profiles.Block200.accepted Empty200.covers)
  apply appendFacts (localFacts Profiles.Block201.accepted Empty201.covers)
  apply appendFacts (localFacts Profiles.Block202.accepted Block202.covers)
  apply appendFacts (localFacts Profiles.Block203.accepted Block203.covers)
  apply appendFacts (localFacts Profiles.Block204.accepted Block204.covers)
  apply appendFacts (localFacts Profiles.Block205.accepted Block205.covers)
  apply appendFacts (localFacts Profiles.Block206.accepted Block206.covers)
  apply appendFacts (localFacts Profiles.Block207.accepted Block207.covers)
  apply appendFacts (localFacts Profiles.Block208.accepted Empty208.covers)
  apply appendFacts (localFacts Profiles.Block209.accepted Empty209.covers)
  apply appendFacts (localFacts Profiles.Block210.accepted Empty210.covers)
  apply appendFacts (localFacts Profiles.Block211.accepted Empty211.covers)
  apply appendFacts (localFacts Profiles.Block212.accepted Empty212.covers)
  apply appendFacts (localFacts Profiles.Block213.accepted Empty213.covers)
  apply appendFacts (localFacts Profiles.Block214.accepted Block214.covers)
  apply appendFacts (localFacts Profiles.Block215.accepted Block215.covers)
  apply appendFacts (localFacts Profiles.Block216.accepted Block216.covers)
  apply appendFacts (localFacts Profiles.Block217.accepted Block217.covers)
  apply appendFacts (localFacts Profiles.Block218.accepted Block218.covers)
  apply appendFacts (localFacts Profiles.Block219.accepted Block219.covers)
  apply appendFacts (localFacts Profiles.Block220.accepted Block220.covers)
  apply appendFacts (localFacts Profiles.Block221.accepted Empty221.covers)
  apply appendFacts (localFacts Profiles.Block222.accepted Empty222.covers)
  apply appendFacts (localFacts Profiles.Block223.accepted Empty223.covers)
  apply appendFacts (localFacts Profiles.Block224.accepted Empty224.covers)
  apply appendFacts (localFacts Profiles.Block225.accepted Empty225.covers)
  apply appendFacts (localFacts Profiles.Block226.accepted Block226.covers)
  apply appendFacts (localFacts Profiles.Block227.accepted Empty227.covers)
  apply appendFacts (localFacts Profiles.Block228.accepted Empty228.covers)
  apply appendFacts (localFacts Profiles.Block229.accepted Empty229.covers)
  apply appendFacts (localFacts Profiles.Block230.accepted Empty230.covers)
  apply appendFacts (localFacts Profiles.Block231.accepted Empty231.covers)
  apply appendFacts (localFacts Profiles.Block232.accepted Empty232.covers)
  apply appendFacts (localFacts Profiles.Block233.accepted Empty233.covers)
  apply appendFacts (localFacts Profiles.Block234.accepted Empty234.covers)
  exact localFacts Profiles.Block235.accepted Empty235.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family07.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family07.source.ears = 16) (sy : y.sum = Profiles.Family07.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family07.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory07

namespace DiskCovering.N24.B16.FanRoutes.Empty236
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block236.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block236.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty236

namespace DiskCovering.N24.B16.FanRoutes.Empty237
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block237.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block237.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty237

namespace DiskCovering.N24.B16.FanRoutes.Empty238
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block238.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block238.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty238

namespace DiskCovering.N24.B16.FanRoutes.Empty239
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block239.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block239.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty239

namespace DiskCovering.N24.B16.FanRoutes.Empty240
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block240.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block240.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty240

namespace DiskCovering.N24.B16.FanRoutes.Empty241
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block241.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block241.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty241

namespace DiskCovering.N24.B16.FanRoutes.Empty242
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block242.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block242.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty242

namespace DiskCovering.N24.B16.FanRoutes.Empty243
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block243.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block243.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty243

namespace DiskCovering.N24.B16.FanRoutes.Empty244
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block244.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block244.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty244

namespace DiskCovering.N24.B16.FanRoutes.Empty245
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block245.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block245.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty245

namespace DiskCovering.N24.B16.FanRoutes.Empty246
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block246.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block246.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty246

namespace DiskCovering.N24.B16.FanRoutes.Empty247
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block247.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block247.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty247

namespace DiskCovering.N24.B16.FanRoutes.Empty248
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block248.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block248.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty248

namespace DiskCovering.N24.B16.FanRoutes.Empty249
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block249.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block249.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty249

namespace DiskCovering.N24.B16.FanRoutes.Empty250
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block250.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block250.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty250

namespace DiskCovering.N24.B16.FanRoutes.Empty251
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block251.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block251.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty251

namespace DiskCovering.N24.B16.FanRoutes.Empty252
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block252.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block252.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty252

namespace DiskCovering.N24.B16.FanRoutes.Empty253
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block253.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block253.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty253

namespace DiskCovering.N24.B16.FanRoutes.Empty254
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block254.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block254.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty254

namespace DiskCovering.N24.B16.FanRoutes.Empty255
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block255.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block255.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty255

namespace DiskCovering.N24.B16.FanRoutes.Empty256
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block256.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block256.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty256

namespace DiskCovering.N24.B16.FanRoutes.Empty257
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block257.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block257.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty257

namespace DiskCovering.N24.B16.FanRoutes.Empty258
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block258.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block258.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty258

namespace DiskCovering.N24.B16.FanRoutes.Empty259
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block259.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block259.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty259

namespace DiskCovering.N24.B16.FanRoutes.Empty260
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block260.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block260.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty260

namespace DiskCovering.N24.B16.FanRoutes.Empty261
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block261.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block261.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty261

namespace DiskCovering.N24.B16.FanRoutes.Empty262
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block262.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block262.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty262

namespace DiskCovering.N24.B16.FanRoutes.Empty263
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block263.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block263.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty263

namespace DiskCovering.N24.B16.FanRoutes.Empty264
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block264.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block264.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty264

namespace DiskCovering.N24.B16.FanRoutes.Empty265
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block265.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block265.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty265

namespace DiskCovering.N24.B16.FanRoutes.Empty266
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block266.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block266.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty266

namespace DiskCovering.N24.B16.FanRoutes.Empty267
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block267.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block267.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty267

namespace DiskCovering.N24.B16.FanRoutes.Empty268
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block268.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block268.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty268

namespace DiskCovering.N24.B16.FanRoutes.Empty269
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block269.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block269.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty269

namespace DiskCovering.N24.B16.FanRoutes.Empty270
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block270.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block270.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty270

namespace DiskCovering.N24.B16.FanRoutes.Empty271
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block271.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block271.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty271

namespace DiskCovering.N24.B16.FanRoutes.Empty272
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block272.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block272.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty272

namespace DiskCovering.N24.B16.FanRoutes.Empty273
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block273.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block273.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty273

namespace DiskCovering.N24.B16.FanRoutes.Empty274
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block274.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block274.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty274

namespace DiskCovering.N24.B16.FanRoutes.Empty275
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block275.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block275.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty275

namespace DiskCovering.N24.B16.FanRoutes.Empty276
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block276.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block276.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty276

namespace DiskCovering.N24.B16.FanRoutes.Empty277
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block277.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block277.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty277

namespace DiskCovering.N24.B16.FanRoutes.Empty278
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block278.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block278.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty278

namespace DiskCovering.N24.B16.FanRoutes.Empty279
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block279.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block279.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty279

namespace DiskCovering.N24.B16.FanRoutes.Empty280
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block280.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block280.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty280

namespace DiskCovering.N24.B16.FanRoutes.Empty281
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block281.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block281.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty281

namespace DiskCovering.N24.B16.FanRoutes.Empty282
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block282.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block282.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty282

namespace DiskCovering.N24.B16.FanRoutes.Empty283
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block283.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block283.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty283

namespace DiskCovering.N24.B16.FanRoutes.Empty284
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block284.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block284.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty284

namespace DiskCovering.N24.B16.FanRoutes.Empty285
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block285.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block285.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty285

namespace DiskCovering.N24.B16.FanRoutes.Empty286
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block286.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block286.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty286

namespace DiskCovering.N24.B16.FanRoutes.Empty287
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block287.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block287.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty287

namespace DiskCovering.N24.B16.FanRoutes.Empty288
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block288.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block288.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty288

namespace DiskCovering.N24.B16.FanRoutes.Empty289
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block289.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block289.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty289

namespace DiskCovering.N24.B16.FanRoutes.Empty290
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block290.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block290.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty290

namespace DiskCovering.N24.B16.FanRoutes.Empty291
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block291.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block291.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty291

namespace DiskCovering.N24.B16.FanRoutes.Empty292
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block292.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block292.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty292

namespace DiskCovering.N24.B16.FanRoutes.Empty293
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block293.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block293.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty293

namespace DiskCovering.N24.B16.FanRoutes.Empty294
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block294.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block294.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty294

namespace DiskCovering.N24.B16.FanRoutes.Empty295
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block295.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block295.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty295

namespace DiskCovering.N24.B16.FanRoutes.Empty296
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block296.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block296.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty296

namespace DiskCovering.N24.B16.FanRoutes.Empty297
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block297.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block297.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty297

namespace DiskCovering.N24.B16.FanRoutes.Empty298
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block298.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block298.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty298

namespace DiskCovering.N24.B16.FanRoutes.Empty299
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block299.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block299.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty299

namespace DiskCovering.N24.B16.FanRoutes.Empty300
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block300.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block300.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty300

namespace DiskCovering.N24.B16.FanRoutes.Empty301
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block301.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block301.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty301

namespace DiskCovering.N24.B16.FanRoutes.Empty302
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block302.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block302.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty302

namespace DiskCovering.N24.B16.FanRoutes.Empty303
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block303.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block303.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty303

namespace DiskCovering.N24.B16.FanRoutes.Empty304
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block304.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block304.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty304

namespace DiskCovering.N24.B16.FanRoutes.Empty305
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block305.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block305.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty305

namespace DiskCovering.N24.B16.FanRoutes.Empty306
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block306.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block306.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty306

namespace DiskCovering.N24.B16.FanRoutes.Empty307
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block307.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block307.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty307

namespace DiskCovering.N24.B16.FanRoutes.Empty308
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block308.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block308.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty308

namespace DiskCovering.N24.B16.FanRoutes.Empty309
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block309.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block309.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty309

namespace DiskCovering.N24.B16.FanRoutes.Empty310
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block310.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block310.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty310

namespace DiskCovering.N24.B16.FanRoutes.Empty311
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block311.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block311.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty311

namespace DiskCovering.N24.B16.FanRoutes.Empty312
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block312.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block312.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty312

namespace DiskCovering.N24.B16.FanRoutes.Empty313
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block313.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block313.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty313

namespace DiskCovering.N24.B16.FanRoutes.Empty314
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block314.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block314.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty314

namespace DiskCovering.N24.B16.FanRoutes.Empty315
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block315.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block315.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty315

namespace DiskCovering.N24.B16.FanRoutes.Empty316
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block316.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block316.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty316

namespace DiskCovering.N24.B16.FanRoutes.Empty317
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block317.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block317.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty317

namespace DiskCovering.N24.B16.FanRoutes.Empty318
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block318.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block318.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty318

namespace DiskCovering.N24.B16.FanRoutes.Empty319
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block319.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block319.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty319

namespace DiskCovering.N24.B16.FanRoutes.Empty320
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block320.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block320.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty320

namespace DiskCovering.N24.B16.FanRoutes.Empty321
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block321.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block321.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty321

namespace DiskCovering.N24.B16.FanRoutes.Empty322
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block322.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block322.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty322

namespace DiskCovering.N24.B16.FanRoutes.Empty323
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block323.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block323.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty323

namespace DiskCovering.N24.B16.FanRoutes.Empty324
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block324.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block324.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty324

namespace DiskCovering.N24.B16.FanRoutes.Empty325
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block325.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block325.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty325

namespace DiskCovering.N24.B16.FanRoutes.Empty326
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block326.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block326.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty326

namespace DiskCovering.N24.B16.FanRoutes.Empty327
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block327.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block327.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty327

namespace DiskCovering.N24.B16.FanRoutes.Empty328
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block328.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block328.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty328

namespace DiskCovering.N24.B16.FanRoutes.Empty329
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block329.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block329.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty329

namespace DiskCovering.N24.B16.FanRoutes.Empty330
open RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block330.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block330.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty330

namespace DiskCovering.N24.B16.FanRoutes.Directory08
open ProfileDirectory
def rows := Profiles.Block236.rows ++
  Profiles.Block237.rows ++
  Profiles.Block238.rows ++
  Profiles.Block239.rows ++
  Profiles.Block240.rows ++
  Profiles.Block241.rows ++
  Profiles.Block242.rows ++
  Profiles.Block243.rows ++
  Profiles.Block244.rows ++
  Profiles.Block245.rows ++
  Profiles.Block246.rows ++
  Profiles.Block247.rows ++
  Profiles.Block248.rows ++
  Profiles.Block249.rows ++
  Profiles.Block250.rows ++
  Profiles.Block251.rows ++
  Profiles.Block252.rows ++
  Profiles.Block253.rows ++
  Profiles.Block254.rows ++
  Profiles.Block255.rows ++
  Profiles.Block256.rows ++
  Profiles.Block257.rows ++
  Profiles.Block258.rows ++
  Profiles.Block259.rows ++
  Profiles.Block260.rows ++
  Profiles.Block261.rows ++
  Profiles.Block262.rows ++
  Profiles.Block263.rows ++
  Profiles.Block264.rows ++
  Profiles.Block265.rows ++
  Profiles.Block266.rows ++
  Profiles.Block267.rows ++
  Profiles.Block268.rows ++
  Profiles.Block269.rows ++
  Profiles.Block270.rows ++
  Profiles.Block271.rows ++
  Profiles.Block272.rows ++
  Profiles.Block273.rows ++
  Profiles.Block274.rows ++
  Profiles.Block275.rows ++
  Profiles.Block276.rows ++
  Profiles.Block277.rows ++
  Profiles.Block278.rows ++
  Profiles.Block279.rows ++
  Profiles.Block280.rows ++
  Profiles.Block281.rows ++
  Profiles.Block282.rows ++
  Profiles.Block283.rows ++
  Profiles.Block284.rows ++
  Profiles.Block285.rows ++
  Profiles.Block286.rows ++
  Profiles.Block287.rows ++
  Profiles.Block288.rows ++
  Profiles.Block289.rows ++
  Profiles.Block290.rows ++
  Profiles.Block291.rows ++
  Profiles.Block292.rows ++
  Profiles.Block293.rows ++
  Profiles.Block294.rows ++
  Profiles.Block295.rows ++
  Profiles.Block296.rows ++
  Profiles.Block297.rows ++
  Profiles.Block298.rows ++
  Profiles.Block299.rows ++
  Profiles.Block300.rows ++
  Profiles.Block301.rows ++
  Profiles.Block302.rows ++
  Profiles.Block303.rows ++
  Profiles.Block304.rows ++
  Profiles.Block305.rows ++
  Profiles.Block306.rows ++
  Profiles.Block307.rows ++
  Profiles.Block308.rows ++
  Profiles.Block309.rows ++
  Profiles.Block310.rows ++
  Profiles.Block311.rows ++
  Profiles.Block312.rows ++
  Profiles.Block313.rows ++
  Profiles.Block314.rows ++
  Profiles.Block315.rows ++
  Profiles.Block316.rows ++
  Profiles.Block317.rows ++
  Profiles.Block318.rows ++
  Profiles.Block319.rows ++
  Profiles.Block320.rows ++
  Profiles.Block321.rows ++
  Profiles.Block322.rows ++
  Profiles.Block323.rows ++
  Profiles.Block324.rows ++
  Profiles.Block325.rows ++
  Profiles.Block326.rows ++
  Profiles.Block327.rows ++
  Profiles.Block328.rows ++
  Profiles.Block329.rows ++
  Profiles.Block330.rows
theorem facts : familyFacts Profiles.Family08.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block236.accepted Empty236.covers)
  apply appendFacts (localFacts Profiles.Block237.accepted Empty237.covers)
  apply appendFacts (localFacts Profiles.Block238.accepted Empty238.covers)
  apply appendFacts (localFacts Profiles.Block239.accepted Empty239.covers)
  apply appendFacts (localFacts Profiles.Block240.accepted Empty240.covers)
  apply appendFacts (localFacts Profiles.Block241.accepted Empty241.covers)
  apply appendFacts (localFacts Profiles.Block242.accepted Empty242.covers)
  apply appendFacts (localFacts Profiles.Block243.accepted Empty243.covers)
  apply appendFacts (localFacts Profiles.Block244.accepted Empty244.covers)
  apply appendFacts (localFacts Profiles.Block245.accepted Empty245.covers)
  apply appendFacts (localFacts Profiles.Block246.accepted Empty246.covers)
  apply appendFacts (localFacts Profiles.Block247.accepted Empty247.covers)
  apply appendFacts (localFacts Profiles.Block248.accepted Empty248.covers)
  apply appendFacts (localFacts Profiles.Block249.accepted Empty249.covers)
  apply appendFacts (localFacts Profiles.Block250.accepted Empty250.covers)
  apply appendFacts (localFacts Profiles.Block251.accepted Empty251.covers)
  apply appendFacts (localFacts Profiles.Block252.accepted Empty252.covers)
  apply appendFacts (localFacts Profiles.Block253.accepted Empty253.covers)
  apply appendFacts (localFacts Profiles.Block254.accepted Empty254.covers)
  apply appendFacts (localFacts Profiles.Block255.accepted Empty255.covers)
  apply appendFacts (localFacts Profiles.Block256.accepted Empty256.covers)
  apply appendFacts (localFacts Profiles.Block257.accepted Empty257.covers)
  apply appendFacts (localFacts Profiles.Block258.accepted Empty258.covers)
  apply appendFacts (localFacts Profiles.Block259.accepted Empty259.covers)
  apply appendFacts (localFacts Profiles.Block260.accepted Empty260.covers)
  apply appendFacts (localFacts Profiles.Block261.accepted Empty261.covers)
  apply appendFacts (localFacts Profiles.Block262.accepted Empty262.covers)
  apply appendFacts (localFacts Profiles.Block263.accepted Empty263.covers)
  apply appendFacts (localFacts Profiles.Block264.accepted Empty264.covers)
  apply appendFacts (localFacts Profiles.Block265.accepted Empty265.covers)
  apply appendFacts (localFacts Profiles.Block266.accepted Empty266.covers)
  apply appendFacts (localFacts Profiles.Block267.accepted Empty267.covers)
  apply appendFacts (localFacts Profiles.Block268.accepted Empty268.covers)
  apply appendFacts (localFacts Profiles.Block269.accepted Empty269.covers)
  apply appendFacts (localFacts Profiles.Block270.accepted Empty270.covers)
  apply appendFacts (localFacts Profiles.Block271.accepted Empty271.covers)
  apply appendFacts (localFacts Profiles.Block272.accepted Empty272.covers)
  apply appendFacts (localFacts Profiles.Block273.accepted Empty273.covers)
  apply appendFacts (localFacts Profiles.Block274.accepted Empty274.covers)
  apply appendFacts (localFacts Profiles.Block275.accepted Empty275.covers)
  apply appendFacts (localFacts Profiles.Block276.accepted Empty276.covers)
  apply appendFacts (localFacts Profiles.Block277.accepted Empty277.covers)
  apply appendFacts (localFacts Profiles.Block278.accepted Empty278.covers)
  apply appendFacts (localFacts Profiles.Block279.accepted Empty279.covers)
  apply appendFacts (localFacts Profiles.Block280.accepted Empty280.covers)
  apply appendFacts (localFacts Profiles.Block281.accepted Empty281.covers)
  apply appendFacts (localFacts Profiles.Block282.accepted Empty282.covers)
  apply appendFacts (localFacts Profiles.Block283.accepted Empty283.covers)
  apply appendFacts (localFacts Profiles.Block284.accepted Empty284.covers)
  apply appendFacts (localFacts Profiles.Block285.accepted Empty285.covers)
  apply appendFacts (localFacts Profiles.Block286.accepted Empty286.covers)
  apply appendFacts (localFacts Profiles.Block287.accepted Empty287.covers)
  apply appendFacts (localFacts Profiles.Block288.accepted Empty288.covers)
  apply appendFacts (localFacts Profiles.Block289.accepted Empty289.covers)
  apply appendFacts (localFacts Profiles.Block290.accepted Empty290.covers)
  apply appendFacts (localFacts Profiles.Block291.accepted Empty291.covers)
  apply appendFacts (localFacts Profiles.Block292.accepted Empty292.covers)
  apply appendFacts (localFacts Profiles.Block293.accepted Empty293.covers)
  apply appendFacts (localFacts Profiles.Block294.accepted Empty294.covers)
  apply appendFacts (localFacts Profiles.Block295.accepted Empty295.covers)
  apply appendFacts (localFacts Profiles.Block296.accepted Empty296.covers)
  apply appendFacts (localFacts Profiles.Block297.accepted Empty297.covers)
  apply appendFacts (localFacts Profiles.Block298.accepted Empty298.covers)
  apply appendFacts (localFacts Profiles.Block299.accepted Empty299.covers)
  apply appendFacts (localFacts Profiles.Block300.accepted Empty300.covers)
  apply appendFacts (localFacts Profiles.Block301.accepted Empty301.covers)
  apply appendFacts (localFacts Profiles.Block302.accepted Empty302.covers)
  apply appendFacts (localFacts Profiles.Block303.accepted Empty303.covers)
  apply appendFacts (localFacts Profiles.Block304.accepted Empty304.covers)
  apply appendFacts (localFacts Profiles.Block305.accepted Empty305.covers)
  apply appendFacts (localFacts Profiles.Block306.accepted Empty306.covers)
  apply appendFacts (localFacts Profiles.Block307.accepted Empty307.covers)
  apply appendFacts (localFacts Profiles.Block308.accepted Empty308.covers)
  apply appendFacts (localFacts Profiles.Block309.accepted Empty309.covers)
  apply appendFacts (localFacts Profiles.Block310.accepted Empty310.covers)
  apply appendFacts (localFacts Profiles.Block311.accepted Empty311.covers)
  apply appendFacts (localFacts Profiles.Block312.accepted Empty312.covers)
  apply appendFacts (localFacts Profiles.Block313.accepted Empty313.covers)
  apply appendFacts (localFacts Profiles.Block314.accepted Empty314.covers)
  apply appendFacts (localFacts Profiles.Block315.accepted Empty315.covers)
  apply appendFacts (localFacts Profiles.Block316.accepted Empty316.covers)
  apply appendFacts (localFacts Profiles.Block317.accepted Empty317.covers)
  apply appendFacts (localFacts Profiles.Block318.accepted Empty318.covers)
  apply appendFacts (localFacts Profiles.Block319.accepted Empty319.covers)
  apply appendFacts (localFacts Profiles.Block320.accepted Empty320.covers)
  apply appendFacts (localFacts Profiles.Block321.accepted Empty321.covers)
  apply appendFacts (localFacts Profiles.Block322.accepted Empty322.covers)
  apply appendFacts (localFacts Profiles.Block323.accepted Empty323.covers)
  apply appendFacts (localFacts Profiles.Block324.accepted Empty324.covers)
  apply appendFacts (localFacts Profiles.Block325.accepted Empty325.covers)
  apply appendFacts (localFacts Profiles.Block326.accepted Empty326.covers)
  apply appendFacts (localFacts Profiles.Block327.accepted Empty327.covers)
  apply appendFacts (localFacts Profiles.Block328.accepted Empty328.covers)
  apply appendFacts (localFacts Profiles.Block329.accepted Empty329.covers)
  exact localFacts Profiles.Block330.accepted Empty330.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family08.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family08.source.ears = 16) (sy : y.sum = Profiles.Family08.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family08.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory08

namespace DiskCovering.N24.B16.FanRoutes.Empty341
open RoutedFans
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block341.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block341.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty341

namespace DiskCovering.N24.B16.FanRoutes.Empty342
open RoutedFans
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block342.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block342.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty342

namespace DiskCovering.N24.B16.FanRoutes.Directory09
open ProfileDirectory
def rows := Profiles.Block331.rows ++
  Profiles.Block332.rows ++
  Profiles.Block333.rows ++
  Profiles.Block334.rows ++
  Profiles.Block335.rows ++
  Profiles.Block336.rows ++
  Profiles.Block337.rows ++
  Profiles.Block338.rows ++
  Profiles.Block339.rows ++
  Profiles.Block340.rows ++
  Profiles.Block341.rows ++
  Profiles.Block342.rows
theorem facts : familyFacts Profiles.Family09.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block331.accepted Block331.covers)
  apply appendFacts (localFacts Profiles.Block332.accepted Block332.covers)
  apply appendFacts (localFacts Profiles.Block333.accepted Block333.covers)
  apply appendFacts (localFacts Profiles.Block334.accepted Block334.covers)
  apply appendFacts (localFacts Profiles.Block335.accepted Block335.covers)
  apply appendFacts (localFacts Profiles.Block336.accepted Block336.covers)
  apply appendFacts (localFacts Profiles.Block337.accepted Block337.covers)
  apply appendFacts (localFacts Profiles.Block338.accepted Block338.covers)
  apply appendFacts (localFacts Profiles.Block339.accepted Block339.covers)
  apply appendFacts (localFacts Profiles.Block340.accepted Block340.covers)
  apply appendFacts (localFacts Profiles.Block341.accepted Empty341.covers)
  exact localFacts Profiles.Block342.accepted Empty342.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family09.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family09.source.ears = 16) (sy : y.sum = Profiles.Family09.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family09.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory09

namespace DiskCovering.N24.B16.FanRoutes.Empty343
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block343.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block343.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty343

namespace DiskCovering.N24.B16.FanRoutes.Empty344
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block344.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block344.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty344

namespace DiskCovering.N24.B16.FanRoutes.Empty345
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block345.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block345.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty345

namespace DiskCovering.N24.B16.FanRoutes.Empty346
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block346.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block346.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty346

namespace DiskCovering.N24.B16.FanRoutes.Empty347
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block347.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block347.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty347

namespace DiskCovering.N24.B16.FanRoutes.Empty349
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block349.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block349.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty349

namespace DiskCovering.N24.B16.FanRoutes.Empty350
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block350.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block350.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty350

namespace DiskCovering.N24.B16.FanRoutes.Empty351
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block351.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block351.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty351

namespace DiskCovering.N24.B16.FanRoutes.Empty352
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block352.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block352.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty352

namespace DiskCovering.N24.B16.FanRoutes.Empty355
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block355.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block355.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty355

namespace DiskCovering.N24.B16.FanRoutes.Empty359
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block359.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block359.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty359

namespace DiskCovering.N24.B16.FanRoutes.Empty360
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block360.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block360.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty360

namespace DiskCovering.N24.B16.FanRoutes.Empty361
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block361.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block361.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty361

namespace DiskCovering.N24.B16.FanRoutes.Empty362
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block362.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block362.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty362

namespace DiskCovering.N24.B16.FanRoutes.Empty363
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block363.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block363.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty363

namespace DiskCovering.N24.B16.FanRoutes.Empty364
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block364.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block364.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty364

namespace DiskCovering.N24.B16.FanRoutes.Empty367
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block367.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block367.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty367

namespace DiskCovering.N24.B16.FanRoutes.Empty374
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block374.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block374.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty374

namespace DiskCovering.N24.B16.FanRoutes.Empty375
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block375.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block375.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty375

namespace DiskCovering.N24.B16.FanRoutes.Empty378
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block378.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block378.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty378

namespace DiskCovering.N24.B16.FanRoutes.Empty382
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block382.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block382.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty382

namespace DiskCovering.N24.B16.FanRoutes.Empty383
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block383.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block383.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty383

namespace DiskCovering.N24.B16.FanRoutes.Empty384
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block384.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block384.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty384

namespace DiskCovering.N24.B16.FanRoutes.Empty385
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block385.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block385.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty385

namespace DiskCovering.N24.B16.FanRoutes.Empty386
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block386.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block386.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty386

namespace DiskCovering.N24.B16.FanRoutes.Empty387
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block387.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block387.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty387

namespace DiskCovering.N24.B16.FanRoutes.Empty388
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block388.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block388.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty388

namespace DiskCovering.N24.B16.FanRoutes.Empty389
open RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block389.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block389.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty389

namespace DiskCovering.N24.B16.FanRoutes.Directory10
open ProfileDirectory
def rows := Profiles.Block343.rows ++
  Profiles.Block344.rows ++
  Profiles.Block345.rows ++
  Profiles.Block346.rows ++
  Profiles.Block347.rows ++
  Profiles.Block348.rows ++
  Profiles.Block349.rows ++
  Profiles.Block350.rows ++
  Profiles.Block351.rows ++
  Profiles.Block352.rows ++
  Profiles.Block353.rows ++
  Profiles.Block354.rows ++
  Profiles.Block355.rows ++
  Profiles.Block356.rows ++
  Profiles.Block357.rows ++
  Profiles.Block358.rows ++
  Profiles.Block359.rows ++
  Profiles.Block360.rows ++
  Profiles.Block361.rows ++
  Profiles.Block362.rows ++
  Profiles.Block363.rows ++
  Profiles.Block364.rows ++
  Profiles.Block365.rows ++
  Profiles.Block366.rows ++
  Profiles.Block367.rows ++
  Profiles.Block368.rows ++
  Profiles.Block369.rows ++
  Profiles.Block370.rows ++
  Profiles.Block371.rows ++
  Profiles.Block372.rows ++
  Profiles.Block373.rows ++
  Profiles.Block374.rows ++
  Profiles.Block375.rows ++
  Profiles.Block376.rows ++
  Profiles.Block377.rows ++
  Profiles.Block378.rows ++
  Profiles.Block379.rows ++
  Profiles.Block380.rows ++
  Profiles.Block381.rows ++
  Profiles.Block382.rows ++
  Profiles.Block383.rows ++
  Profiles.Block384.rows ++
  Profiles.Block385.rows ++
  Profiles.Block386.rows ++
  Profiles.Block387.rows ++
  Profiles.Block388.rows ++
  Profiles.Block389.rows
theorem facts : familyFacts Profiles.Family10.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block343.accepted Empty343.covers)
  apply appendFacts (localFacts Profiles.Block344.accepted Empty344.covers)
  apply appendFacts (localFacts Profiles.Block345.accepted Empty345.covers)
  apply appendFacts (localFacts Profiles.Block346.accepted Empty346.covers)
  apply appendFacts (localFacts Profiles.Block347.accepted Empty347.covers)
  apply appendFacts (localFacts Profiles.Block348.accepted Block348.covers)
  apply appendFacts (localFacts Profiles.Block349.accepted Empty349.covers)
  apply appendFacts (localFacts Profiles.Block350.accepted Empty350.covers)
  apply appendFacts (localFacts Profiles.Block351.accepted Empty351.covers)
  apply appendFacts (localFacts Profiles.Block352.accepted Empty352.covers)
  apply appendFacts (localFacts Profiles.Block353.accepted Block353.covers)
  apply appendFacts (localFacts Profiles.Block354.accepted Block354.covers)
  apply appendFacts (localFacts Profiles.Block355.accepted Empty355.covers)
  apply appendFacts (localFacts Profiles.Block356.accepted Block356.covers)
  apply appendFacts (localFacts Profiles.Block357.accepted Block357.covers)
  apply appendFacts (localFacts Profiles.Block358.accepted Block358.covers)
  apply appendFacts (localFacts Profiles.Block359.accepted Empty359.covers)
  apply appendFacts (localFacts Profiles.Block360.accepted Empty360.covers)
  apply appendFacts (localFacts Profiles.Block361.accepted Empty361.covers)
  apply appendFacts (localFacts Profiles.Block362.accepted Empty362.covers)
  apply appendFacts (localFacts Profiles.Block363.accepted Empty363.covers)
  apply appendFacts (localFacts Profiles.Block364.accepted Empty364.covers)
  apply appendFacts (localFacts Profiles.Block365.accepted Block365.covers)
  apply appendFacts (localFacts Profiles.Block366.accepted Block366.covers)
  apply appendFacts (localFacts Profiles.Block367.accepted Empty367.covers)
  apply appendFacts (localFacts Profiles.Block368.accepted Block368.covers)
  apply appendFacts (localFacts Profiles.Block369.accepted Block369.covers)
  apply appendFacts (localFacts Profiles.Block370.accepted Block370.covers)
  apply appendFacts (localFacts Profiles.Block371.accepted Block371.covers)
  apply appendFacts (localFacts Profiles.Block372.accepted Block372.covers)
  apply appendFacts (localFacts Profiles.Block373.accepted Block373.covers)
  apply appendFacts (localFacts Profiles.Block374.accepted Empty374.covers)
  apply appendFacts (localFacts Profiles.Block375.accepted Empty375.covers)
  apply appendFacts (localFacts Profiles.Block376.accepted Block376.covers)
  apply appendFacts (localFacts Profiles.Block377.accepted Block377.covers)
  apply appendFacts (localFacts Profiles.Block378.accepted Empty378.covers)
  apply appendFacts (localFacts Profiles.Block379.accepted Block379.covers)
  apply appendFacts (localFacts Profiles.Block380.accepted Block380.covers)
  apply appendFacts (localFacts Profiles.Block381.accepted Block381.covers)
  apply appendFacts (localFacts Profiles.Block382.accepted Empty382.covers)
  apply appendFacts (localFacts Profiles.Block383.accepted Empty383.covers)
  apply appendFacts (localFacts Profiles.Block384.accepted Empty384.covers)
  apply appendFacts (localFacts Profiles.Block385.accepted Empty385.covers)
  apply appendFacts (localFacts Profiles.Block386.accepted Empty386.covers)
  apply appendFacts (localFacts Profiles.Block387.accepted Empty387.covers)
  apply appendFacts (localFacts Profiles.Block388.accepted Empty388.covers)
  exact localFacts Profiles.Block389.accepted Empty389.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family10.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family10.source.ears = 16) (sy : y.sum = Profiles.Family10.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family10.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory10

namespace DiskCovering.N24.B16.FanRoutes.Empty390
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block390.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block390.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty390

namespace DiskCovering.N24.B16.FanRoutes.Empty391
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block391.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block391.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty391

namespace DiskCovering.N24.B16.FanRoutes.Empty392
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block392.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block392.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty392

namespace DiskCovering.N24.B16.FanRoutes.Empty393
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block393.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block393.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty393

namespace DiskCovering.N24.B16.FanRoutes.Empty394
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block394.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block394.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty394

namespace DiskCovering.N24.B16.FanRoutes.Empty395
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block395.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block395.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty395

namespace DiskCovering.N24.B16.FanRoutes.Empty396
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block396.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block396.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty396

namespace DiskCovering.N24.B16.FanRoutes.Empty397
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block397.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block397.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty397

namespace DiskCovering.N24.B16.FanRoutes.Empty398
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block398.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block398.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty398

namespace DiskCovering.N24.B16.FanRoutes.Empty399
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block399.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block399.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty399

namespace DiskCovering.N24.B16.FanRoutes.Empty400
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block400.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block400.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty400

namespace DiskCovering.N24.B16.FanRoutes.Empty401
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block401.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block401.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty401

namespace DiskCovering.N24.B16.FanRoutes.Empty402
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block402.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block402.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty402

namespace DiskCovering.N24.B16.FanRoutes.Empty403
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block403.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block403.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty403

namespace DiskCovering.N24.B16.FanRoutes.Empty404
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block404.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block404.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty404

namespace DiskCovering.N24.B16.FanRoutes.Empty405
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block405.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block405.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty405

namespace DiskCovering.N24.B16.FanRoutes.Empty406
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block406.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block406.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty406

namespace DiskCovering.N24.B16.FanRoutes.Empty407
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block407.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block407.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty407

namespace DiskCovering.N24.B16.FanRoutes.Empty408
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block408.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block408.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty408

namespace DiskCovering.N24.B16.FanRoutes.Empty409
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block409.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block409.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty409

namespace DiskCovering.N24.B16.FanRoutes.Empty410
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block410.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block410.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty410

namespace DiskCovering.N24.B16.FanRoutes.Empty411
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block411.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block411.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty411

namespace DiskCovering.N24.B16.FanRoutes.Empty412
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block412.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block412.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty412

namespace DiskCovering.N24.B16.FanRoutes.Empty413
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block413.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block413.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty413

namespace DiskCovering.N24.B16.FanRoutes.Empty414
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block414.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block414.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty414

namespace DiskCovering.N24.B16.FanRoutes.Empty415
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block415.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block415.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty415

namespace DiskCovering.N24.B16.FanRoutes.Empty416
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block416.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block416.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty416

namespace DiskCovering.N24.B16.FanRoutes.Empty417
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block417.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block417.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty417

namespace DiskCovering.N24.B16.FanRoutes.Empty418
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block418.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block418.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty418

namespace DiskCovering.N24.B16.FanRoutes.Empty419
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block419.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block419.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty419

namespace DiskCovering.N24.B16.FanRoutes.Empty420
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block420.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block420.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty420

namespace DiskCovering.N24.B16.FanRoutes.Empty421
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block421.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block421.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty421

namespace DiskCovering.N24.B16.FanRoutes.Empty422
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block422.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block422.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty422

namespace DiskCovering.N24.B16.FanRoutes.Empty423
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block423.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block423.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty423

namespace DiskCovering.N24.B16.FanRoutes.Empty424
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block424.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block424.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty424

namespace DiskCovering.N24.B16.FanRoutes.Empty425
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block425.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block425.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty425

namespace DiskCovering.N24.B16.FanRoutes.Empty426
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block426.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block426.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty426

namespace DiskCovering.N24.B16.FanRoutes.Empty427
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block427.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block427.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty427

namespace DiskCovering.N24.B16.FanRoutes.Empty428
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block428.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block428.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty428

namespace DiskCovering.N24.B16.FanRoutes.Empty429
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block429.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block429.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty429

namespace DiskCovering.N24.B16.FanRoutes.Empty430
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block430.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block430.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty430

namespace DiskCovering.N24.B16.FanRoutes.Empty431
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block431.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block431.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty431

namespace DiskCovering.N24.B16.FanRoutes.Empty432
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block432.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block432.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty432

namespace DiskCovering.N24.B16.FanRoutes.Empty433
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block433.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block433.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty433

namespace DiskCovering.N24.B16.FanRoutes.Empty434
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block434.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block434.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty434

namespace DiskCovering.N24.B16.FanRoutes.Empty435
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block435.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block435.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty435

namespace DiskCovering.N24.B16.FanRoutes.Empty436
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block436.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block436.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty436

namespace DiskCovering.N24.B16.FanRoutes.Empty437
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block437.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block437.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty437

namespace DiskCovering.N24.B16.FanRoutes.Empty438
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block438.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block438.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty438

namespace DiskCovering.N24.B16.FanRoutes.Empty439
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block439.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block439.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty439

namespace DiskCovering.N24.B16.FanRoutes.Empty440
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block440.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block440.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty440

namespace DiskCovering.N24.B16.FanRoutes.Empty441
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block441.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block441.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty441

namespace DiskCovering.N24.B16.FanRoutes.Empty442
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block442.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block442.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty442

namespace DiskCovering.N24.B16.FanRoutes.Empty443
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block443.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block443.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty443

namespace DiskCovering.N24.B16.FanRoutes.Empty444
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block444.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block444.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty444

namespace DiskCovering.N24.B16.FanRoutes.Empty445
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block445.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block445.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty445

namespace DiskCovering.N24.B16.FanRoutes.Empty446
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block446.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block446.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty446

namespace DiskCovering.N24.B16.FanRoutes.Empty447
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block447.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block447.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty447

namespace DiskCovering.N24.B16.FanRoutes.Empty448
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block448.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block448.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty448

namespace DiskCovering.N24.B16.FanRoutes.Empty449
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block449.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block449.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty449

namespace DiskCovering.N24.B16.FanRoutes.Empty450
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block450.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block450.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty450

namespace DiskCovering.N24.B16.FanRoutes.Empty451
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block451.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block451.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty451

namespace DiskCovering.N24.B16.FanRoutes.Empty452
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block452.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block452.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty452

namespace DiskCovering.N24.B16.FanRoutes.Empty453
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block453.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block453.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty453

namespace DiskCovering.N24.B16.FanRoutes.Empty454
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block454.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block454.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty454

namespace DiskCovering.N24.B16.FanRoutes.Empty455
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block455.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block455.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty455

namespace DiskCovering.N24.B16.FanRoutes.Empty456
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block456.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block456.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty456

namespace DiskCovering.N24.B16.FanRoutes.Empty457
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block457.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block457.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty457

namespace DiskCovering.N24.B16.FanRoutes.Empty458
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block458.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block458.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty458

namespace DiskCovering.N24.B16.FanRoutes.Empty459
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block459.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block459.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty459

namespace DiskCovering.N24.B16.FanRoutes.Empty460
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block460.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block460.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty460

namespace DiskCovering.N24.B16.FanRoutes.Empty461
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block461.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block461.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty461

namespace DiskCovering.N24.B16.FanRoutes.Empty462
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block462.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block462.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty462

namespace DiskCovering.N24.B16.FanRoutes.Empty463
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block463.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block463.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty463

namespace DiskCovering.N24.B16.FanRoutes.Empty464
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block464.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block464.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty464

namespace DiskCovering.N24.B16.FanRoutes.Empty465
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block465.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block465.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty465

namespace DiskCovering.N24.B16.FanRoutes.Empty466
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block466.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block466.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty466

namespace DiskCovering.N24.B16.FanRoutes.Empty467
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block467.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block467.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty467

namespace DiskCovering.N24.B16.FanRoutes.Empty468
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block468.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block468.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty468

namespace DiskCovering.N24.B16.FanRoutes.Empty469
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block469.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block469.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty469

namespace DiskCovering.N24.B16.FanRoutes.Empty470
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block470.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block470.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty470

namespace DiskCovering.N24.B16.FanRoutes.Empty471
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block471.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block471.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty471

namespace DiskCovering.N24.B16.FanRoutes.Empty472
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block472.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block472.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty472

namespace DiskCovering.N24.B16.FanRoutes.Empty473
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block473.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block473.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty473

namespace DiskCovering.N24.B16.FanRoutes.Empty474
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block474.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block474.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty474

namespace DiskCovering.N24.B16.FanRoutes.Empty475
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block475.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block475.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty475

namespace DiskCovering.N24.B16.FanRoutes.Empty476
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block476.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block476.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty476

namespace DiskCovering.N24.B16.FanRoutes.Empty477
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block477.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block477.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty477

namespace DiskCovering.N24.B16.FanRoutes.Empty478
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block478.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block478.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty478

namespace DiskCovering.N24.B16.FanRoutes.Empty479
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block479.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block479.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty479

namespace DiskCovering.N24.B16.FanRoutes.Empty480
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block480.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block480.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty480

namespace DiskCovering.N24.B16.FanRoutes.Empty481
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block481.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block481.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty481

namespace DiskCovering.N24.B16.FanRoutes.Empty482
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block482.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block482.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty482

namespace DiskCovering.N24.B16.FanRoutes.Empty483
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block483.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block483.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty483

namespace DiskCovering.N24.B16.FanRoutes.Empty484
open RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block484.rows []=true := by native_decide
theorem covers (p : Profile.Row) (mem : p ∈ Profiles.Block484.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.B16.FanRoutes.Empty484

namespace DiskCovering.N24.B16.FanRoutes.Directory11
open ProfileDirectory
def rows := Profiles.Block390.rows ++
  Profiles.Block391.rows ++
  Profiles.Block392.rows ++
  Profiles.Block393.rows ++
  Profiles.Block394.rows ++
  Profiles.Block395.rows ++
  Profiles.Block396.rows ++
  Profiles.Block397.rows ++
  Profiles.Block398.rows ++
  Profiles.Block399.rows ++
  Profiles.Block400.rows ++
  Profiles.Block401.rows ++
  Profiles.Block402.rows ++
  Profiles.Block403.rows ++
  Profiles.Block404.rows ++
  Profiles.Block405.rows ++
  Profiles.Block406.rows ++
  Profiles.Block407.rows ++
  Profiles.Block408.rows ++
  Profiles.Block409.rows ++
  Profiles.Block410.rows ++
  Profiles.Block411.rows ++
  Profiles.Block412.rows ++
  Profiles.Block413.rows ++
  Profiles.Block414.rows ++
  Profiles.Block415.rows ++
  Profiles.Block416.rows ++
  Profiles.Block417.rows ++
  Profiles.Block418.rows ++
  Profiles.Block419.rows ++
  Profiles.Block420.rows ++
  Profiles.Block421.rows ++
  Profiles.Block422.rows ++
  Profiles.Block423.rows ++
  Profiles.Block424.rows ++
  Profiles.Block425.rows ++
  Profiles.Block426.rows ++
  Profiles.Block427.rows ++
  Profiles.Block428.rows ++
  Profiles.Block429.rows ++
  Profiles.Block430.rows ++
  Profiles.Block431.rows ++
  Profiles.Block432.rows ++
  Profiles.Block433.rows ++
  Profiles.Block434.rows ++
  Profiles.Block435.rows ++
  Profiles.Block436.rows ++
  Profiles.Block437.rows ++
  Profiles.Block438.rows ++
  Profiles.Block439.rows ++
  Profiles.Block440.rows ++
  Profiles.Block441.rows ++
  Profiles.Block442.rows ++
  Profiles.Block443.rows ++
  Profiles.Block444.rows ++
  Profiles.Block445.rows ++
  Profiles.Block446.rows ++
  Profiles.Block447.rows ++
  Profiles.Block448.rows ++
  Profiles.Block449.rows ++
  Profiles.Block450.rows ++
  Profiles.Block451.rows ++
  Profiles.Block452.rows ++
  Profiles.Block453.rows ++
  Profiles.Block454.rows ++
  Profiles.Block455.rows ++
  Profiles.Block456.rows ++
  Profiles.Block457.rows ++
  Profiles.Block458.rows ++
  Profiles.Block459.rows ++
  Profiles.Block460.rows ++
  Profiles.Block461.rows ++
  Profiles.Block462.rows ++
  Profiles.Block463.rows ++
  Profiles.Block464.rows ++
  Profiles.Block465.rows ++
  Profiles.Block466.rows ++
  Profiles.Block467.rows ++
  Profiles.Block468.rows ++
  Profiles.Block469.rows ++
  Profiles.Block470.rows ++
  Profiles.Block471.rows ++
  Profiles.Block472.rows ++
  Profiles.Block473.rows ++
  Profiles.Block474.rows ++
  Profiles.Block475.rows ++
  Profiles.Block476.rows ++
  Profiles.Block477.rows ++
  Profiles.Block478.rows ++
  Profiles.Block479.rows ++
  Profiles.Block480.rows ++
  Profiles.Block481.rows ++
  Profiles.Block482.rows ++
  Profiles.Block483.rows ++
  Profiles.Block484.rows
theorem facts : familyFacts Profiles.Family11.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block390.accepted Empty390.covers)
  apply appendFacts (localFacts Profiles.Block391.accepted Empty391.covers)
  apply appendFacts (localFacts Profiles.Block392.accepted Empty392.covers)
  apply appendFacts (localFacts Profiles.Block393.accepted Empty393.covers)
  apply appendFacts (localFacts Profiles.Block394.accepted Empty394.covers)
  apply appendFacts (localFacts Profiles.Block395.accepted Empty395.covers)
  apply appendFacts (localFacts Profiles.Block396.accepted Empty396.covers)
  apply appendFacts (localFacts Profiles.Block397.accepted Empty397.covers)
  apply appendFacts (localFacts Profiles.Block398.accepted Empty398.covers)
  apply appendFacts (localFacts Profiles.Block399.accepted Empty399.covers)
  apply appendFacts (localFacts Profiles.Block400.accepted Empty400.covers)
  apply appendFacts (localFacts Profiles.Block401.accepted Empty401.covers)
  apply appendFacts (localFacts Profiles.Block402.accepted Empty402.covers)
  apply appendFacts (localFacts Profiles.Block403.accepted Empty403.covers)
  apply appendFacts (localFacts Profiles.Block404.accepted Empty404.covers)
  apply appendFacts (localFacts Profiles.Block405.accepted Empty405.covers)
  apply appendFacts (localFacts Profiles.Block406.accepted Empty406.covers)
  apply appendFacts (localFacts Profiles.Block407.accepted Empty407.covers)
  apply appendFacts (localFacts Profiles.Block408.accepted Empty408.covers)
  apply appendFacts (localFacts Profiles.Block409.accepted Empty409.covers)
  apply appendFacts (localFacts Profiles.Block410.accepted Empty410.covers)
  apply appendFacts (localFacts Profiles.Block411.accepted Empty411.covers)
  apply appendFacts (localFacts Profiles.Block412.accepted Empty412.covers)
  apply appendFacts (localFacts Profiles.Block413.accepted Empty413.covers)
  apply appendFacts (localFacts Profiles.Block414.accepted Empty414.covers)
  apply appendFacts (localFacts Profiles.Block415.accepted Empty415.covers)
  apply appendFacts (localFacts Profiles.Block416.accepted Empty416.covers)
  apply appendFacts (localFacts Profiles.Block417.accepted Empty417.covers)
  apply appendFacts (localFacts Profiles.Block418.accepted Empty418.covers)
  apply appendFacts (localFacts Profiles.Block419.accepted Empty419.covers)
  apply appendFacts (localFacts Profiles.Block420.accepted Empty420.covers)
  apply appendFacts (localFacts Profiles.Block421.accepted Empty421.covers)
  apply appendFacts (localFacts Profiles.Block422.accepted Empty422.covers)
  apply appendFacts (localFacts Profiles.Block423.accepted Empty423.covers)
  apply appendFacts (localFacts Profiles.Block424.accepted Empty424.covers)
  apply appendFacts (localFacts Profiles.Block425.accepted Empty425.covers)
  apply appendFacts (localFacts Profiles.Block426.accepted Empty426.covers)
  apply appendFacts (localFacts Profiles.Block427.accepted Empty427.covers)
  apply appendFacts (localFacts Profiles.Block428.accepted Empty428.covers)
  apply appendFacts (localFacts Profiles.Block429.accepted Empty429.covers)
  apply appendFacts (localFacts Profiles.Block430.accepted Empty430.covers)
  apply appendFacts (localFacts Profiles.Block431.accepted Empty431.covers)
  apply appendFacts (localFacts Profiles.Block432.accepted Empty432.covers)
  apply appendFacts (localFacts Profiles.Block433.accepted Empty433.covers)
  apply appendFacts (localFacts Profiles.Block434.accepted Empty434.covers)
  apply appendFacts (localFacts Profiles.Block435.accepted Empty435.covers)
  apply appendFacts (localFacts Profiles.Block436.accepted Empty436.covers)
  apply appendFacts (localFacts Profiles.Block437.accepted Empty437.covers)
  apply appendFacts (localFacts Profiles.Block438.accepted Empty438.covers)
  apply appendFacts (localFacts Profiles.Block439.accepted Empty439.covers)
  apply appendFacts (localFacts Profiles.Block440.accepted Empty440.covers)
  apply appendFacts (localFacts Profiles.Block441.accepted Empty441.covers)
  apply appendFacts (localFacts Profiles.Block442.accepted Empty442.covers)
  apply appendFacts (localFacts Profiles.Block443.accepted Empty443.covers)
  apply appendFacts (localFacts Profiles.Block444.accepted Empty444.covers)
  apply appendFacts (localFacts Profiles.Block445.accepted Empty445.covers)
  apply appendFacts (localFacts Profiles.Block446.accepted Empty446.covers)
  apply appendFacts (localFacts Profiles.Block447.accepted Empty447.covers)
  apply appendFacts (localFacts Profiles.Block448.accepted Empty448.covers)
  apply appendFacts (localFacts Profiles.Block449.accepted Empty449.covers)
  apply appendFacts (localFacts Profiles.Block450.accepted Empty450.covers)
  apply appendFacts (localFacts Profiles.Block451.accepted Empty451.covers)
  apply appendFacts (localFacts Profiles.Block452.accepted Empty452.covers)
  apply appendFacts (localFacts Profiles.Block453.accepted Empty453.covers)
  apply appendFacts (localFacts Profiles.Block454.accepted Empty454.covers)
  apply appendFacts (localFacts Profiles.Block455.accepted Empty455.covers)
  apply appendFacts (localFacts Profiles.Block456.accepted Empty456.covers)
  apply appendFacts (localFacts Profiles.Block457.accepted Empty457.covers)
  apply appendFacts (localFacts Profiles.Block458.accepted Empty458.covers)
  apply appendFacts (localFacts Profiles.Block459.accepted Empty459.covers)
  apply appendFacts (localFacts Profiles.Block460.accepted Empty460.covers)
  apply appendFacts (localFacts Profiles.Block461.accepted Empty461.covers)
  apply appendFacts (localFacts Profiles.Block462.accepted Empty462.covers)
  apply appendFacts (localFacts Profiles.Block463.accepted Empty463.covers)
  apply appendFacts (localFacts Profiles.Block464.accepted Empty464.covers)
  apply appendFacts (localFacts Profiles.Block465.accepted Empty465.covers)
  apply appendFacts (localFacts Profiles.Block466.accepted Empty466.covers)
  apply appendFacts (localFacts Profiles.Block467.accepted Empty467.covers)
  apply appendFacts (localFacts Profiles.Block468.accepted Empty468.covers)
  apply appendFacts (localFacts Profiles.Block469.accepted Empty469.covers)
  apply appendFacts (localFacts Profiles.Block470.accepted Empty470.covers)
  apply appendFacts (localFacts Profiles.Block471.accepted Empty471.covers)
  apply appendFacts (localFacts Profiles.Block472.accepted Empty472.covers)
  apply appendFacts (localFacts Profiles.Block473.accepted Empty473.covers)
  apply appendFacts (localFacts Profiles.Block474.accepted Empty474.covers)
  apply appendFacts (localFacts Profiles.Block475.accepted Empty475.covers)
  apply appendFacts (localFacts Profiles.Block476.accepted Empty476.covers)
  apply appendFacts (localFacts Profiles.Block477.accepted Empty477.covers)
  apply appendFacts (localFacts Profiles.Block478.accepted Empty478.covers)
  apply appendFacts (localFacts Profiles.Block479.accepted Empty479.covers)
  apply appendFacts (localFacts Profiles.Block480.accepted Empty480.covers)
  apply appendFacts (localFacts Profiles.Block481.accepted Empty481.covers)
  apply appendFacts (localFacts Profiles.Block482.accepted Empty482.covers)
  apply appendFacts (localFacts Profiles.Block483.accepted Empty483.covers)
  exact localFacts Profiles.Block484.accepted Empty484.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family11.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family11.source.ears = 16) (sy : y.sum = Profiles.Family11.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family11.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.B16.FanRoutes.Directory11
