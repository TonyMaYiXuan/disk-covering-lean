module

public import DiskCovering.Exact.Certificate.CompactData
public import Mathlib.Data.Fin.VecNotation
public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N29.Lower.B16.K10.DiskAtlas
public import DiskCovering.N29.Lower.B16.K10.ChoiceKernel
public import DiskCovering.N29.Lower.B16.K10.ChoiceBlocks.Group00
public import DiskCovering.N29.Lower.B16.K10.ChoiceBlocks.Group01
public import DiskCovering.N29.Lower.B15.AreaSum
public import DiskCovering.N29.Lower.B16.K10.DiskModel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk

instance requiredDecidable (s : Complex) : Decidable (required s) := by
  unfold required Flag
  letI : Decidable (∀ e ∈ Catalog.skeleton s, atEdge s e = quota e) :=
    @Finset.decidableDforallFinset Face (Catalog.skeleton s)
      (fun e _ => atEdge s e = quota e) (fun _ _ => inferInstance)
  infer_instance
def search (s : Complex) (remaining : ℕ) : Bool :=
  match remaining with
  | 0 => !decide (required s) || located s
  | n+1=> !fits s || (branches s).all (fun f=>search (insert f s) n)

theorem search_sound {s g : Complex} (good : required g) (sub : s⊆g) (remaining : ℕ)
    (size : s.card+remaining=g.card) (run : search s remaining=true) : Matches g := by
  induction remaining generalizing s with
  | zero =>
    have same : s=g := Finset.eq_of_subset_of_card_le sub (by omega)
    subst g
    exact located_sound (by simpa [search,good] using run)
  | succ n ih =>
    have all : (branches s).all (fun f=>search (insert f s) n)=true := by simpa [search,always_fits good sub] using run
    obtain ⟨t,hit,m⟩:=has_branch good sub (by omega)
    obtain ⟨gm,sm⟩:=Finset.mem_sdiff.mp m
    exact ih (Finset.insert_subset_iff.mpr ⟨gm,sub⟩) (by rw [Finset.card_insert_of_notMem sm];omega)
      (List.all_eq_true.mp all t hit)

theorem all_original {g : Complex} (good : required g) (done : search ∅ 14=true) : Matches g :=
  search_sound good (Finset.empty_subset _) 14 (by simp [good.1]) done

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing
def packet : Exact.Certificate.CompactData.Payload := ⟨6608, "-1 0 0 0 @4,ao 2 x 1 @10,x @w,is 0 h 0 6 @10,w @w,k 0 8 0 4 @w,t c 0 4 0 e @10,a 0 18 0 0 0 19 @w,b h @1s,m 0 b 1 9 @o,k @k,g 0 e @14,12 @w,1s 0 0 0 3 @10,w @w,8 0 c @58,e 0 8 @5o,a 0 h 1 7 @18,c @c,50 4 k 0 2 4 l 0 2 4 m 0 2 0 1a @1c,a 0 8 0 2 @10,9 n @c,a @8,k 4 p @18,c 1 9 0 b @1c,u @s,1g 4 r 0 2 4 s @44,b t 0 2 0 1b @1g,a 0 c @4k,m 4 p @c0,b e @48,1y 4 x 0 2 1 @14,b 0 0 1 8 @18,o 1 1 @c,b 2 0 0 1 3 @14,m @k,7s 4 s @u4,a 4 l 1 9 0 e @ok,5e @w,7c 4 x @17c,y 4 t @18c,e 4 m @134,b 0 0 1 @18,c @c,24 4 r @hk,b k 1 9 0 c @164,16 0 8 @17c,12 0 h 1 5 @10,w @w,8k 2 x @1a8,2a @w,30 @1xc,4 0 j @1xg,a 0 j @1ok,f h @mw,i @1x8,4 0 9 @1wc,b b @1xo,e @1x8,c 4 2 1 1 4 @1fg,7 @1x0,g @1ws,8 0 j @1xo,n @1wk,f 0 9 @1c,8 @1sc,1q @1w4,w @1vs,o @1vo,2c @ao,1g 1 d 0 0 1 e @1s,7 5 0 5 1 f @w,f g 0 0 1 h @18,7 i @z,4 0 0 0 i 0 5 3 w @1uw,6 0 m 0 @ss,5 1 j @28,7 k @1s,e 0 3 @244,i 0 4 0 3 1 l @w,7 5 @250,e 1 m @8,7 n @1g,e @10,8 @2ec,w @h0,g 1 o 0 0 4 i 1 @2e8,5 0 1 0 4 4 h @c,6 @w,9 p 0 0 1 q @18,7 r 0 0 5 1 0 0 3 y 0 2 1 s @28,7 3 0 4 0 a 0 3 1 t @28,7 u @2k,a 2 14 1 @2k,9 @28,4 @2k,h v 0 0 1 w @s,7 12 0 0 5 2 0 0 0 d 0 3 1 x 0 0 0 f 0 3 0 g 0 3 1 y 0 0 5 3 0 0 1 z 0 0 5 4 @n8,5 @2ck,5 4 6 @17o,6 0 3 @k8,6 3 11 @24s,e 0 g @k0,f 3 @1xo,i 1 10 @g,f 11 @w,e 4 8 @1ag,e 3 15 @268,q 3 17 @270,16 0 d @h4,i @o,5 3 @1dk,12 1 12 0 0 1 13 @14,y 2 12 1 0 1 14 @14,6 0 4 @1g4,a 4 o 1 6 1 15 @1k,q 0 f @lk,j 16 @c,b 17 @1c,a 4 0 @2bg,b 1 0 2 0 h 1 @2w4,19 @yo,s @yk,h @6s,z @w,14 @13g,1c 4 6 0 5 4 8 @r0,6 @so,5 18 @28,a 1 19 0 0 1 @2n8,7 1 1b 0 0 5 @sl,4 i @18,7 @sg,7 @kb,4 @24,8 @1k,8 0 i @2s,f f 1 2 @2gx,4 @14,g 2 2 @k,j 3 0 0 4 4 @qg,a 2 4 @1k,a 4 14 0 0 2 5 @1s,6 5 6 0 0 5 7 0 0 4 3 0 2 0 2 @uy,4 0 4 2 6 0 0 2 7 0 0 0 6 0 4 2 8 @20,4 @x8,7 7 @19k,6 2 9 0 0 2 a 0 0 5 8 0 0 5 9 0 0 4 5 0 2 2 b 0 0 2 c 0 0 2 d 0 0 5 a 0 0 2 e 0 0 2 @zw,b 4 a 0 2 2 g @4k,e @o,5 d @2os,e 4 a 0 7 2 @10w,7 4 e 1 6 4 e 0 2 2 i @1k,e 2 j 0 0 4 @io,r @14,8 4 f @1lc,a 2 k 0 0 2 @110,7 @s,5 0 @3e4,a 2 m 0 0 2 n 0 0 2 o 0 0 5 b 0 0 4 g @13w,6 4 q 0 1 4 10 0 @100,9 2 p 0 0 2 q 0 0 5 c 0 0 5 d 0 0 4 j 0 2 2 r 0 0 2 @z0,7 @2g,5 @lk,b @1k,8 0 g 1 4 0 f 1 4 2 u @2c,5 2 2 v 0 0 2 w @t0,5 @2tc,p @o,1g 0 2 0 @3a0,5 2 y @g,e 0 6 @14k,e @c,10 2 12 @xc,y 0 i @34,6 @10,8 3 y 0 4 0 d @1cg,6 @4,k @1c,g 4 3 0 4 4 5 @1ps,a 4 g 0 4 4 j 0 4 4 q @1ok,i 0 3 1 @3i4,9 @c,4 4 d @g,6 @o,4 2 @13s,7 @10,c @1k,9 m @9w,6 @8,8 @4,1g @1w8,c @1w4,s @1vw,c @1vs,8 @3ss,8 @1fh,4 2 @j8,z @30,14 2 16 0 0 2 17 @1o4,6 2 @vg,b 2 19 0 0 2 1a 0 0 2 @vc,4 e 0 0 @1ns,8 3 @8z,5 @2w,b 4 0 3 3 @1g0,4 @1mo,7 3 @3a8,b 4 1 1 0 3 15 1 @1kg,5 3 11 @4kc,6 3 4 0 0 3 5 0 0 3 @ts,4 f 0 0 @1jo,4 3 7 @48,6 3 8 0 0 3 9 0 0 3 @t0,4 g 0 0 3 b @40,a @8,c 3 c @1c,7 1a @44,7 d 0 0 3 e @1gp,4 1 2 3 @1tk,b 3 @1w,4 h 0 0 3 @1tc,4 @1to,7 @1s,5 @1t0,7 3 k 0 0 3 l @yg,6 @2g,4 5 @1ug,4 j 0 0 5 k 0 0 5 l 0 0 4 17 0 0 3 m 0 0 5 m 0 0 4 18 0 0 3 n 0 0 3 @rg,4 n 0 0 5 @ro,4 p 0 0 5 @qw,4 @1ps,4 s 0 0 3 p 0 0 3 q 0 0 4 19 0 0 3 r 0 0 3 s 0 0 5 t 0 0 3 @4,4 u 0 0 5 u 0 0 3 v 0 0 5 @4,4 w 0 0 4 1a 0 0 5 x 0 0 5 @1oc,4 @1o8,4 10 0 0 5 11 0 0 5 12 0 0"⟩
attribute [irreducible] packet
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
abbrev Family := Fin 7
def word (e : Family) : List Nat := ![[0,2,1,1,2,2,2,2,2,2],
  [0,2,2,1,2,1,2,2,1,3],
  [0,2,2,1,2,2,1,2,1,3],
  [0,2,2,2,1,2,1,2,1,3],
  [1,1,2,1,2,1,2,1,3,2],
  [1,1,2,1,2,1,3,1,2,2],
  [1,1,2,1,2,2,1,3,1,2]] e
def high0 : Exact.Certificate.CompactData.Payload := ⟨400, "2 5 15 4 2 5 14 2 0 @1,7 2 5 14 4 2 5 15 2 1 7 9 @c,5 1 6 8 0 2 5 13 4 1 5 7 0 @18,4 1 4 6 0 @4,4 @10,5 @k,5 13 2 @10,6 14 @1g,7 13 4 @k,4 @28,a 19 2 @20,5 @s,7 @28,6 15 @28,7 18 3 @28,a 13 @28,7 14 @28,7 15 @1g,9 2 5 17 1 @2g,6 16 5 @4g,6 @4k,5 @30,8 @8,b @5o,5 @5g,4 0 2 5 16 @54,4 0 2 5 17 @s,b @1g,8 @20,c @2c,4 @50,4 @28,c @7o,4 @2g,4 @1w,4 @28,g @s,8 @1g,8 @8w,6 @3w,7 @6k,5 @8w,4 @4g,6 @98,4 @4g,o @10,4 @20,5 @8,7 @1w,4 15 0"⟩
attribute [irreducible] high0
def high1 : Exact.Certificate.CompactData.Payload := ⟨400, "2 5 1a 4 2 5 1b 2 0 @1,7 2 5 1b 4 2 5 1a 2 1 7 9 @c,6 6 3 0 2 6 8 2 2 6 0 @o,4 4 2 6 9 5 2 6 9 3 @10,4 2 6 0 2 2 6 8 @10,6 5 1b @1g,6 6 6 0 2 6 b 1 @28,9 6 a 2 @2c,4 @s,6 7 @20,b 2 0 2 6 1 0 @20,a 1 0 @k,5 5 1b 2 @28,6 1a @1g,6 @38,5 @3g,4 @3w,4 4 5 @4g,6 @4k,5 @4s,8 @10,6 5 1b @8,b 1b 0 2 6 4 @8,7 @5w,4 @10,8 @1g,7 @20,c @2c,9 @10,c @28,7 @1w,8 @c,d @10,c @3g,9 2 2 6 5 0 2 6 5 1 @4c,7 2 @4g,d @3o,5 @4g,f @10,5 @4g,c 1b @1g,5"⟩
attribute [irreducible] high1
def high2 : Exact.Certificate.CompactData.Payload := ⟨400, "2 6 g 0 2 6 c 4 0 @1,7 2 6 c 2 @k,4 1 7 9 0 2 6 e 4 2 6 d 4 2 6 i @10,5 2 6 f 0 2 6 j @4,7 @c,4 @18,4 @s,4 d 2 2 6 e 2 @1g,6 @c,4 d @28,b n @s,4 4 @28,6 h @20,7 @28,4 l 5 @28,a @38,4 @2k,4 @20,6 2 6 m 4 @18,4 @3o,6 @4g,6 @3w,a @44,4 @48,8 c @48,7 @8,8 d @50,4 @4,7 @c,8 @10,4 g @18,b @20,k @6g,4 @20,c @2g,4 @1w,c @28,g @38,c @4g,8 @6w,6 @8w,8 2 6 k 2 @4g,6 @4o,c @4g,g @a4,4 @10,5 @18,7 k 4"⟩
attribute [irreducible] high2
def high3 : Exact.Certificate.CompactData.Payload := ⟨400, "2 6 t 0 2 6 x 0 @1,8 @c,4 @k,4 1 7 9 0 1 1 3 0 2 6 o 4 2 6 r 0 2 6 q 0 2 6 s 0 2 6 p @4,7 @c,4 @k,4 @s,4 o 2 @18,4 @1g,4 @c,4 @1g,4 @28,a 11 2 2 6 z @28,b w @1g,7 10 5 @28,6 v @4,7 @2k,4 @1o,4 @30,4 w @3g,5 @28,6 @4g,4 @3o,4 q 4 @3w,6 p @4,7 @k,c o @4g,7 @8,4 @4g,8 @k,c t 4 2 6 u 0 2 6 u @20,v @10,8 @28,w @20,4 @28,4 @7w,4 @8w,6 @6w,8 @8w,8 2 6 y 2 @10,a @4g,w @8k,4 @4g,4 y 4"⟩
attribute [irreducible] high3
def high4 : Exact.Certificate.CompactData.Payload := ⟨400, "2 6 12 4 1 0 8 0 2 6 15 @4,5 @c,6 12 2 1 7 9 0 2 6 1a 0 1 6 @s,4 16 0 2 6 14 @o,4 4 2 6 13 0 @4,6 12 2 @k,6 16 @10,7 1a 0 @1g,6 17 @1w,6 7 0 2 @20,5 @2k,5 17 @s,6 7 1 2 @28,6 @20,4 19 0 2 6 18 @20,6 7 3 5 @c,6 19 0 2 7 2 1 @10,8 @3o,6 @38,4 16 4 2 6 14 4 @4k,6 13 @3o,4 4 2 6 12 @44,4 @8,7 @48,4 @4g,g 15 @k,7 @58,4 @10,8 @1g,8 1b @20,b @c,4 @20,c @28,c 1b @6o,b @c,4 @78,8 @18,g @28,4 @8w,6 @2k,6 @7w,4 @4g,4 1a @3g,7 @8w,u @18,c"⟩
attribute [irreducible] high4
def high5 : Exact.Certificate.CompactData.Payload := ⟨400, "2 7 4 4 2 7 6 0 2 7 7 @4,7 @c,4 4 2 2 7 8 0 2 7 d 0 1 6 @8,4 e 0 2 7 5 @o,4 4 1 4 6 0 @4,4 @10,6 @k,4 e @10,7 d 0 @1g,6 9 0 2 7 c 0 2 7 g 2 @20,6 @c,4 @k,4 @28,4 h 2 @28,6 @38,4 b 0 2 7 a @24,5 @28,6 a 0 @k,6 i 1 @10,a @18,8 @4g,4 5 4 @4g,a f 4 2 7 4 @k,7 @8,4 @5g,4 @4g,6 2 7 f @5g,4 @18,4 @k,7 @c,4 @10,8 @1g,8 @6o,g @20,c @28,c @20,8 @24,4 @2c,4 @2s,8 @18,g @8w,k @4g,4 @7o,4 @4g,4 @8w,a @4g,6 @4k,4 @8w,a @18,c"⟩
attribute [irreducible] high5
def high6 : Exact.Certificate.CompactData.Payload := ⟨400, "2 7 t 0 2 7 j 2 2 7 s 0 @4,6 j 4 @k,4 1 7 9 @c,7 m 0 2 7 k 0 1 5 7 0 2 7 l 0 2 7 n @4,7 l @k,7 k 0 @10,6 j 2 @1g,6 w 0 2 7 r @20,7 v 1 @c,8 @28,6 o 0 2 7 q 0 2 7 x 2 @28,6 p @28,b p @2s,7 @3w,4 @10,4 o @3o,7 m 4 2 7 k 4 @48,6 l @8,7 @c,c @s,4 @3o,4 j @4g,7 @8,4 @c,c @4g,8 u 4 2 7 u @48,7 @20,o @30,4 @6o,6 @28,y @48,8 @8w,m @30,a @28,14 @as,4 u 0"⟩
attribute [irreducible] high6
def plans (e : Family) : Array Int := (![high0,high1,high2,high3,high4,high5,high6] e).decode.getD #[]
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
abbrev Family := Fin 33
def wordArray : Array (List Nat) := #[[0,2,1,2,1,2,2,2,2,2],
  [0,2,1,2,2,1,2,2,2,2],
  [0,2,1,2,2,2,1,2,2,2],
  [0,2,1,2,2,2,2,1,2,2],
  [0,2,1,2,2,2,2,2,1,2],
  [0,2,2,1,1,2,2,2,2,2],
  [0,2,2,1,2,1,2,2,2,2],
  [0,2,2,1,2,2,1,2,2,2],
  [0,2,2,1,2,2,2,1,2,2],
  [0,2,2,2,1,1,2,2,2,2],
  [0,2,2,2,1,2,1,2,2,2],
  [1,1,1,2,1,2,2,2,2,2],
  [1,1,1,2,2,1,2,2,2,2],
  [1,1,1,2,2,2,1,2,2,2],
  [1,1,2,1,1,2,2,2,2,2],
  [1,1,2,1,2,1,2,1,2,3],
  [1,1,2,1,2,1,2,2,1,3],
  [1,1,2,1,2,1,2,2,2,2],
  [1,1,2,1,2,2,1,2,1,3],
  [1,1,2,1,2,2,1,2,2,2],
  [1,1,2,1,2,2,2,1,1,3],
  [1,1,2,1,2,2,2,1,2,2],
  [1,1,2,1,2,2,2,2,1,2],
  [1,1,2,1,3,1,2,1,2,2],
  [1,1,2,2,1,1,2,2,2,2],
  [1,1,2,2,1,2,1,2,1,3],
  [1,1,2,2,1,2,1,2,2,2],
  [1,1,2,2,1,2,2,1,2,2],
  [1,1,2,2,2,1,1,2,2,2],
  [1,2,1,2,1,2,1,2,1,3],
  [1,2,1,2,1,2,1,2,2,2],
  [1,2,1,2,1,2,2,1,2,2],
  [1,2,1,2,2,1,2,1,2,2]]
def word (e : Family) : List Nat := wordArray[e.val]'(by exact e.isLt)
def bandArray : Array ℚ := #[119/100, 119/100, 119/100, 119/100, 119/100, 3/4, 119/100, 119/100, 119/100, 3/4, 119/100, 3/4, 3/4, 3/4, 119/100, 3/4, 3/4, 3/2, 3/4, 3/2, 3/4, 3/2, 3/2, 3/4, 119/100, 3/4, 3/2, 119/100, 119/100, 119/100, 2, 2, 2]
def band (e : Family) : ℚ := bandArray[e.val]'(by exact e.isLt)
def addresses : Exact.Certificate.CompactData.Payload := ⟨1953, "x 1h aa -1 @1,y ab -1 -1 -1 a 4 ac 8 ad g ae w af e8 ag ah f 1j aw @u,b @8,o ax -1 -1 -1 c 4 ay 8 az g b0 w b1 1s b2 e8 b3 b4 f 1j bj @w,b @8,o bk @1k,5 bl 8 bm w bn 1s bo 3k bp e8 bq br h 1j c8 @w,b @8,g c9 @c,7 ca @34,5 cb 8 cc 1s cd 3k ce 74 cf e8 cg ch e 1h cv @10,7 @7,k cw -1 -1 -1 cx -1 -1 -1 cy @66,5 cz 8 d0 3k d1 74 d2 ea d3 d4 g 1j dk @12,b @8,s c 2 dl 4 dm 8 dn g do w dp e8 dq dr b 1j e2 @s,b @8,s c 4 e3 8 e4 g e5 w e6 1s e7 e8 e8 e9 j 1n es @s,b @8,s g 2 et 4 eu 8 ev g ew w ex 1s ey 3k ez e8 f0 f1 c 1n fd @w,b @8,g fe @c,b g 2 ff 4 fg 8 fh g fi 1s fj 3k fk 74 fl e8 fm fn b 1j @v,b @8,t c 2 fy 8 fz g g0 w g1 1s g2 e8 g3 g4 b 1l @r,b @8,t e 2 gf 8 gg g gh w gi 1s gj 3k gk e8 gl gm l 1l h7 -1 -1 -1 h8 @y,b @8,k h9 @1m,4 1 ha 2 hb 4 hc 8 hd g he w hf e8 hg hh 9 1n hq @y,b @8,o hr @84,4 1 hs 2 ht 4 hu 8 hv g hw w hx 1s hy e8 hz i0 9 1n i9 @10,b @8,o ia @1o,5 ib 2 ic 4 id 8 ie w if 1s ig 3k ih e8 ii ij e 1l ix -1 -1 -1 iy @14,b @8,o e 1 iz 2 j0 4 j1 8 j2 g j3 w j4 e8 j5 j6 d 1n jj @u,b @8,s g 1 jk 2 jl 4 jm 8 jn g jo w jp 1s jq 3k jr js 5 1p jx @w,b @8,s i 1 jy 2 jz 4 k0 8 k1 g k2 w k3 1s k4 3k k5 e8 k6 k7 6 1l kd @y,b @8,s e 1 ke 2 kf 8 kg w kh 1s ki e8 kj k kk kl 15 1p lq @u,b @8,s i 1 lr 2 ls 4 lt 8 lu g lv w lw 1s lx 3k ly e8 lz m0 a 1n ma @y,b @8,s g 1 mb 2 mc 8 md g me w mf 1s mg 3k mh e8 mi mj w 1p nf @w,b @8,s i 1 ng 2 nh 4 ni 8 nj g nk 1s nl 3k nm 74 nn e8 no np 5 1n nu @y,b @8,s g 1 nv 2 nw 8 nx g ny 1s nz 3k o0 74 o1 e8 o2 o3 w 1l oz @w,b @8,k p0 @c,7 e 1 p1 2 p2 8 p3 g p4 3k p5 74 p6 ec p7 p8 14 1n qc @y,7 @7,w g 1 qd 2 qe 4 qf g qg 1s qh 3k qi 74 qj e8 qk ql 5 1n @v,b @8,t g 1 qq 2 qr 4 qs 8 qt g qu w qv 1s qw e8 qx qy g 1p @v,b @8,t i 1 re 2 rf 4 rg 8 rh g ri w rj 1s rk 3k rl e8 rm rn 6 @3e,17 rt 2 ru 4 rv 8 rw g rx 1s ry 3k rz e8 s0 s1 10 1r @v,b @8,t k 1 t1 2 t2 4 t3 8 t4 g t5 w t6 1s t7 3k t8 74 t9 e8 ta tb k @6u,17 tv 2 tw 4 tx g ty w tz 1s u0 3k u1 e8 u2 u3 i @8i,16 2 ul 4 um 8 un g uo w up 1s uq 3k ur e8 us ut @8i,18 v9 4 va g vb 1s vc 3k vd e8 ve a vf y vg 14 vh vi 1j @a8,17 x1 4 x2 g x3 w x4 1s x5 3k x6 74 x7 e8 x8 a x9 xa 19 @by,17 yj 4 yk 8 yl g ym w yn 3k yo 74 yp e8 yq 1u yr ys 18"⟩
attribute [irreducible] addresses
def book : Array (List Int) := ((Exact.Certificate.CompactData.parse addresses (Exact.Certificate.CompactData.readList (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readInt))).getD []).toArray
def address (n : Int) : Option DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice :=
  if h : 0≤n ∧ n.toNat/48<blockCount then some ⟨0,[],0,⟨n.toNat/48,h.2⟩,n.toNat%48⟩ else none
def capRow (e : Family) (j : Fin 10) (mode : Fin 4) : Option DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice :=
  address ((book.getD e.val []).getD (4*j.val+mode.val) (-1))
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices
open scoped BigOperators
abbrev Exterior := Fin 40
def wordArray : Array (List Nat) := #[ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block000.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block001.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block002.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block003.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block004.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block005.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block006.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block007.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block008.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block009.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block010.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block011.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block012.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block013.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block014.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block015.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block016.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block017.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block018.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block019.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block020.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block021.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block022.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block023.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block024.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block025.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block026.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block027.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block028.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block029.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block030.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block031.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block032.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block033.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block034.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block035.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block036.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block037.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block038.word,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block039.word]
def word (e : Exterior) : List Nat := wordArray[e.val]'(by exact e.isLt)
def payloadArray : Array DiskCovering.Exact.Certificate.CompactStream.Payload := #[ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block000.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block001.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block002.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block003.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block004.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block005.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block006.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block007.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block008.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block009.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block010.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block011.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block012.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block013.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block014.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block015.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block016.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block017.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block018.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block019.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block020.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block021.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block022.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block023.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block024.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block025.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block026.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block027.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block028.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block029.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block030.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block031.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block032.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block033.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block034.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block035.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block036.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block037.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block038.payload,
  ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block039.payload]
def payload (e : Exterior) : DiskCovering.Exact.Certificate.CompactStream.Payload := payloadArray[e.val]'(by exact e.isLt)
def sizeArray : Array Nat := #[40,375,375,375,375,510,220,49,375,49,240,240,220,46,240,220,220,220,240,220,46,220,1090,49,220,775,49,220,775,1090,220,240,220,775,240,240,240,1499,1166,1166]
def size (e : Exterior) : Nat := sizeArray[e.val]'(by exact e.isLt)
theorem checks (e : Exterior) : checkChoices (word e) (payload e) (size e) = true :=
  match e with
  | ⟨0, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block000.checked
  | ⟨1, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block001.checked
  | ⟨2, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block002.checked
  | ⟨3, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block003.checked
  | ⟨4, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block004.checked
  | ⟨5, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block005.checked
  | ⟨6, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block006.checked
  | ⟨7, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block007.checked
  | ⟨8, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block008.checked
  | ⟨9, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block009.checked
  | ⟨10, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block010.checked
  | ⟨11, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block011.checked
  | ⟨12, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block012.checked
  | ⟨13, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block013.checked
  | ⟨14, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block014.checked
  | ⟨15, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block015.checked
  | ⟨16, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block016.checked
  | ⟨17, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block017.checked
  | ⟨18, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block018.checked
  | ⟨19, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block019.checked
  | ⟨20, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block020.checked
  | ⟨21, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block021.checked
  | ⟨22, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block022.checked
  | ⟨23, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block023.checked
  | ⟨24, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block024.checked
  | ⟨25, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block025.checked
  | ⟨26, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block026.checked
  | ⟨27, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block027.checked
  | ⟨28, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block028.checked
  | ⟨29, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block029.checked
  | ⟨30, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block030.checked
  | ⟨31, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block031.checked
  | ⟨32, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block032.checked
  | ⟨33, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block033.checked
  | ⟨34, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block034.checked
  | ⟨35, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block035.checked
  | ⟨36, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block036.checked
  | ⟨37, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block037.checked
  | ⟨38, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block038.checked
  | ⟨39, _⟩ => ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block039.checked
  | ⟨i + 40, h⟩ => (by omega : False).elim
theorem count : ∑ e : Exterior, size e = 15389 := by decide +kernel

theorem assignment {e : Exterior} {choices : List Choice} (decoded : DiskCovering.Exact.Certificate.CompactStream.parse (payload e) (DiskCovering.Exact.Certificate.CompactStream.readList readChoice) = some choices)
    {c : Choice} (mem : c ∈ choices) : Covered (word e) c := witnessed (checks e) decoded mem
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
open DiskCovering.N29.Lower.Classification.EightPrice B15.Classification.FifteenArea
noncomputable section

def rule (full : Bool) : B15.Classification.FifteenArea.Tariff := if full then rule0 else rule1
def edges (full : Bool) : DiskCovering.N29.Lower.Classification.NinePair.Tariff := if full then edges0 else edges1

/-- Every further positive edge after the first two is carried by its actual
witness. This estimate has no upper bound on its owner's multiplicity. -/
private theorem marginal (full : Bool) {v δ x W : ℝ}
    (domain : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q)
    (hδ : 0≤δ ∧ δ≤82/100) (F : Face x W v δ) :
    ((rule full).g:ℝ)*δ/2-x^2*Real.sin δ/2≤((rule full).fee:ℝ) := by
  have Wlo : 251/100≤W := by
    have h := domain.1
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q] at h
    linarith only [h,F.2.1]
  have h2 := pow_le_pow_left₀ (by linarith only [hδ.1] : 0≤δ/2)
    (by linarith only [hδ.2] : δ/2≤41/100) 2
  have co : (91/100:ℝ)≤Real.cos (δ/2) := by
    linarith only [h2,Real.one_sub_sq_div_two_le_cos (x:=δ/2)]
  have Wc := mul_le_mul Wlo co (by norm_num) (by linarith only [Wlo] : 0≤W)
  have wall : (W*Real.cos (δ/2)-x)^2≤1 := by
    nlinarith only [F.2.2,sq_nonneg (W*Real.sin (δ/2))]
  have xlo : 5/4≤x := by
    have h : W*Real.cos (δ/2)-x≤1 := by nlinarith only [wall,sq_nonneg (W*Real.cos (δ/2)-x-1)]
    linarith only [Wc,h]
  have δsq := pow_le_pow_left₀ hδ.1 hδ.2 2
  have cube := mul_le_mul_of_nonneg_right δsq hδ.1
  have si : 22/25*δ≤Real.sin δ := by
    nlinarith only [cube,Real.sin_ge_sub_cube hδ.1,hδ.1]
  have product := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/4) xlo 2)
    si (mul_nonneg (by norm_num : (0:ℝ)≤22/25) hδ.1) (sq_nonneg x)
  cases full <;> norm_num [rule,rule0,rule1] <;> linarith only [product,hδ.2]

theorem supports (full : Bool) : Supports (rule full) 10 := by
  intro m mpos _ v dom
  let T := edges full
  let R := rule full
  have C : 0≤(R.c:ℝ) := by cases full <;> norm_num [R,rule,rule0,rule1]
  have A : 0≤T.η := by cases full <;> norm_num [T,edges,edges0,edges1]
  have K : 0≤T.k := by cases full <;> norm_num [T,edges,edges0,edges1]
  have G : T.k≤T.g := by cases full <;> norm_num [T,edges,edges0,edges1]
  have V : Exact.Interval.Contains vDomain v := by simpa [vDomain,Exact.Interval.Contains] using dom
  have D {δ : ℝ} (hδ : 0≤δ ∧ δ≤82/100) : Exact.Interval.Contains dDomain δ := by
    norm_num [dDomain,Exact.Interval.Contains] at hδ ⊢
    exact hδ
  by_cases one : m=1
  · subst m
    refine ⟨R.c,Real.arcsin (2/v),le_rfl,C,le_rfl,?_⟩
    intro x W δ hδ F
    have ck : run T.single vDomain dDomain 24=true := by
      cases full
      · change run edges1.single vDomain dDomain 24 = true
        exact single1
      · change run edges0.single vDomain dDomain 24 = true
        exact single0
    have h := run_sound (P:=T.single) (K.trans G) A 24 ck V (D hδ) F
    unfold DiskCovering.N29.Lower.Classification.EightPrice.Price.Charge at h
    cases full <;> norm_num [T,R,rule,edges,edges0,edges1,rule0,rule1,
      DiskCovering.N29.Lower.Classification.NinePair.Tariff.single,footprintCap] at h ⊢ <;> linarith only [h]
  · refine ⟨0,Real.arcsin (2/v),le_rfl,le_rfl,C,?_⟩
    intro x W δ hδ F
    have ck : DiskCovering.N29.Lower.Classification.NinePair.pairRun T vDomain dDomain 24=true := by
      cases full
      · change DiskCovering.N29.Lower.Classification.NinePair.pairRun edges1 vDomain dDomain 24 = true
        exact pair1
      · change DiskCovering.N29.Lower.Classification.NinePair.pairRun edges0 vDomain dDomain 24 = true
        exact pair0
    have h := DiskCovering.N29.Lower.Classification.NinePair.pairRun_sound G K A 24 ck V (D hδ) F
    unfold DiskCovering.N29.Lower.Classification.NinePair.DoubleCharge at h
    have pair : (R.p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v+
        2*((R.g:ℝ)*δ/2-x^2*Real.sin δ/2)+(R.c:ℝ)*Real.arcsin (2/v) ≤
        (R.p:ℝ)*footprintCap+2*R.fee := by
      cases full <;> norm_num [R,T,rule,edges,rule0,rule1,edges0,edges1,footprintCap] at h ⊢ <;>
        linarith only [h]
    have mult : (2:ℝ)≤(m:ℝ) := by exact_mod_cast (show 2≤m by omega)
    have tail := mul_le_mul_of_nonneg_left (marginal full dom hδ F) (sub_nonneg.mpr mult)
    change ((R.p:ℝ)*_+(m:ℝ)*(((R.g:ℝ)+0)*δ/2-_)+((R.c:ℝ)-0)*_)≤(R.p:ℝ)*_+_*R.fee
    simp only [add_zero,sub_zero]
    change (_*( (R.g:ℝ)*δ/2-x^2*Real.sin δ/2)≤_*(R.fee:ℝ)) at tail
    linarith only [tail,pair]

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenTen
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
def packet : Exact.Certificate.CompactData.Payload := ⟨7476, "!_mbFL7S6AgQGBQYFBQUEBgUHBQgGCAUHBggGCAYIBgcHCggICAkICAcIBwgICAgJCAkJCgoLCQoKDAsLCgoKCgoJCwwJCwoKCgoJCgoLCgoLCQkKCQoACgoMCwsMCgoAAAAAAAAAAAAMAAALDAwMDAALCwoLDAwLDAsLAAwLAAsADAsAAAAACQoICgkJBwoGCQkJCgoICQgJBwkICgcJCAkICQgJCAoICAgJCAkICgcJCAkJCQkJCAkHCQgJCQoICQgJCAkICQkKCAkHCQgJCQoJCggKCQkICggKCAkICQgKCAkICQgLCQkICQcJCAoJCQkKBwkICgkKCQsICQcJCQkJCggJCQnzL5YACqPmFujZpopQAJY1ZbkvcLeG8BmqS2KAYVVwYAX2BhvwxjWJ0U1BanmFuzZBrE98eIN8ioPZPYHiGzwBBqQ8CKkMJqpPmFAGf_iYZRqJqKW-PEHDdqGtmsXDLMRs1qC-OGMUAq_eSGYW6M3pQ7iNLNhEHHKAAaE56aslaeySgHE58yiDMLdu0pK8yIhIEvtWbmWUAy6pITDbggAjbkDERtyZwI_XrG4-5y26owAGEVvXLBFR_5S2J4pZVrz2u9a8-g35gCrKCucsGWi6WDHHuEP3rCbwDQyYRWbYiobekDDRUFmFAbVcfWDERUwL7Aw399gYc_dcvDn8ZnPkxjO-KSvMnxZoLrl4c_eHVyl5qVWalrrSGG9suSMZW2XfXpwvdspvxkblct7tlJ_Izu1ycQ47tcAd3S4VyPYnAiDfHAAAIO5XCuTql5sOQcOTz5lEa4XAE7tc_J58yihSF4HKOF7ucvOZdUkIxkb5c97ucvODdLj-w10vAjduzcyDhe7VQYRU2Cxb3aqHgrkrjDwVygEofZnQwixjXRgt7dhPshFR7LFie3t2E_rmso4ZvN6dCbQBdo0B83m9OhHQBXp0E6Ebt2blYIBVlZ4pG_wXLGNjM7A4RXahy8KSMYbwp744VxvXYALLYzbfBKFcjSHCINeikd8JQrkaM4BZCbqEYqygGM1lEG2MFemoYl9qzc3A-4WMYBjHHvlHSPglddgJDOlLGNjDwTp0o90pfAYDZJwxDagj7CKHwcV9P_Ksb3VyxBxUw3NecK416ZiKUAyE6MMZGtYVvFjcVc8eYiWj_gIxpIt3CxucgOyzRBjDCbsznAAzGqM3wPmb44ZA2D4nwINJfUeEULGuy85Ls_C_ilAJYjtVwumdusEWhzp7i3uHU54MRGef3FvcOyeuwFaz7RMY1F4oXbPinAO8-Nmrl5G6Yb5zAZisdc8cfgSzDVjMDSDbEINaNJNRjAEe3YR0ihMR1STUe3YCONemGTGM5Sj9DA0pOQk3OSAQtYQMxWsIWOPKRnS9aqfQ_hIExr4SHCOOCn2qLWECY3rCFjjlJ06x-Jz5lFD8UM1XtB3h3CxMwo_DNK-FcLlGeJFKjTrEtmaLfTZKo6t9NzUo4RJsARrUs72bPWyeLBVvptiSeILyqdHgKqnC8RTkCrNpQAeAU2om5rB4bztqfuIhzUo_wduzcjG_9HmERr1gAemyGQaKs_j7HLbspsAChs1Eqjqs1MSTxBtHKcM1P4KGoC8RUTgR5sADB4b04bbpa0o3b-bsTyj96ym7hP8musolUdXWUxJPEGQ1StcsivtUeScN-zkLN_pT01MSjxBumdORz0mteuF4i0I1KUSqPBlKCSb5V28lRKo7OSqalHj7nLb5CIYXbkMbd_Oh1pGxnZfas3MObodS_CQ3qX74_etefQY40z-YW6MFtbvTiKgcJ--sT21u9OD_MOgmpC7g1I8Wa8S2t3pyJzOnOROZ06HTqH3yqxH47Yg4j-alH71hN1ikWbTOI_HZLDXIHZLBXDSufW_GvWDHR9b-alHuuXhz9gnOt4L8a9ZNSGKjNfhfmr1gCf1pyRjK1p5zkKDB8Mh0ABGtOfB8Mh1VSzFPNcpQS7PwuNfEc8uz8Lia44VyKka481iKC92OXnEfMcsUoGUbZnGpTszk6CkbM4A5XnH7mh3YhkoslhpxrzjtFhzzOzPPZSgAKzi1iwXRm_tOPUamrE8o8QeojjLOSTjyFhz6eOcgdhNes1Xvx450vNzkk8QeyoL3bKVnR4k4bUtjn2fpOEwdWu7gHT7zbEo8Qe4mE5rRTqG5uUcO8oJe-N7q4XYzJ4kvfDdLFwy16vobJmqNt2zU6r5_CmHJp37PBWTfv0XSwYiOFOkCSbNOTUPx07c_y2yVR2eW2O1Ejz9H9iRjIjin-1DtxJWPx-ko91tX0lLILhI7zZtSuSvfm5rrXAcCQjgOD9QniDYP4fzTo06e2JAsmaZF2RmmHWzs3FKETmS1o6OqsjqzrN04Ehn7Z1FWgm4fudKdAE9GdVYsACdkxN3T8ArZPFgq1Ahlm17I_c0zqBB-m4OAK3Zwyx3Zwx2sCaDBR67cg58sao48CcTgTRMJ-bCFVSrfHT4wY6cKam8R-AVch5Y10c3DoC1n0JR-weA4PAOGKO8XPg8N502nZRtGTy7PwuJ8Yf2HlHDoNWyzmLPDenHFnjc4Z-pc4j5ONPTsk4ZT8ArpKQV7rg3px2jpvsEH49VDlUlP2TzEo4dZ-bhHYsZP3ZwE_I4SXvh4SxcMteraOhLHjGPjcN52f1Lo9Y7WpdDsNa1drVujfHNq3Z2ScOy_AMuQ8sbmtsAGLjsohjXQJ4JR4g5j8AjSUt8t0cg48t0pw7jUZaDgujqps3cdm8XHZl9qzc8CMwpt46jMKEhnhTw6mcJp2mbUrNQNmUc8GOjPFCI0z3V2fYGYuO4EaliUcKtpP9HMDxAkIwPEJYnHuvwrPy1A7JxiScK1oe6Lm6m0xYLEo8QY1RCTy5sgVyPQVFgj94s4cEK-phDrlMBHmIsGfqWVvoJZBcROogsSTxBsfGhmxp08k4WQ_Os76I87xDd5cLSoozTJ08o4WqfOZ2HiDVNDFpSxBtqmjHkqKEdoXlFwi1w8VYcVgsgvcV-2cj7HLb3DQAGG195AuUbChJFKbiNHrOfQXCIaulPhcoraGBFLFLE6vTnI3bs_EuR_U-jGAIm2Nz5wuWNyjY0L6KWJtnpwfXfXjQBcFVqs4HYRrZsM1PXZCSMI3QoSX3QN0KQOwjszRc03gM2eUcOUb1H2EUAvrIezPkDsI2k0GanvpDERSkjGNTI678OwjESfNNYnNlKKcMg1asqIQOwiIQM1qIQMpFK10Vg7COisGa50VmMxoJYtfXSEliPCfhdKwVMaucCWLX4wiSxG4cC6VwGQjNQzbGeHbuDSI2U8xbzgSxNs30Cu1G8WCKUKvWJliOW-C6a2j4Nwb-LPfo1Q2dq-C9TFWTpDfNnBrVlficOIm6WHj0KobPfOElOMsnqvkfpHeZxiKUA5Ln7mADFxWR_eGIj95tg-DAV-42Y6mEmxOTGnDY0GF9azPIKEoYbe0KrDWZtSh1nacdc4rXLNbUodgf5s7g47ehH-Y7k5AmNQ1aQLlGkCKP30pTh3E6Qfufo7VCHcTW-K-lHCsbBPLoVfLQHvsDDfq4FAV4YqqZrf0A06dlPFjjXG0ru_oABW-oCxxsTe45vKAMxreUBXhskwkWqk0iei4WONqjRt7ugDMa3dAV4bZmkc9NV9RFjjgDtlneJRHvsDDfq3sE7w8pvxt7BHPp49EeOOG3oN_BAFb6CeOOO3U72CGY3vYJBlIslndcuq4gleHKVs1ndzBTslk1q4dZNauqtowBW4gleGW1wVndtBNwFk3a4dk1sUct81eLqtoJ3hzGzW0EdekcJpG0ghmNbSCWOPcZirNakqrWCV4e8rjlcpFcRcma3U7WCGYrawTvDp50dctB7sAJjXdgFHUTuf7cAJjXbgFGrnVdFdz54BshceRAPHGNOwcZYJBrCoTyIB3hrp02q8Zmzn0ceAPfXHtPyxxtG9esANWUAYqw2UAo7idZ_w6q0dHimTauneHdTrNq65tiq8VO0dPHGROjauueyAKsXSvDcjqSG5hp_ZOgCq90scbtNgs1cFDLRcFTXOleG8cp0fgKahPxOnjjxJ2ijOhmNRnSvDfD2yO6NUZ08cZM7oNg6GYrYOneG_nXL-eHmECYi20D4JJ3h5Ce2RzVuhMVq3Sxx5NR6bOqdO8OBOwtU6NVn0dgpOVOjr9AOE6O68ZPxwAmI-eAwAPDgoiFRZw0aopJBU6oo6p0rw4StUVrPp1jqdYUfldLHHEotYU3WMP2OsSjvDjNf1c6a5JBR6a4WJtU6V4cfy6keTPMSTxxyEcZdv9StY6V4ehTUafhfljjkjmnb1bo85c2sfleGU1bkb608OQubrTxXhyvIpkS54sceobKF30mZc8V4etTUSffniDLR-hr7p4fqXm7E4A8OXOos5tO_OFyj--gG1njxxzJ1GG4MpgOwi9fACfAyExNGi-m0wk5jh446dxXacAERp4JiI08broB4YSrRweOgATfoDVpoy2NmpykTVzxY41bP7Te-QOwi9QAItSBWQ6IK8cGnK8MU1msrUkDsI1JE5rR4417ie44OAJu24XMLdNcaaCwZhp37aaVXvvw3VF6gSDZH51SEkuXEZGgAExqE2Y4bsHV1Hwb9qnRvYSqhXSfEvHEZOgg1Bvd8dNrOBfN_yHIWH4nxv4j8k4Elz-LlMrgPiX7id66Syrh2_mJ0irh0rw8hH0Eg-qq4dmo48lwJYu4cJGvWC7VwXwcpz3iG77Y1742nIaXNsYLgSxNtYRoqzVKPzQDWD4MRP4ER9aE1RCSCmqiJxWAxfy1CsRgMZGQs3VEHpLqxmAx01RINIrHYDIRakc6sAfAsjIYDoNf9IzVgkG53ks7BgMlXpNQh0b4AeHqODu56i1S6rsQ7I0sOvIbZiaI3oKUdVBYknjjMZ_hBjEZlCHcqKQLsYjBweHvK0bn4LJ6QhmjgrM_QgJZsvyjeiSKU3xth4GqRFwULkZH-RtjBO8NtPDlCWukyG49AAK-SgLqxtxpT5vN6dCaoZ75CRjM9KfPqx3U9C7C00F0bk8-ZRJ0gSEUpub5zvqjUG0gYBq1ZrhUM1EGWOWOE1e0L7KPEHInkbEmcsThEEJY2T2B4ltbvTiczx2L87w5RqZmt89nOq5s8xfneHqDpRy_zG9Y25gDrNAxlHeGY77gZbXuDeNsX53h8FD7g51WvbYvzvDpzWf5R7qTaU1dBHrTk3lHeGI6AGwfJd_UFqjGbJYnHerGsp1v1AtUSGx-MhXh1ZtV-Yd3TI9FmTNvso7w1rqdeJuIQksVcxZEx8xfneGvZp2Xlx4ZEW75i_O8NhRUpvq9VWGsFkb3EbXy2fqXC1H8HycJYLSi_eFqj53ycNYls619q9DpTcKbYvzvDcJ5yx-Tz5lEzxChcIwyHzeb06FOtXLqxuYf9FVA_eQurHCNzfKRr2S2J75HR9QK2hrdEGGqpDHhVLOw0QYo--VWw0RbPwv4ex0QdA2D5Y7maCKbXPy12XnGdloiWhx2WiJlOwdlok2a0_Y6IOo5UhmtfQtBs9ESW7RWeiLZ-F_Q7TRB2E__j8OmV_VNZpgtDbfzg7LVQGaOb6zWdC8RnSBmM5awAbrrHq_eTVM2-iC0N3fLCYzriI_GjABpB9JiUcHoBuWvCjrt7nQhq0U6NqufB8Mh1upVw_PH13LfQs7ddXbozSfPVnwio22hRuVx-OEncrksIDe30Lduu3utCFiqnR8i6bVaDutCSygUO60JbOItP3GhJaQJ_8PPT9C0Hd6EI6bFZO70Lf1rjy_zj9a4W7lSjmLowNMPis81cNwnjEcxFx-XTDiLhuk_aRvmLjs6Q3MXC4HmLtyNMxxOfMoqpmq9Aloc2V7AXJuaujd6Y8fr1jaeLplSvNJclHV-gG_Rn2snzR_WnW-gS5Kms9Al5AdvfNAB43kHuzWJx-IwXrsIt7tVIhheIhkDiI0arrzTemN_piWhzfL5oSR_5G581nhLAA9Xxz3hrE6eCsTkwB_H_JzjFJVln-H5gYDlQ1flTn018IocqBD4XmD_or44R4g4MA2_9Ohu_MTnk2UIgYbVos385SVZR45Qxma9gMSfzyfjYTnwx07NgmLAdvPMH1hvaQbBgMYeoVONUphD6LEo4Y8Bu-8t9K67GLjsmuiJk-WFyb4f0kyIDfG8ssrrsDzyJ4_lvrkso4ZKPeXVtfKHULhIZtvKHuoCV5OdDHRnSBlIySs85Yc3yB9ViUeIPUqIQ-geUcOsm8KNUQlWVXx-SPMWfTIAVfvJov7-OMVcf7-OOS-DvIyzNXnjjirDeeOPvpDwI-4jkuaHu0ScuaK8OnNwaeF8yB79EnrzRY41Q1LvzIck54NQmkn-Ehzi54NWbcVFFdoTf54LQ3W_IHwKp5_5UJ4-eC0N1_yBVs7BZV0hOxnQtDc7PhWK2CybpAZjV0gscYzujAB6lEm7YO8NfBR16ZzkCPzkTyRK8Ngqng8cR_wRWnzhLGDB6WdJVlg9LOhaJ_lP1wp4OdHakC1cqG_iFN5nRtSEtoNFGFOE4NqQI7MQrkJMYX0cbeCAUXyecOvWHce1NWhwjjuIMG7zpKsqu1UBcmrvIJuoMHw_oTDTdCWONwn-ARm-V7Q6Udj7b65KEcZCK5c99gYb-fyRT4aceUULnzc8mUJY479GtOqUKd66P0lC6pqNPSEscbsbY6bD2x1iw2HtmsyBeGtTt-8wnf042JAvaajDHT9k0QeIjz0Xftj6A5vtmrSEvoJr_2AjIrf838qs57QBVluUY3-pIpRySEkwXOHThWI6iwAn_Bgv6ijDNZ6iwciH6AV6IRwjjyR_2Te50KxHVWAE9RYMCoowzWeqsHKNaLT_JWCsRyVgzWeSsTBgs3L5XQhjtzq3j4rw4TnRMqkVkmfYcEMuqS1XQyZcQed7aq-GPzGDEHdsN_9jv6NVsUMVu_KqEr5CvsaCFdist29IOsKOuhjtjhjp1hnKNWsKfIggDfChJ99ZW1XDoNfSYsQZZsL_dW2WYyjvDkz-2WHlz45jLGUeOMqDqVgtTfJTDWGYyjxxyqajHjrnyjxxA"⟩
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices
open DiskCovering.Exact.Certificate.CompactStream

/-- The exterior and central signatures refer to an actual choice on a certified page. -/
def letters (e : Exterior) := (parse (payload e) (readList readChoice)).getD []

def signature (c : Choice) : Nat × List Nat :=
  (c.kind, if c.kind=0 then c.details.mergeSort else c.details)

def positions (e : Exterior) : Std.HashMap (Nat × List Nat) Nat :=
  (letters e).zipIdx.foldl (fun m t=>m.insert (signature t.1) t.2) ∅

@[noinline] def positionsByWord := Vector.ofFn positions
@[noinline] def rowsByWord := Vector.ofFn (fun e=>(letters e).toArray)

def address (w : List Nat) (k : Nat × List Nat) : Option (Exterior × Nat) := do
  let e ← (List.finRange 40).find? (fun e=>word e == w)
  let i ← (positionsByWord.get e)[k]?
  return (e,i)

def identified (w : List Nat) (k : Nat × List Nat) (target : Choice) : Bool :=
  match address w k with
  | none => false
  | some (e,i) => match (rowsByWord.get e)[i]? with
    | none => false
    | some c => decide (word e=w ∧ signature c=k ∧ c.block=target.block ∧ c.slot=target.slot)

/-- Select the Schur matrix by its paid original exterior and central shape. -/
theorem sourced {w : List Nat} {k : Nat × List Nat} {target : Choice}
    (hit : identified w k target=true) :
    ∃ sheet, lookup target=some sheet ∧ sheet.word=w := by
  cases link : address w k with
  | none => simp [identified,link] at hit
  | some loc =>
    obtain ⟨e,i⟩:=loc
    cases read : (rowsByWord.get e)[i]? with
    | none => simp [identified,link,read] at hit
    | some c =>
      obtain ⟨outer,_,sameBlock,sameSlot⟩:=of_decide_eq_true
        (by simpa only [identified,link,read] using hit :
          decide (word e=w ∧ signature c=k ∧ c.block=target.block ∧ c.slot=target.slot)=true)
      have tab : (rowsByWord[e.val])[i]?=some c:=read
      have raw : (letters e)[i]?=some c:=by
        simpa only [rowsByWord,Vector.getElem_ofFn,List.getElem?_toArray] using tab
      cases decoded : parse (payload e) (readList readChoice) with
      | none => simp [letters,decoded] at raw
      | some cs =>
        have member : c∈cs:=List.mem_of_getElem? (by simpa [letters,decoded] using raw : cs[i]?=some c)
        obtain ⟨sheet,atRow,eqWord,_⟩:=assignment decoded member
        exact ⟨sheet,by simpa only [lookup,sameBlock,sameSlot] using atRow,eqWord.trans outer⟩

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices
