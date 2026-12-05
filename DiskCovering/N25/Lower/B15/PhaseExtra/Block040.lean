module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Block040

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 2

private def shapesPayload : CompactData.Payload := ⟨227,
    "2 1 2 @3,7 i 0 1 f 3 0 f 1 g 2 0 g 3 h 2 1 h 5 i 2 2 5 6 i 3 3 i 6 j 2 3 j 8 k 2 4 k a l 2 5 a b l 3 6 l b m 2 6 m d n 2 7 n 0 f 2 8 g h i 5 1 2 \
      3 g i o 5 1 3 9 i j k 5 3 4 5 i k o 5 3 5 9 k l o 5 5 6 9 l m o 5 6 7 9 0 @35,1y h i o 5 2 @2y,4 o 5 3 4 9 j k l 5 4 5 6 j l o 5 4 @2y,4 n 5 6 7 \
      8 l n o 5 6 8 9 0"⟩

private def pricesPayload : CompactData.Payload := ⟨398,
    "635syz9 4y2hiyk 2zih5t1 51tirv5 3rcpjpk 3nkj7ly 6dzwk6m 3mp6icd 41rk2wk 32cekdh 8vktgcy 55d78fe 3a9wqor 4yab18m 3e9q83h 9vv92nq 2zh40bz 48hf5da \
      3rew10c 6hp3l0u 3nc0yc5 3mmaj5r 4lesdfx 32ea5bc 505e09i 704xn75 3a8p9hp 4hup948 3e8dg76 49rzbko -wlue8i 616g0t flxnkg 9k60fz -5d8f39 -9ush2c \
      -3pus0k ep8kz5 ixggrd 7u5q85 -19evnxa qid47d h280gx hsd6g1 tjirii 43ukm9 3pzzul 21ni65 1jq8tb rrfob umqau 188xlnh b6a3wch bokykz5 kj0gxo 5f4dn7d \
      lgmtj3 579pkgn 5hh0yku 1dlvs14 2d51qvq mjxl7n ldzbp6 1dnp46q 2ncjja7 29p5mwv kvvhpw yczzl8 hw8n3u 58zew1m 54lpuw1 8kvh7y2 1f4aqiq 2bjs015 \
      2dj5d1c 2cynlc0 2q32fib 1gralpu zc9pda ly0wld j0bve3 1gpyrc6 4l6laqk 49i00zt ng4id3 1w9pc0e lsf6u5 9hl3vii 9w3mi37 212sy1h 4dtdowk xrgfic wdwyd3 \
      6t82k8 8vili9 adin39 2bibvz 3j75bu 2pmfe1 1i3616o 6021i52 5ey6g2a p4jmii 2ik94h5 mo6dka 6dsxbuz 5cady32 450ebf3 25dgtb3 1e66b03 1nyjz46 457kizn \
      3rvwfvp 183pdwp 1pl9iif i7dak3 jzmpbf q78r5p 1hetfk q9j47p pxu4g q03ny cr7gis bj1y83g 9e6bw2z 60jdaci 40qj4h6 23idydx 2kod5j1 1y1op2u zmb40 \
      1xzv8bn hovw2 hofct yrjnbs 6t4z350 7anxmnv 268spbx 31vbv0k z2hb6n wq8n9m 7jqdoa a7t9f9 cg539a 2jw0j9 47jkoq 33ygwm 1zs5grw 55sdbgd 60o47um \
      s4d6nq 2cvrqs4 wsn4z9 2c97k6 42eoft 46dyuy 26fwlo 17s96e 25qj0f 5k3axy 5d6whn 2kjwta 1m08lx 5umfat 3qjedj 3t8x6b dvsfki 1rd2ku 5qx4v1 551l14 \
      1jehf2 1c4o7i 1ltxvg 639v5k 8hua1r 1x0yrf 1u0gjc 1sbfi6 camy4d sh1npm 1vstqz 24aief 1u42vd 3uxt77 24fn1y 2brht7 5qdow6 62288r 4lq6sq 3ptzif \
      26gils 3imen8 47bdzo 4t0z0k 2ps0ip 3uf1e5 4uqci9 432lv3 0 @54,1 @4r,1 @4t,1 @4v,1 @4x,1 @4z,1 @51,1 @53,1 @55,1 @57,1 @59,1 @5b,1 @5d,1 @5f,1 \
      @5h,1 @5y,1 @5l,1 @5n,1 @5p,1 @5r,1 @5t,1 @5v,1 @5x,1 @5z,1 @61,1 @63,1 @65,1 @67,1 @69,1 @6b,1 @5j,1 @56,1 @58,1 @5a,1 @5c,1 @5e,1 @5g,1 @5i,1 \
      @5k,1 @5m,1 @5o,1 @5q,1 @5s,1 @5u,1 @5w,1 @5i,1 @5k,1 @5j,2 umqau rrfob @3t,1 @3v,1 @3x,1 @3u,1 @3w,1 @3v,1 @45,1 @47,1 @49,1 @46,1 @48,1 @47,1 \
      @4h,1 @4j,1 @4l,1 @4i,1 @4k,1 @4j,1 @4u,1 @4w,1 @4v,2 @4u,1 @4w,1 @55,1 @57,1 @59,1 @56,1 @58,1 @57,1 @5h,1 @5j,1 @5l,1 @5i,1 @5k,1 @5j,1 @5t,1 \
      @5v,1 @5x,1 @5u,1 @5w,1 @5v,1 @66,1 @68,1 @67,2 @66,1 @68,1 @6h,1 @6j,1 @6l,1 @6i,1 @6k,1 @6j,1 @6t,1 @6v,1 @6x,1 @6u,1 @6w,1 @6v,1 @75,1 \
      b6a3wcg @79,1 @76,1 @78,1 @77,1 @4o,1 @4q,1 @4p,2 @4o,1 @4q,1 @50,1 @52,1 @51,2 @50,1 @52,1 @5h,1 zmb40 @5l,1 hofct hovw2 @5j,1 @5i,1 @5k,1 \
      @5j,2 @5i,1 @5k,1 @65,1 @67,1 @69,1 q03ny pxu4g @67,1 @66,1 @68,1 @67,2 @66,1 @68,1 @56,1 @58,1 @5a,1 @5c,1 @5e,1 @5g,1 @5i,1 @5k,1 @5m,1 @5o,1 \
      @5q,1 @5s,1 @5u,1 @5w,1 @5j,1 @58,1 @5a,1 @5c,1 @5e,1 @5g,1 @5i,1 @5k,1 @5m,1 @5o,1 @5q,1 @5s,1 @5u,1 @5h,1 @5j,1 @5l,1 @5b,1 @5d,1 @5f,1 @5h,1 \
      @5j,1 @5l,1 @5n,1 @5p,1 @5r,1 @5e,1 @5g,1 @5i,1 @5k,1 @5m,1 @5o,1 0"⟩

@[no_expose] def shapes : List PhaseExtra.Signature :=
  (PhaseExtra.decodeSignatures shapesPayload).getD []

private theorem checked :
    PhaseExtra.checkBlock blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseExtra.Book // b.shapes = shapes} :=
  PhaseExtra.publishBlock blockSize shapesPayload pricesPayload checked

def signatures : {ls : List PhaseExtra.Signature // PhaseExtra.Certified ls} :=
  PhaseExtra.bucket shapes publication.val publication.property

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseExtra.Block040
