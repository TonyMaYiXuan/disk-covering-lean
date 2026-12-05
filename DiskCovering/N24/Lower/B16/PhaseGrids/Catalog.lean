module

public import DiskCovering.N24.Lower.B16.PhaseGrids.Rows
meta import DiskCovering.N24.Lower.B16.PhaseGrids.Rows

@[expose] public section

namespace DiskCovering.N24.B16.PhaseGrids.Block000
open CompactData PhaseGrid PhaseDomain
def data : Payload := ⟨178, "2 @1,5 4 c -11krx 5yc1s -5t75 qsi8 -90bv 16v7k -16awr 5yc1s -1vmx lfls -yet qsi8 2mrv qsi8 izsf 2z60w 464d de94 2eath 5yc1s 4nk1 8kn4 2ug5x 5yc1s co53 5yc1s 1lob 16v7k -4qvb 2z60w 5lb45 5yc1s 1qz09 16v7k bjmpz 5yc1s -79 3uw f 5lb45 5yc1s 5svn5 5yc1s 5svn5 5yc1s 30833 2z60w 30833 2z60w 4hal 4abk 4hal 4abk 37sm3 2z60w 37sm3 2z60w 3bkvl 2z60w 3bkvl 2z60w 6uqa7 5yc1s 6uqa7 5yc1s 1euyn 16v7k 1euyn 16v7k 79vc7 5yc1s 79vc7 5yc1s 7hfv7 5yc1s 7hfv7 5yc1s 4bth 3cka 4bth 3cka e88v apsw e88v apsw 10ioj qsi8 10ioj qsi8 22xht 1hl0g 22xht 1hl0g 8jai9 5yc1s 8jai9 5yc1s 1qz09 16v7k 1gqn lfls din9 2z60w 5tmn lfls 4cpx de94 o3jz 1hl0g onpr 1hl0g 2e7if 5yc1s iidf 1hl0g p1sf 2z60w rvbx 5yc1s 4w3d 5yc1s -5zp9 5yc1s -p2l5 5yc1s -36i1 qsi8 -1e51 lfls i1l9 1hl0g 66vhr 5yc1s c5cwv 5yc1s jop9 2z60w 8 i1l9 1hl0g 2j0i3 5yc1s 2j0i3 5yc1s 31un7 5yc1s 31un7 5yc1s cva1 lfls cva1 lfls 21rgp 2z60w 21rgp 2z60w 4md2h 5yc1s 4md2h 5yc1s 2w6b 3cka 2w6b 3cka pi63 qsi8 pi63 qsi8 66vhr 5yc1s"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.B16.PhaseGrids.Block000

namespace DiskCovering.N24.B16.PhaseGrids.Block001
open CompactData PhaseGrid PhaseDomain
def data : Payload := ⟨146, "2 @1,4 3 3 k 2dd jag 2aq c21 kaj 2og8 4fz7 lfls 1t7h apsw 2c1t lfls ph uv4 -1qg3 lfls -4urd lfls -ukh 2og8 -1odf 4abk -3tmh 5cwg 0 1 0 1 -27f lfls -92ianil00ln7 7lieexzx4kxs -5plwsyq4ronn 7lieexzx4kxs -27f lfls 1pq9 12kw 6 -92ianil00ln7 7lieexzx4kxs -8icwcf9v09cj 7lieexzx4kxs -8icwcf9v09cj 7lieexzx4kxs -7y7i1bypehg3 7lieexzx4kxs -7y7i1bypehg3 7lieexzx4kxs -7e23q8nke55f 7lieexzx4kxs -7e23q8nke55f 7lieexzx4kxs -6twpf5cfdsur 7lieexzx4kxs -6twpf5cfdsur 7lieexzx4kxs -69rb4219s0yb 7lieexzx4kxs -69rb4219s0yb 7lieexzx4kxs -5plwsyq4ronn 7lieexzx4kxs 2ph apsw -sip lfls -2cd jag -29mf apsw -6mjl lfls -bth uv4 -5c7 c21 -lad 1c84 -13sb 2og8 -7gp o42 -6gz 255s 1787 apsw @1r,4 323f lfls -9yfpq8k3v2d1 7lieexzx4kxs -4o4cpfvj5d4l 7lieexzx4kxs 323f lfls a0yt 4abk 9 -9yfpq8k3v2d1 7lieexzx4kxs -9daga5ddfg39 7lieexzx4kxs -9daga5ddfg39 7lieexzx4kxs -8s56u26mztth 7lieexzx4kxs -8s56u26mztth 7lieexzx4kxs -86zxdyzx5n5h 7lieexzx4kxs -86zxdyzx5n5h 7lieexzx4kxs -7lunxvt6q0vp 7lieexzx4kxs -7lunxvt6q0vp 7lieexzx4kxs -70pehsmgaelx 7lieexzx4kxs -70pehsmgaelx 7lieexzx4kxs -6fk51pfpusc5 7lieexzx4kxs -6fk51pfpusc5 7lieexzx4kxs -5uevlm900lo5 7lieexzx4kxs -5uevlm900lo5 7lieexzx4kxs -599m5j29kzed 7lieexzx4kxs -599m5j29kzed 7lieexzx4kxs -4o4cpfvj5d4l 7lieexzx4kxs"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.B16.PhaseGrids.Block001

namespace DiskCovering.N24.B16.PhaseGrids.Block002
open CompactData PhaseGrid PhaseDomain
def data : Payload := ⟨158, "2 @1,4 3 3 l vfx apsw 37kd lfls f9p 255s 10dd 4abk 5i91 lfls bd 18g 4pt jag ev1 255s 2m8j lfls 35p apsw -4d1 o42 -5h5r apsw -b9l5 lfls -4wbr lfls -juh 5cwg -38t7n08sbgmt 3sr77gzykagw -1o64jdb0rb3p 3sr77gzykagw -dnn apsw ent5 apsw 7 -38t7n08sbgmt 3sr77gzykagw -30pwwrtoibh1 3sr77gzykagw -30pwwrtoibh1 3sr77gzykagw -2smm6jekegid 3sr77gzykagw -2smm6jekegid 3sr77gzykagw -2kjbgazglbcl 3sr77gzykagw -2kjbgazglbcl 3sr77gzykagw -2cg0q2kchgdx 3sr77gzykagw -2cg0q2kchgdx 3sr77gzykagw -24cpzu58ob85 3sr77gzykagw -24cpzu58ob85 3sr77gzykagw -1w9f9lq4kg9h 3sr77gzykagw -1w9f9lq4kg9h 3sr77gzykagw -1o64jdb0rb3p 3sr77gzykagw 2p6j lfls wqj 5cwg lsf 4abk 1muz lfls -rgv lfls -omr 4abk -6nch lfls -8xgz lfls -2vpb 5cwg -aahb lfls -5jof lfls -3v5x lfls -gs3 4abk -8lj lfls 51 334 -cm15y996yncz 7lieexzx4kxs -7snpw1xhds5f 7lieexzx4kxs -ee9 5cwg 1cejb lfls b -cm15y996yncz 7lieexzx4kxs -c69ref4ujqir 7lieexzx4kxs -c69ref4ujqir 7lieexzx4kxs -bqicul0iq9ab 7lieexzx4kxs -bqicul0iq9ab 7lieexzx4kxs -baqyaqw6bcg3 7lieexzx4kxs -baqyaqw6bcg3 7lieexzx4kxs -auzjqwruhv7n 7lieexzx4kxs -auzjqwruhv7n 7lieexzx4kxs -af8572ni2ydf 7lieexzx4kxs -af8572ni2ydf 7lieexzx4kxs -9zgqn8j69h4z 7lieexzx4kxs -9zgqn8j69h4z 7lieexzx4kxs -9jpc3eetukar 7lieexzx4kxs -9jpc3eetukar 7lieexzx4kxs -93xxjkai132b 7lieexzx4kxs -93xxjkai132b 7lieexzx4kxs -8o6izq65m683 7lieexzx4kxs -8o6izq65m683 7lieexzx4kxs -88f4fw1tsozn 7lieexzx4kxs -88f4fw1tsozn 7lieexzx4kxs -7snpw1xhds5f 7lieexzx4kxs"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.B16.PhaseGrids.Block002

namespace DiskCovering.N24.B16.PhaseGrids.Block003
open CompactData PhaseGrid PhaseDomain
def data : Payload := ⟨178, "2 2 2 2 3 2 3 r -2om9 qsi8 -zgfr 5yc1s -8bl9 16v7k -1c14f 5yc1s -1kdmb 5yc1s -1h21f 5yc1s -a01d 16v7k -6asf 1hl0g 2n2t 16v7k yhqj 2z60w 2pyz1 5yc1s 2ry71 5yc1s 24195 5yc1s ppcf 5yc1s 9hnn 5yc1s hix9 qsi8 na3p lfls 8s4xv 5yc1s -u2ev 2z60w d hix9 qsi8 21nwt 2z60w 21nwt 2z60w 12m2b 1hl0g 12m2b 1hl0g g5o3 lfls g5o3 lfls ajkj de94 ajkj de94 2fws1 2z60w 2fws1 2z60w 19qhx 1hl0g 19qhx 1hl0g 2n17n 2z60w 2n17n 2z60w 4xgz 5cwg 4xgz 5cwg 2u5n9 2z60w 2u5n9 2z60w 1guxj 1hl0g 1guxj 1hl0g 31a2v 2z60w 31a2v 2z60w 3iy3 3cka 3iy3 3cka na3p lfls ef4d 5yc1s 1h6h qsi8 -1cw9 16v7k -uezd 5yc1s -1n8vx 5yc1s -14ifz 2z60w -1fm5x 2z60w -9xgt lfls -1t77 5cwg -1pc8l 5yc1s -cx4p 1hl0g -4y3p qsi8 -qdjj 5yc1s -enf de94 1u3 1oa5 -ovpr de94 -1ayrz 16v7k -qczj 5yc1s 7kbt 2og8 a -ovpr de94 -j36n apsw -j36n apsw -a5fxl 5yc1s -a5fxl 5yc1s -9p46d 5yc1s -9p46d 5yc1s -2nud 1pq8 -2nud 1pq8 -4e8bz 2z60w -4e8bz 2z60w -462gd 2z60w -462gd 2z60w -sdpr lfls -sdpr lfls -3pqp5 2z60w -3pqp5 2z60w -6z5n3 5yc1s -6z5n3 5yc1s -1ayrz 16v7k"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.B16.PhaseGrids.Block003

namespace DiskCovering.N24.B16.PhaseGrids.Block004
open CompactData PhaseGrid PhaseDomain
def data : Payload := ⟨170, "2 2 2 3 2 2 3 p -15h5 8kn4 -5wir qsi8 -exw7 1hl0g -1rc11 5yc1s -1wwe9 5yc1s -5g0b qsi8 -24l 5yc1s 3l hd 1tuj 5cwg 24hml 5yc1s 9rsj qsi8 7tdr lfls 1iit1 5yc1s 3d8f 16v7k qyv 16v7k 296b5 2z60w 7dgp7 5yc1s 5ajrf 2z60w -233tf 5yc1s e 296b5 2z60w 4pprn 5yc1s 4pprn 5yc1s 4x2wz 5yc1s 4x2wz 5yc1s 1a40l 1hl0g 1a40l 1hl0g 5bt7p 5yc1s 5bt7p 5yc1s 5j6d1 5yc1s 5j6d1 5yc1s 2v9r7 2z60w 2v9r7 2z60w 2yybv 2z60w 2yybv 2z60w 659t3 5yc1s 659t3 5yc1s 5prv 5cwg 5prv 5cwg ti0h qsi8 ti0h qsi8 1co91 16v7k 1co91 16v7k 3hd79 2z60w 3hd79 2z60w 55tx 4abk 55tx 4abk 7dgp7 5yc1s 1io3 16v7k 5jdv 1hl0g 8rl3 16v7k cv8p 16v7k hdxb 16v7k 2jlr9 5yc1s 2agbt 5yc1s jwxt 1hl0g zy1n 2z60w 5geh lfls 3uvx lfls abv1 2z60w f0l apsw -3orn 5yc1s -6z7 4abk mjh5 qsi8 9qkm1 5yc1s g9n1t 5yc1s 0 1 7 mjh5 qsi8 pkx3 qsi8 pkx3 qsi8 smd1 qsi8 smd1 qsi8 vnsz qsi8 vnsz qsi8 7plzd 5yc1s 7plzd 5yc1s 1odwl 16v7k 1odwl 16v7k 9292h 5yc1s 9292h 5yc1s 9qkm1 5yc1s"⟩
def grid : Grid := (parse data readGrid).getD ⟨[],0,⟨#[],0,0,0,0,[]⟩,⟨#[],0,0,0,0,[]⟩⟩
theorem valid : (parse data readGrid).isSome=true := by native_decide
theorem accepted : PhaseGrid.check grid rows=true := by native_decide
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) :
    ∃ c∈rows,c.word=grid.word ∧ c.source=grid.index ∧
      Projected c (x D hb) ∧ PhaseAffine.check c=true := by
  obtain ⟨c,hc,w,i,h⟩ := cover_original D hb hu grid rows accepted
  exact ⟨c,hc,w,i,h,List.all_eq_true.mp all_accepted c hc⟩
attribute [irreducible] data grid
end DiskCovering.N24.B16.PhaseGrids.Block004
