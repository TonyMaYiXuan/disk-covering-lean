module

public import DiskCovering.N24.Lower.B14.Leaf.Catalogue
public import DiskCovering.N24.Lower.B14.LeafDomain
meta import DiskCovering.N24.Lower.B14.Leaf.Catalogue
meta import DiskCovering.N24.Lower.B14.LeafDomain

import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.B14.LeafRoutes
open LeafDomain CompactData IndexedBlocks

def code00 : Payload := ⟨90, "2h 5er7k 5eo8w 5agjk 59em8 5eerk 5a728 5dcu8 5954w 5837k 58vnk 57tq8 5ka68 5k0ow 5iyrk 5er28 5ajcw 59hfk 597y8 5eoow 5agzk 59f28 5ef7k 5a7i8 5dda8 595kw 583nk 58w3k 5fq0w 5ivsw 5eo3k 5age8 5dm68 59egw 5imbk 5eem8 5a6ww 5dcow 594zk 58328 5d37k 58vi8 57tkw 5dabk 592m8 58t4w 57r7k 5920w 58sjk 57qm8 5eny8 5eegw 5dcjk 592gw 58szk 57r28 5ebi8 5a3sw 5d9kw 591vk 57zy8 5d03k 58se8 57qgw 57gzk 57o3k 7qybk 7qou8 7pmww 7wk8w 7wark 7v8u8 7r14w 7qyrk 7qpa8 7pncw 7w7sw 7s03k 7v5vk 7qy68 7pw8w 7uwe8 7qoow 7pmrk 7pda8 7pke8 7uta8 7qlkw 7pjnk 7pa68"⟩
def missed00 : List ℕ := (parse code00 (readList readNat)).getD []
theorem parsed00 : (parse code00 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code00 missed00
theorem complete00 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked00.val.get i))++missed00) := by native_decide

def missed01 : List ℕ := []
theorem complete01 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked01.val.get i))++missed01) := by native_decide

def code02 : Payload := ⟨223, "66 5kmq8 5gf0w 5kd8w 5g5jk 5jbbk 5f3m8 5avww 5k3rk 5fw28 5j1u8 5eu4w 5amfk 5ds7k 59ki8 5kavk 5g368 5f18w 5k1e8 5ftow 5izgw 5errk 5ak28 5dpu8 59i4w 5dgcw 5kaa8 5g2kw 5j8cw 5f0nk 5asy8 5k0sw 5ft3k 5iyvk 5er68 5ajgw 5dp8w 59hjk 5ipe8 5ehow 5a9zk 5dfrk 59828 5864w 5jyfk 5fqq8 5eosw 5ah3k 5dmvk 59f68 5efbk 5a7m8 5dde8 595ow 583rk 5jxu8 5fq4w 5ivww 5eo7k 5agi8 5dma8 59ekw 5imfk 5eeq8 5a70w 5dcsw 5953k 58368 5d3bk 58vm8 57tow 592q8 5eqzk 5aja8 59hcw 5eo0w 5eejk 5dcm8 594ww 5ka4w 5g2fk 5j87k 5f0i8 5assw 5k0nk 5fsy8 5iyq8 5er0w 5ajbk 5dp3k 59he8 5ip8w 5ehjk 5a9u8 5dfm8 597ww 585zk 5fqkw 5eonk 5agy8 5dmq8 59f0w 5ef68 5a7gw 5dd8w 595jk 583m8 58w28 5jxow 5fpzk 5ivrk 5eo28 5agcw 5dm4w 59efk 5ima8 5eekw 5a6vk 5dcnk 594y8 5830w 5d368 58vgw 57tjk 5ec7k 5a4i8 5daa8 592kw 580nk 5d0sw 58t3k 57r68 5ebm8 5d9ow 591zk 5d07k 58si8 57qkw 594rk 591sw 58sbk 57qe8 826fk 7xyq8 814i8 7wwsw 7sp3k 81wy8 7xp8w 80v0w 7wnbk 7sfm8 7vle8 7rdow 80ljk 7wdu8 7s64w 7vbww 7r47k 7q2a8 81ukw 7xmvk 80snk 7wky8 7sd8w 7vj0w 7rbbk 80j68 7wbgw 7s3rk 7v9jk 7r1u8 7pzww 81tzk 7xma8 80s28 7wkcw 7scnk 7vifk 7raq8 80ikw 7wavk 7s368 7v8y8 7r18w 7pzbk 7uzgw 7qrrk 7ppu8 7w8i8 7s0sw 7v6kw 7qyvk 7pwy8 7ux3k 7qpe8 7pngw 80fm8 7w7ww 7s07k 7v5zk 7qya8 7pwcw 7uwi8 7qosw 7pmvk 7pde8 7wk68 7scgw 7rajk 7waow 7s2zk 7v8rk 7r128 7pz4w 7qrkw 7w7q8 7v5sw 7qy3k 7pw68 7uwbk 7qom8 7pmow"⟩
def missed02 : List ℕ := (parse code02 (readList readNat)).getD []
theorem parsed02 : (parse code02 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code02 missed02
theorem complete02 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked02.val.get i))++missed02) := by native_decide

def missed03 : List ℕ := []
theorem complete03 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked03.val.get i))++missed03) := by native_decide

def code04 : Payload := ⟨137, "3s 5kd3k 5g5e8 5jb68 5f3gw 5fvww 5etzk 5ama8 5erm8 5k9zk 5g2a8 5j828 5f0cw 5asnk 5k0i8 5fssw 5iykw 5eqvk 5aj68 5doy8 59h8w 5ehe8 5a9ow 5dfgw 597rk 5eoi8 5ef0w 5dd3k 595e8 5jxe8 5fpow 5ivgw 5enrk 5ag28 5dlu8 59e4w 5ilzk 5eea8 5a6kw 5dccw 594nk 582q8 5d2vk 58v68 57t8w 5ebww 5d9zk 592a8 5d0i8 58ssw 57qvk 5equ8 5ag0w 59e3k 5ee8w 5a6jk 594m8 582ow 58v4w 591i8 58s0w 57q3k 5er0w 5enww 5eefk 5dci8 594sw 5ebbk 5d9e8 591ow 5czww 58s7k 57qa8 57gsw 826a8 7xykw 814cw 7wwnk 7soy8 81wsw 7xp3k 80uvk 7wn68 7sfgw 7vl8w 7rdjk 7wdow 7s5zk 7vbrk 7r428 7wksw 7wbbk 7v9e8 7r1ow 81tow 7xlzk 80rrk 7wk28 7sccw 7vi4w 7rafk 80ia8 7wakw 7s2vk 7v8nk 7r0y8 7pz0w 7uz68 7qrgw 7ppjk 7w87k 7v6a8 7qykw 7uwsw 7qp3k 7pn68 80f68 7w7gw 7rzrk 7v5jk 7qxu8 7pvww 7uw28 7qocw 7pmfk 7pcy8 7utow 7qlzk 7pk28 7pakw 7rzq8 7pvvk 7qobk 7pcww 7ql7k 7pja8 7p9sw"⟩
def missed04 : List ℕ := (parse code04 (readList readNat)).getD []
theorem parsed04 : (parse code04 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code04 missed04
theorem complete04 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked04.val.get i))++missed04) := by native_decide

def missed05 : List ℕ := []
theorem complete05 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked05.val.get i))++missed05) := by native_decide

def code06 : Payload := ⟨47, "1a 5eqfk 5doi8 5engw 5edzk 5dc28 594cw 5eqa8 5enbk 5edu8 5dbww 5947k 5en68 5edow 5dbrk 59428 5eaq8 5d8sw 5913k 5czbk 58rm8 57pow 7wmkw 7wjm8 7wa4w 7v87k 7r0i8 7wjgw 7w9zk 7v828 7r0cw 7w70w 7v53k 7qxe8 7uvm8 7qnww 7plzk 7w6vk 7v4y8 7qx8w 7uvgw 7qnrk 7plu8 7usi8 7qksw 7pivk 7p9e8"⟩
def missed06 : List ℕ := (parse code06 (readList readNat)).getD []
theorem parsed06 : (parse code06 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code06 missed06
theorem complete06 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked06.val.get i))++missed06) := by native_decide

def missed07 : List ℕ := []
theorem complete07 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked07.val.get i))++missed07) := by native_decide

def code08 : Payload := ⟨164, "4j 5k768 5fzgw 5exjk 5elow 5juq8 5fn0w 5issw 5el3k 5ade8 5dj68 58zm8 5k70w 5fzbk 5exe8 5fngw 5eljk 5djm8 59bww 5jukw 5fmvk 5isnk 5eky8 5ad8w 5dj0w 59bbk 5e93k 5a1e8 5d768 58zgw 5ig7k 5e8i8 5a0sw 5d6kw 58yvk 57wy8 5jufk 5fmq8 5isi8 5eksw 5ad3k 5divk 59b68 5e8y8 5a18w 5d70w 58zbk 57xe8 5ig28 5e8cw 5a0nk 5d6fk 58yq8 57wsw 5cukw 58mvk 57ky8 5ctzk 58ma8 57kcw 5ekww 5ekrk 5e8bk 5a0m8 5d6e8 58yow 57wrk 5e868 5d68w 58yjk 58m3k 57k68 5eo28 59efk 5ebm8 5d9ow 591zk 5enww 59ea8 5ebgw 5a3rk 5d9jk 591u8 5ebbk 5a3m8 5d9e8 591ow 5cwy8 58p8w 57nbk 823bk 7xvm8 7wtow 7xjrk 7whu8 7vfww 81qvk 7xj68 80oy8 7wh8w 7s9jk 7vfbk 7r7m8 7w5e8 7v3gw 7qvrk 7w4sw 7rx3k 7v2vk 7qv68 7pt8w 7qjbk 81qq8 7xj0w 80osw 7wh3k 7s9e8 7vf68 7r7gw 7w58w 7rxjk 7v3bk 7qvm8 7ptow 80ccw 7w4nk 7rwy8 7v2q8 7qv0w 7pt3k 7uqvk 7qj68 7ph8w 7uqa8 7qikw 7pgnk 80c7k 7w4i8 7rwsw 7v2kw 7quvk 7psy8 7uqq8 7qj0w 7ph3k 7uq4w 7qifk 7pgi8 7p4nk 7p428 7quzk 7w4gw 7rwrk 7v2jk 7quu8 7qizk 7ph28 7uq3k 7qie8 7pggw 7upy8 7qi8w 7pgbk 7p3vk"⟩
def missed08 : List ℕ := (parse code08 (readList readNat)).getD []
theorem parsed08 : (parse code08 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code08 missed08
theorem complete08 : sorted (keys 4 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked08.val.get i))++missed08) := by native_decide

def missed09 : List ℕ := []
theorem complete09 : sorted (keys 4 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked09.val.get i))++missed09) := by native_decide

def code10 : Payload := ⟨160, "4f 5jo7k 5fgi8 5e53k 5e2q8 5jl8w 5i9u8 5e24w 59ufk 5cqq8 58j0w 5dzrk 58gnk 5jo28 5fgcw 5e4y8 59x8w 5fdzk 5e2kw 5jl3k 5fde8 5i9ow 5e1zk 59ua8 5cqkw 58ivk 5dzm8 59rww 5co7k 58gi8 5i6q8 5dz0w 59rbk 5cnm8 58fww 574i8 5cl8w 58djk 5jky8 5fd8w 5i9jk 5e1u8 59u4w 5cqfk 58iq8 5dzgw 59rrk 5co28 58gcw 5i6kw 5dyvk 59r68 5cngw 58frk 574cw 5cl3k 58de8 571zk 5cki8 58csw 571e8 5e1y8 5e1sw 58gbk 5dyu8 59r4w 5cnfk 58fq8 574bk 5dyow 5cna8 58fkw 58cm8 5717k 5eekw 5eefk 5ebgw 5d028 58scw 5ebbk 5czww 58s7k 5cwy8 58p8w 57du8 81kcw 7xcnk 7w18w 7xaa8 7vyvk 81he8 7x9ow 805zk 7vya8 7rqkw 7umvk 7qf68 7vvww 7uki8 7qcsw 7vvbk 7rnm8 7ujww 7qc7k 7p0sw 7uhjk 7q9u8 7oyfk 81h8w 7x9jk 805u8 7vy4w 7rqfk 7umq8 7qf0w 803gw 7vvrk 7ro28 7ukcw 7qcnk 802vk 7vv68 7rngw 7ujrk 7qc28 7p0nk 7uhe8 7q9ow 7oya8 7ugsw 7q93k 7oxow 802q8 7vv0w 7rnbk 7ujm8 7qbww 7p0i8 7uh8w 7q9jk 7oy4w 7ugnk 7q8y8 7oxjk 7ov68 7oukw 7vy3k 7qc0w 7vuzk 7ujkw 7qbvk 7q9i8 7oy3k 7ugm8 7q8ww 7oxi8 7uggw 7q8rk 7oxcw 7oue8"⟩
def missed10 : List ℕ := (parse code10 (readList readNat)).getD []
theorem parsed10 : (parse code10 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code10 missed10
theorem complete10 : sorted (keys 5 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked10.val.get i))++missed10) := by native_decide

def missed11 : List ℕ := []
theorem complete11 : sorted (keys 5 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked11.val.get i))++missed11) := by native_decide

def code12 : Payload := ⟨158, "4d 5hkcw 5caq8 5c18w 5byvk 5hhe8 5c7rk 5h7ww 5bya8 56onk 5bosw 56f68 5bvww 56csw 5hk7k 5cakw 5c13k 5byq8 56p3k 5hh8w 5c7m8 5h7rk 5by4w 56oi8 5bonk 56f0w 5bvrk 56m4w 5bma8 56cnk 5bv68 56ljk 5blow 56c28 562kw 569ow 5607k 5hh3k 5c7gw 5h7m8 5bxzk 56ocw 5boi8 56evk 5bvm8 56lzk 5bm4w 56ci8 5630w 5h4nk 5bv0w 56le8 5bljk 56bww 562fk 5bj68 569jk 56028 5bikw 568y8 55zgw 5by3k 5bxy8 56cgw 5buzk 56lcw 5bli8 56bvk 562e8 5buu8 56bq8 568rk 55za8 5dcnk 5dci8 5d9jk 5d028 57qfk 57gy8 5d9e8 5czww 57qa8 57gsw 5cwy8 57nbk 57du8 7zgi8 7u6vk 7txe8 7tv0w 7zdjk 7u3ww 7z428 7tufk 7oksw 7tky8 7obbk 7ts28 7tikw 7o8y8 7z13k 7trgw 7ohu8 7thzk 7o8cw 7nyvk 7tfm8 7o5zk 7nwi8 7zde8 7u3rk 7z3ww 7tua8 7oknk 7tksw 7ob68 7trww 7oia8 7tifk 7o8sw 7nzbk 7z0y8 7trbk 7ohow 7thu8 7o87k 7nyq8 7tfgw 7o5u8 7nwcw 7tevk 7o58w 7nvrk 7z0sw 7tr68 7ohjk 7thow 7o828 7nykw 7tfbk 7o5ow 7nw7k 7teq8 7o53k 7nvm8 7nt8w 7nsnk 7o868 7tr4w 7thnk 7o80w 7nw68 7teow 7o528 7nvkw 7o4ww 7nvfk 7nsgw"⟩
def missed12 : List ℕ := (parse code12 (readList readNat)).getD []
theorem parsed12 : (parse code12 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code12 missed12
theorem complete12 : sorted (keys 6 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked12.val.get i))++missed12) := by native_decide

def missed13 : List ℕ := []
theorem complete13 : sorted (keys 6 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked13.val.get i))++missed13) := by native_decide

def code14 : Payload := ⟨148, "43 54x8w 53vbk 54nrk 53lu8 53jgw 53scw 53ivk 52gy8 539e8 527gw 53gi8 54x3k 53v68 54nm8 53low 54uq8 54l8w 53jbk 52he8 54u4w 53s7k 54knk 53iq8 52gsw 5398w 527bk 53gcw 52efk 536vk 524y8 54how 53frk 52du8 536a8 524cw 51uvk 54tzk 53s28 54ki8 53ikw 52gnk 5393k 52768 53g7k 52ea8 536q8 524sw 54hjk 53fm8 52dow 5364w 5247k 51uq8 533rk 521u8 51scw 53368 5218w 51rrk 53iow 53ijk 53fkw 5363k 52468 59efk 594y8 594sw 591u8 58scw 57qfk 5a3m8 591ow 58s7k 57qa8 58p8w 57nbk 57du8 7mte8 7lrgw 7lhzk 7mr0w 7mhjk 7lfm8 7kdow 7mqfk 7loi8 7mgy8 7lf0w 7kd3k 7l5jk 7k3m8 7lcnk 7l368 7k18w 7lc28 7ka4w 7l2kw 7k0nk 7jr68 7jya8 7mqa8 7locw 7mgsw 7levk 7kcy8 7l5e8 7k3gw 7mefk 7lci8 7kakw 7l30w 7k13k 7mdu8 7lbww 7k9zk 7l2fk 7k0i8 7jr0w 7l028 7jy4w 7jonk 7kzgw 7jxjk 7jo28 7mdow 7lbrk 7k9u8 7l2a8 7k0cw 7jqvk 7kzww 7jxzk 7joi8 7kzbk 7jxe8 7jnww 7jljk 7jky8 7lbvk 7l2e8 7k0gw 7lbq8 7l28w 7k0bk 7kza8 7jxcw 7jnvk"⟩
def missed14 : List ℕ := (parse code14 (readList readNat)).getD []
theorem parsed14 : (parse code14 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code14 missed14
theorem complete14 : sorted (keys 7 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked14.val.get i))++missed14) := by native_decide

def missed15 : List ℕ := []
theorem complete15 : sorted (keys 7 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked15.val.get i))++missed15) := by native_decide

def code16 : Payload := ⟨76, "23 5iyww 5dpa8 5ipfk 5dfsw 5dmww 5ddfk 5d3y8 5j88w 5k0ow 5iyrk 5dp4w 5ipa8 5ehkw 5dfnk 597y8 5jybk 5iwe8 5dmrk 5imww 5ef7k 5dda8 595kw 5d3sw 58w3k 5ikjk 5daww 5937k 5d1fk 58tq8 5ivsw 5imbk 5dcow 5d37k 5ijy8 5ivnk 5dm0w 5eegw 5dcjk 5d328 58vcw 5ijsw 5ec3k 5da68 5d0ow 58szk 5cybk 5d9kw 5d03k 80s3k 80im8 7v8zk 7uzi8 80g8w 80ry8 7vibk 80igw 7wark 7v8u8 7uzcw 7qrnk 80g3k 7w8e8 7v6gw 7uwzk 7qpa8 7uum8 7v5vk 7uwe8 7uu0w 7v5q8 7qy0w 7uw8w 7qojk 7utvk 7qm68"⟩
def missed16 : List ℕ := (parse code16 (readList readNat)).getD []
theorem parsed16 : (parse code16 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code16 missed16
theorem complete16 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked16.val.get i))++missed16) := by native_decide

def missed17 : List ℕ := []
theorem complete17 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked17.val.get i))++missed17) := by native_decide

def code18 : Payload := ⟨165, "4k 5kd8w 5jbbk 5f3m8 5k3rk 5j1u8 5eu4w 5ds7k 5kavk 5j8y8 5f18w 5k1e8 5izgw 5errk 5dpu8 59i4w 5ipzk 5eia8 5dgcw 598nk 586q8 5jz0w 5ix3k 5epe8 5dngw 5inm8 5efww 5ddzk 596a8 584cw 5d4i8 57uvk 5kaa8 5j8cw 5k0sw 5iyvk 5er68 5dp8w 5ipe8 5dfrk 5jyfk 5iwi8 5eosw 5dmvk 5in0w 5efbk 5dde8 595ow 583rk 5d3ww 57ua8 5iknk 5db0w 5d1jk 5iyow 5iwbk 5imu8 5dd7k 5ka4w 5j87k 5k0nk 5iyq8 5er0w 5dp3k 59he8 5ip8w 5ehjk 5dfm8 597ww 5jya8 5iwcw 5eonk 5dmq8 59f0w 5imvk 5ef68 5dd8w 595jk 583m8 5d3rk 58w28 57u4w 5iki8 5ecsw 5davk 59368 5818w 5d1e8 57rrk 5ivrk 5ima8 5dcnk 594y8 5d368 5ijww 5daa8 5d0sw 57r68 5d0m8 826fk 814i8 7wwsw 81wy8 80v0w 7wnbk 7vle8 7rdow 80ljk 7wdu8 7vbww 7r47k 7q2a8 81ukw 80snk 7wky8 7vj0w 7rbbk 80j68 7wbgw 7v9jk 7r1u8 7pzww 7v028 7qscw 7pqfk 80gsw 7w93k 7v768 7qzgw 7pxjk 7uxow 7qpzk 7po28 7pekw 81tzk 80s28 7wkcw 7vifk 80ikw 7wavk 7v8y8 7r18w 7pzbk 7uzgw 7ppu8 80g7k 7w8i8 7v6kw 7qyvk 7pwy8 7ux3k 7qpe8 7pngw 7pdzk 7uuq8 7pl3k 7pbm8 80rvk 80ie8 7v8rk 7uza8 80g0w 7v6e8 7uwww 7pna8"⟩
def missed18 : List ℕ := (parse code18 (readList readNat)).getD []
theorem parsed18 : (parse code18 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code18 missed18
theorem complete18 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked18.val.get i))++missed18) := by native_decide

def missed19 : List ℕ := []
theorem complete19 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked19.val.get i))++missed19) := by native_decide

def code20 : Payload := ⟨38, "11 5izbk 5iykw 5iw7k 5imq8 5dd3k 5ivgw 5ilzk 5eea8 5dccw 5ijm8 5ebww 5d9zk 592a8 580cw 5d0i8 58ssw 57qvk 57he8 80uvk 80si8 80j0w 7v9e8 80rrk 80ia8 7wakw 7v8nk 80fww 7v6a8 7uwsw 7pn68 80f68 7v5jk 7uw28 7pmfk 7utow 7pk28 7pakw"⟩
def missed20 : List ℕ := (parse code20 (readList readNat)).getD []
theorem parsed20 : (parse code20 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code20 missed20
theorem complete20 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked20.val.get i))++missed20) := by native_decide

def missed21 : List ℕ := []
theorem complete21 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked21.val.get i))++missed21) := by native_decide

def code22 : Payload := ⟨127, "3i 5kci8 5jakw 5j13k 5k9jk 5j7m8 5k028 5iy4w 5eqfk 5doi8 5ionk 5df0w 5k9e8 5j7gw 5ezrk 5jzww 5ixzk 5eqa8 5docw 59gnk 5ioi8 5egsw 5devk 59768 5iv0w 5enbk 5dle8 5iljk 5edu8 5dbww 5947k 5d2fk 5jwsw 5iuvk 5en68 5dl8w 59djk 5ile8 5edow 5dbrk 59428 5824w 5d2a8 58ukw 57snk 5iifk 5d8sw 5913k 5czbk 58rm8 57pow 5iuu8 5dbq8 5cz4w 5iyq8 5dfm8 5ivm8 5im4w 5dci8 594sw 5ij0w 5d9e8 591ow 5czww 57qa8 825ow 813rk 7ww28 81w7k 80ua8 7wmkw 7vknk 7rcy8 80ksw 7vb68 7r3gw 81t8w 80rbk 7wjm8 7vhow 80hu8 7wa4w 7v87k 7r0i8 7pykw 7uyq8 7pp3k 81t3k 80r68 7wjgw 7vhjk 7r9u8 80how 7w9zk 7v828 7r0cw 7pyfk 7uykw 7qqvk 7poy8 80eq8 7w70w 7v53k 7qxe8 7pvgw 7uvm8 7plzk 7pci8 80ekw 7w6vk 7v4y8 7qx8w 7pvbk 7uvgw 7qnrk 7plu8 7pccw 7usi8 7pivk 7p9e8 80r4w 7v80w 80ejk 7v4ww 7uvfk 7plsw 7usbk"⟩
def missed22 : List ℕ := (parse code22 (readList readNat)).getD []
theorem parsed22 : (parse code22 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code22 missed22
theorem complete22 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked22.val.get i))++missed22) := by native_decide

def missed23 : List ℕ := []
theorem complete23 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked23.val.get i))++missed23) := by native_decide

def code24 : Payload := ⟨132, "3n 5k7rk 5j5u8 5itzk 5k768 5jvbk 5ite8 5elow 5djrk 5ihjk 5d7ww 5k70w 5j53k 5jv68 5it8w 5eljk 5djm8 59bww 5ihe8 5e9ow 5d7rk 59028 5jukw 5isnk 5eky8 5dj0w 5igsw 5e93k 5d768 58zgw 5jufk 5isi8 5eksw 5divk 59b68 5ignk 5e8y8 5d70w 58zbk 57xe8 5cv68 57ljk 5ig28 5e8cw 5d6fk 58yq8 5cukw 57ky8 5isgw 5diu8 5igm8 5d6zk 5cv4w 5d68w 5cue8 5iwcw 5davk 5ijww 5daa8 5ivm8 5ijrk 5da4w 592fk 57onk 5ij0w 5d9e8 591ow 5cxjk 57nww 823bk 811e8 81rgw 80pjk 7whu8 7vfww 7r87k 80dow 7w5zk 7v428 7qwcw 80oy8 80d3k 7w5e8 7v3gw 7qvrk 7ptu8 7urm8 7phzk 81qq8 80osw 7wh3k 7vf68 7r7gw 80cy8 7w58w 7v3bk 7qvm8 7ptow 7urgw 7phu8 80ccw 7w4nk 7v2q8 7qv0w 7pt3k 7uqvk 7qj68 7ph8w 80c7k 7w4i8 7v2kw 7quvk 7psy8 7uqq8 7qj0w 7ph3k 7p58w 7uq4w 7pgi8 7p4nk 80ork 80cww 7w57k 7v3a8 80c68 7v2jk 7uqow 7ph28 7pggw 7upy8 7pgbk 7p4gw"⟩
def missed24 : List ℕ := (parse code24 (readList readNat)).getD []
theorem parsed24 : (parse code24 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code24 missed24
theorem complete24 : sorted (keys 4 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked24.val.get i))++missed24) := by native_decide

def missed25 : List ℕ := []
theorem complete25 : sorted (keys 4 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked25.val.get i))++missed25) := by native_decide

def code26 : Payload := ⟨126, "3h 5k3sw 5fw3k 5eu68 5eibk 5k0u8 5ipfk 5ehq8 5k0ow 5fszk 5er28 5ipa8 5ehkw 5a9vk 5dfnk 597y8 5eoow 5ef7k 5d3sw 58w3k 5fq0w 5eo3k 5imbk 5eem8 5d37k 58vi8 5ec8w 5d0u8 5jxkw 5fpvk 5ivnk 5eny8 5im68 5eegw 5a6rk 5dcjk 594u8 5d328 58vcw 57tfk 5ijsw 5ec3k 592gw 5d0ow 58szk 57hkw 5ebi8 5d03k 58se8 57gzk 5eekw 58vgw 5fpu8 5enww 5im4w 5eefk 5a6q8 5dci8 594sw 57te8 5ec28 592fk 5d0nk 58sy8 57r0w 57hjk 5a3m8 591ow 5czww 58s7k 57qa8 57gsw 58pu8 57efk 81wzk 7xpa8 7wncw 80lkw 7wdvk 7s668 7vby8 7r48w 7wkzk 7wbi8 7v03k 7qse8 80im8 7waww 7uzi8 7qrsw 81tvk 7xm68 7wk8w 80igw 7wark 7s328 7v8u8 7r14w 7uzcw 7qrnk 7ppq8 7w8e8 7qyrk 7uwzk 7qpa8 7pdvk 7w7sw 7uwe8 7qoow 7pda8 7uu0w 80fcw 7w7nk 7rzy8 7v5q8 7qy0w 7uw8w 7qojk 7pmm8 7pd4w 7utvk 7qm68 7park 7uta8 7qlkw 7pa68"⟩
def missed26 : List ℕ := (parse code26 (readList readNat)).getD []
theorem parsed26 : (parse code26 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code26 missed26
theorem complete26 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked26.val.get i))++missed26) := by native_decide

def missed27 : List ℕ := []
theorem complete27 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked27.val.get i))++missed27) := by native_decide

def code28 : Payload := ⟨268, "7f 5lf68 5kd8w 5g5jk 5f3m8 5k3rk 5fw28 5j1u8 5eu4w 5amfk 5ds7k 59ki8 5kavk 5g368 5k1e8 5ftow 5izgw 5errk 5ak28 5ipzk 5eia8 5aakw 5dgcw 598nk 5efww 5d4i8 58wsw 5lc7k 5kaa8 5g2kw 5k0sw 5ft3k 5iyvk 5er68 5ajgw 5ipe8 5ehow 5a9zk 5dfrk 59828 5jyfk 5fqq8 5eosw 5in0w 5efbk 5a7m8 5dde8 595ow 5d3ww 58w7k 57ua8 5eeq8 5d3bk 58vm8 5ka3k 5g2e8 5k0m8 5fsww 5iyow 5eqzk 5aja8 5ip7k 5ehi8 5a9sw 5dfkw 597vk 5jy8w 5fqjk 5eom8 5imu8 5ef4w 5a7fk 5dd7k 595i8 5d3q8 58w0w 57u3k 5fpy8 5eo0w 5im8w 5eejk 5a6u8 5dcm8 594ww 5d34w 58vfk 57ti8 5d0rk 58t28 57hnk 5eecw 5d2y8 58v8w 5lc28 5ka4w 5g2fk 5f0i8 5k0nk 5fsy8 5iyq8 5er0w 5ajbk 5dp3k 59he8 5ip8w 5ehjk 5a9u8 5dfm8 597ww 585zk 5jya8 5fqkw 5iwcw 5eonk 5agy8 5imvk 5ef68 5a7gw 5dd8w 595jk 5d3rk 58w28 57u4w 5ecsw 5d1e8 58tow 57ia8 5jxow 5fpzk 5ivrk 5eo28 5agcw 5ima8 5eekw 5a6vk 5dcnk 594y8 5d368 58vgw 57tjk 5ec7k 592kw 5d0sw 58t3k 57how 5jxi8 5fpsw 5ivkw 5envk 5ag68 5im3k 5eee8 5a6ow 5dcgw 594rk 5d2zk 58va8 57tcw 5ec0w 5a4bk 592e8 5d0m8 58sww 57qzk 57hi8 5ebfk 5d00w 58sbk 57gww 58s4w 57gq8 838cw 826fk 7xyq8 7wwsw 81wy8 7xp8w 80v0w 7wnbk 7sfm8 7vle8 7rdow 80ljk 7wdu8 7s64w 7vbww 7r47k 7q2a8 81ukw 7xmvk 80snk 7wky8 7sd8w 80j68 7wbgw 7s3rk 7v9jk 7r1u8 7v028 7qscw 7pqfk 7w93k 7uxow 7qpzk 7pekw 81tzk 7xma8 80s28 7wkcw 7scnk 80ikw 7wavk 7s368 7v8y8 7r18w 7uzgw 7qrrk 7ppu8 80g7k 7w8i8 7s0sw 7v6kw 7qyvk 7ux3k 7qpe8 7pngw 7pdzk 7w7ww 7uwi8 7qosw 7pde8 81tsw 7xm3k 80rvk 7wk68 7scgw 80ie8 7waow 7s2zk 7v8rk 7r128 7uza8 7qrkw 7ppnk 80g0w 7w8bk 7s0m8 7v6e8 7qyow 7uwww 7qp7k 7pna8 7pdsw 7w7q8 7s00w 7v5sw 7qy3k 7uwbk 7qom8 7pmow 7pd7k 7uty8 7qm8w 7pau8 7w7jk 7uw4w 7qofk 7pd0w"⟩
def missed28 : List ℕ := (parse code28 (readList readNat)).getD []
theorem parsed28 : (parse code28 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code28 missed28
theorem complete28 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked28.val.get i))++missed28) := by native_decide

def missed29 : List ℕ := []
theorem complete29 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked29.val.get i))++missed29) := by native_decide

def code30 : Payload := ⟨97, "2o 5k3m8 5fvww 5etzk 5ei4w 5k0i8 5fssw 5iykw 5eqvk 5ip3k 5ehe8 5a9ow 5dfgw 597rk 5ef0w 5d3m8 58vww 5jxe8 5fpow 5enrk 5ilzk 5eea8 5a6kw 5dccw 594nk 5d2vk 58v68 57t8w 5ijm8 5ebww 5a47k 5d0i8 58ssw 57qvk 57he8 5ehcw 5ee8w 5d2u8 58v4w 5eb4w 5d97k 591i8 5czq8 58s0w 57q3k 57gm8 5czww 58s7k 57gsw 81wsw 7xp3k 7wn68 80le8 7wdow 7s5zk 7vbrk 7r428 7wbbk 7uzww 7qs7k 81tow 7xlzk 7wk28 80ia8 7wakw 7s2vk 7v8nk 7r0y8 7uz68 7qrgw 7ppjk 7w87k 7uwsw 7qp3k 7pdow 80f68 7w7gw 7rzrk 7v5jk 7qxu8 7uw28 7qocw 7pmfk 7pcy8 7utow 7qlzk 7pakw 7wajk 7uz4w 7qrfk 7w7fk 7uw0w 7qobk 7pcww 7usww 7ql7k 7p9sw"⟩
def missed30 : List ℕ := (parse code30 (readList readNat)).getD []
theorem parsed30 : (parse code30 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code30 missed30
theorem complete30 : sorted (keys 2 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked30.val.get i))++missed30) := by native_decide

def missed31 : List ℕ := []
theorem complete31 : sorted (keys 2 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked31.val.get i))++missed31) := by native_decide

def code32 : Payload := ⟨200, "5j 5hnbk 5hbgw 5c1u8 5havk 5c18w 5bpe8 5bosw 5hk7k 5cakw 5haq8 5c13k 5hhu8 5h8cw 5byq8 5bp8w 56fm8 5bmvk 563rk 5h7rk 5by4w 5bonk 56f0w 5bvrk 5bma8 56368 5blow 562kw 5hh3k 5c7gw 5h7m8 5bxzk 56ocw 5boi8 56evk 5h58w 5bvm8 5bm4w 56ci8 5630w 5bjrk 560nk 5h4nk 5bv0w 5bljk 56bww 562fk 5bj68 569jk 56028 55zgw 5haow 5c128 5bp7k 5h7q8 5by3k 5bom8 5bm8w 5h7kw 5bxy8 5bogw 56eu8 5bvkw 5bm3k 56cgw 562zk 5bli8 56bvk 562e8 5h4gw 5buu8 5blcw 56bq8 5628w 5bizk 569cw 55zvk 5bie8 55za8 5bofk 5blbk 5627k 55z3k 5ip8w 5dfm8 5d3rk 5dcnk 5d368 5im4w 5dci8 5d30w 57te8 5d0nk 57hjk 5d9jk 5d028 57gy8 5ij0w 5d9e8 5czww 57qa8 57gsw 5cxjk 57efk 5cwy8 57du8 5d2zk 5d00w 5czvk 57grk 5cwrk 57dnk 7zgi8 7z70w 7txe8 7ze4w 7z4nk 7tv0w 7tljk 7obww 7z428 7tufk 7tky8 7obbk 7ts28 7tikw 7nzgw 7thzk 7nyvk 7zde8 7u3rk 7z3ww 7tua8 7oknk 7tksw 7ob68 7z1jk 7trww 7tifk 7o8sw 7nzbk 7tg28 7nwy8 7z0y8 7trbk 7thu8 7o87k 7nyq8 7tfgw 7o5u8 7nwcw 7tevk 7nvrk 7z0sw 7tr68 7ohjk 7thow 7o828 7nykw 7tfbk 7o5ow 7nw7k 7ntu8 7teq8 7o53k 7nvm8 7nt8w 7z3vk 7tu8w 7tkrk 7ob4w 7trvk 7tie8 7o8rk 7nza8 7tra8 7thsw 7o868 7nyow 7tffk 7z0rk 7tr4w 7thnk 7o80w 7nyjk 7tfa8 7o5nk 7nw68 7teow 7o528 7nvkw 7tejk 7o4ww 7nvfk 7nt28 7nsgw 7thm8 7nyi8 7nve8 7nsa8"⟩
def missed32 : List ℕ := (parse code32 (readList readNat)).getD []
theorem parsed32 : (parse code32 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code32 missed32
theorem complete32 : sorted (keys 6 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked32.val.get i))++missed32) := by native_decide

def missed33 : List ℕ := []
theorem complete33 : sorted (keys 6 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked33.val.get i))++missed33) := by native_decide

def code34 : Payload := ⟨123, "3e 5j8zk 5f1a8 5dpvk 5dni8 5j8e8 5iwjk 5dmww 5j88w 5f0jk 5dp4w 5iwe8 5eoow 5dmrk 59f28 5ef7k 5dda8 583nk 5daww 581a8 5ivsw 5dm68 5ec8w 5dabk 580ow 5d0u8 5cygw 5ivnk 5eny8 5dm0w 59ebk 5im68 5dcjk 582ww 5ijsw 5ec3k 5da68 592gw 580jk 5d0ow 57r28 5cybk 57oow 5ebi8 5d9kw 57zy8 5cxq8 57o3k 5dm4w 5daa8 5ivm8 5enww 5dlzk 59ea8 5dci8 582vk 5ec28 5da4w 592fk 580i8 5d0nk 57r0w 5cya8 57onk 5d9jk 57zww 5d9e8 591ow 57zrk 57qa8 58pu8 57nww 57c28 57nbk 814jk 7wwu8 7vlfk 80sow 7wkzk 7vj28 7rbcw 7v9kw 7pzy8 7v77k 7pxkw 80s3k 7vigw 7v6m8 7pwzk 80ry8 7wk8w 7vibk 7ram8 7v8u8 7pz7k 80g3k 7w8e8 7v6gw 7qyrk 7pwu8 7uwzk 7pncw 7uum8 7pkzk 7v5vk 7pw8w 7uu0w 7pke8 80fcw 7w7nk 7v5q8 7qy0w 7pw3k 7uw8w 7pmm8 7utvk 7qm68 7pk8w 7park 7p8e8 7uta8 7pjnk 7p7sw"⟩
def missed34 : List ℕ := (parse code34 (readList readNat)).getD []
theorem parsed34 : (parse code34 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code34 missed34
theorem complete34 : sorted (keys 0 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked34.val.get i))++missed34) := by native_decide

def missed35 : List ℕ := []
theorem complete35 : sorted (keys 0 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked35.val.get i))++missed35) := by native_decide

def code36 : Payload := ⟨277, "7o 5kmq8 5gf0w 5kd8w 5jbbk 5f3m8 5ds7k 5kavk 5g368 5j8y8 5f18w 5atjk 5k1e8 5izgw 5errk 5dpu8 59i4w 5dgcw 586q8 5jz0w 5ix3k 5epe8 5dngw 59frk 5inm8 5efww 5ddzk 596a8 584cw 5kaa8 5j8cw 5f0nk 5iyvk 5er68 5dp8w 59hjk 5jyfk 5iwi8 5eosw 5dmvk 59f68 5in0w 5efbk 5dde8 595ow 583rk 57ua8 5iknk 5ecy8 5db0w 593bk 581e8 5d1jk 57rww 5dma8 59ekw 5dafk 580sw 5ka3k 5j868 5f0gw 5iyow 5eqzk 5dp28 59hcw 5iwbk 5eom8 5dmow 59ezk 5imu8 5ef4w 5dd7k 595i8 583kw 5ecrk 5dau8 5934w 5817k 5d1cw 57rq8 5ivq8 5eo0w 5dm3k 59ee8 5dcm8 582zk 5ec68 5da8w 592jk 580m8 5d0rk 57r4w 57ork 5dlww 59e7k 582sw 5da28 580fk 5ka4w 5g2fk 5j87k 5f0i8 5assw 5iyq8 5er0w 5dp3k 59he8 5dfm8 585zk 5jya8 5fqkw 5iwcw 5eonk 5agy8 5dmq8 59f0w 5imvk 5ef68 5dd8w 595jk 583m8 5d3rk 57u4w 5iki8 5ecsw 5davk 59368 5818w 5d1e8 58tow 57rrk 5ivrk 5eo28 5dm4w 59efk 5ima8 5eekw 5dcnk 594y8 5830w 5ijww 5ec7k 5daa8 592kw 580nk 5d0sw 58t3k 57r68 5cyfk 57osw 5d9ow 58028 5ivkw 5envk 5dly8 59e8w 5eee8 5dcgw 594rk 582u8 5ijq8 5ec0w 5da3k 592e8 580gw 5d0m8 58sww 57qzk 5cy8w 58qjk 57om8 5d9i8 591sw 57zvk 5cxnk 57o0w 57zow 57nu8 826fk 7xyq8 814i8 7wwsw 7sp3k 81wy8 80v0w 7wnbk 7vle8 7rdow 7vbww 7q2a8 81ukw 7xmvk 80snk 7wky8 7sd8w 7vj0w 7rbbk 80j68 7wbgw 7v9jk 7r1u8 7pzww 7v028 7pqfk 80gsw 7w93k 7v768 7qzgw 7pxjk 7uxow 7qpzk 7po28 81tzk 80s28 7wkcw 7vifk 7raq8 80ikw 7wavk 7v8y8 7r18w 7pzbk 80g7k 7w8i8 7v6kw 7qyvk 7pwy8 7ux3k 7qpe8 7pngw 7uuq8 7qn0w 7pl3k 7pbm8 7v5zk 7qya8 7pwcw 7uu4w 7pki8 81tsw 80rvk 7wk68 7vi8w 7rajk 80ie8 7waow 7v8rk 7r128 7pz4w 80g0w 7w8bk 7v6e8 7qyow 7pwrk 7uwww 7qp7k 7pna8 7uujk 7qmu8 7pkww 7pbfk 7w7q8 7v5sw 7qy3k 7pw68 7uwbk 7pmow 7uty8 7qm8w 7pkbk 7pau8 7v5m8 7qxww 7pvzk 7pmi8 7utrk 7pk4w"⟩
def missed36 : List ℕ := (parse code36 (readList readNat)).getD []
theorem parsed36 : (parse code36 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code36 missed36
theorem complete36 : sorted (keys 1 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked36.val.get i))++missed36) := by native_decide

def missed37 : List ℕ := []
theorem complete37 : sorted (keys 1 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked37.val.get i))++missed37) := by native_decide

def code38 : Payload := ⟨200, "5j 5klzk 5jakw 5f2vk 5j7m8 5ezww 5doi8 5dljk 5k9e8 5g1ow 5j7gw 5ezrk 5as28 5jzww 5ixzk 5eqa8 5docw 59gnk 5iv0w 5enbk 5dle8 59dow 5edu8 5dbww 5947k 582a8 5d8y8 57zbk 5jwsw 5fp3k 5iuvk 5en68 5afgw 5dl8w 59djk 5ile8 5edow 5dbrk 59428 5824w 57snk 5iifk 5eaq8 5d8sw 5913k 57z68 5czbk 57pow 5j7fk 5ezq8 5dobk 5iuzk 5ena8 5dlcw 59dnk 5dbvk 5iuu8 5en4w 5dl7k 59di8 5ednk 5dbq8 5940w 5823k 5d8rk 59128 57z4w 5ii8w 5eajk 5d8m8 590ww 57yzk 5cz4w 58rfk 57pi8 5cw68 57mjk 5dl68 5d8kw 57yy8 57mcw 5j87k 5f0i8 5dp3k 5ivrk 5dm4w 5ivm8 5enww 5dlzk 59ea8 5dci8 582vk 5ij68 5d9jk 57zww 5ij0w 5ebbk 5d9e8 591ow 57zrk 5czww 57qa8 5cwy8 58p8w 57nbk 5dly8 5dcgw 5d9i8 5d9cw 57zq8 5czvk 57q8w 5cwrk 57n4w 57dnk 825ow 7xxzk 813rk 7ww28 7socw 80ua8 7wmkw 7vknk 7rcy8 80rbk 7wjm8 7vhow 7r9zk 7wa4w 7v87k 7r0i8 7pykw 7v58w 7pvm8 81t3k 7xle8 80r68 7wjgw 7sbrk 7vhjk 7r9u8 80how 7w9zk 7v828 7r0cw 7pyfk 7poy8 80eq8 7w70w 7v53k 7qxe8 7pvgw 7uvm8 7plzk 7pj0w 80ekw 7w6vk 7rz68 7v4y8 7qx8w 7pvbk 7uvgw 7qnrk 7plu8 7usi8 7qksw 7pivk 7p9e8 80r4w 7wjfk 7vhi8 7r9sw 7w9y8 7v80w 7pye8 7w6zk 7v528 7qxcw 7pvfk 7uvkw 80ejk 7w6u8 7v4ww 7qx7k 7pva8 7uvfk 7qnq8 7plsw 7usgw 7qkrk 7piu8 7usbk 7qkm8 7piow 7p97k 7p68w 7v4vk 7pv8w 7pink 7p628"⟩
def missed38 : List ℕ := (parse code38 (readList readNat)).getD []
theorem parsed38 : (parse code38 (readList readNat)).isSome=true := by native_decide
attribute [irreducible] code38 missed38
theorem complete38 : sorted (keys 3 0)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked38.val.get i))++missed38) := by native_decide

def missed39 : List ℕ := []
theorem complete39 : sorted (keys 3 1)=sorted
    ((List.ofFn fun i => rowKey (Leaf.checked39.val.get i))++missed39) := by native_decide

def core : Fin 40 → ℕ := ![
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  26,
  34,
  34,
  34,
  34,
  34,
  34,
  34,
  34,
  34,
  34,
  35,
  35,
  35,
  35,
  35,
  35,
  35,
  35,
  36,
  36,
  36,
  36,
  36,
  36
]

def root : Fin 40 → ℕ := ![
  0,
  0,
  1,
  1,
  2,
  2,
  3,
  3,
  4,
  4,
  5,
  5,
  6,
  6,
  7,
  7,
  0,
  0,
  1,
  1,
  2,
  2,
  3,
  3,
  4,
  4,
  0,
  0,
  1,
  1,
  2,
  2,
  6,
  6,
  0,
  0,
  1,
  1,
  3,
  3
]

def ear : Fin 40 → ℕ := ![
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1,
  0,
  1
]


def missed : Fin 40 → List ℕ := ![
  missed00,
  missed01,
  missed02,
  missed03,
  missed04,
  missed05,
  missed06,
  missed07,
  missed08,
  missed09,
  missed10,
  missed11,
  missed12,
  missed13,
  missed14,
  missed15,
  missed16,
  missed17,
  missed18,
  missed19,
  missed20,
  missed21,
  missed22,
  missed23,
  missed24,
  missed25,
  missed26,
  missed27,
  missed28,
  missed29,
  missed30,
  missed31,
  missed32,
  missed33,
  missed34,
  missed35,
  missed36,
  missed37,
  missed38,
  missed39
]

def route : Fin 40 → Σ terms : List CapacityTerm, Checked (fun p => packedCheck Leaf.actual terms p = true) := ![
  ⟨Leaf.G00.terms, Leaf.checked00⟩,
  ⟨Leaf.G01.terms, Leaf.checked01⟩,
  ⟨Leaf.G02.terms, Leaf.checked02⟩,
  ⟨Leaf.G03.terms, Leaf.checked03⟩,
  ⟨Leaf.G04.terms, Leaf.checked04⟩,
  ⟨Leaf.G05.terms, Leaf.checked05⟩,
  ⟨Leaf.G06.terms, Leaf.checked06⟩,
  ⟨Leaf.G07.terms, Leaf.checked07⟩,
  ⟨Leaf.G08.terms, Leaf.checked08⟩,
  ⟨Leaf.G09.terms, Leaf.checked09⟩,
  ⟨Leaf.G10.terms, Leaf.checked10⟩,
  ⟨Leaf.G11.terms, Leaf.checked11⟩,
  ⟨Leaf.G12.terms, Leaf.checked12⟩,
  ⟨Leaf.G13.terms, Leaf.checked13⟩,
  ⟨Leaf.G14.terms, Leaf.checked14⟩,
  ⟨Leaf.G15.terms, Leaf.checked15⟩,
  ⟨Leaf.G16.terms, Leaf.checked16⟩,
  ⟨Leaf.G17.terms, Leaf.checked17⟩,
  ⟨Leaf.G18.terms, Leaf.checked18⟩,
  ⟨Leaf.G19.terms, Leaf.checked19⟩,
  ⟨Leaf.G20.terms, Leaf.checked20⟩,
  ⟨Leaf.G21.terms, Leaf.checked21⟩,
  ⟨Leaf.G22.terms, Leaf.checked22⟩,
  ⟨Leaf.G23.terms, Leaf.checked23⟩,
  ⟨Leaf.G24.terms, Leaf.checked24⟩,
  ⟨Leaf.G25.terms, Leaf.checked25⟩,
  ⟨Leaf.G26.terms, Leaf.checked26⟩,
  ⟨Leaf.G27.terms, Leaf.checked27⟩,
  ⟨Leaf.G28.terms, Leaf.checked28⟩,
  ⟨Leaf.G29.terms, Leaf.checked29⟩,
  ⟨Leaf.G30.terms, Leaf.checked30⟩,
  ⟨Leaf.G31.terms, Leaf.checked31⟩,
  ⟨Leaf.G32.terms, Leaf.checked32⟩,
  ⟨Leaf.G33.terms, Leaf.checked33⟩,
  ⟨Leaf.G34.terms, Leaf.checked34⟩,
  ⟨Leaf.G35.terms, Leaf.checked35⟩,
  ⟨Leaf.G36.terms, Leaf.checked36⟩,
  ⟨Leaf.G37.terms, Leaf.checked37⟩,
  ⟨Leaf.G38.terms, Leaf.checked38⟩,
  ⟨Leaf.G39.terms, Leaf.checked39⟩
]

def terms (g : Fin 40) : List CapacityTerm := (route g).1

def table (g : Fin 40) : Checked (fun p => packedCheck Leaf.actual (terms g) p = true) :=
  (route g).2

theorem all_profiles (g : Fin 40) {k : ℕ} (member : k∈keys (root g) (ear g)) :
    (∃ i,rowKey ((table g).val.get i)=k) ∨ k∈missed g := by
  refine dispatch ?_ member
  fin_cases g
  · exact complete00
  · exact complete01
  · exact complete02
  · exact complete03
  · exact complete04
  · exact complete05
  · exact complete06
  · exact complete07
  · exact complete08
  · exact complete09
  · exact complete10
  · exact complete11
  · exact complete12
  · exact complete13
  · exact complete14
  · exact complete15
  · exact complete16
  · exact complete17
  · exact complete18
  · exact complete19
  · exact complete20
  · exact complete21
  · exact complete22
  · exact complete23
  · exact complete24
  · exact complete25
  · exact complete26
  · exact complete27
  · exact complete28
  · exact complete29
  · exact complete30
  · exact complete31
  · exact complete32
  · exact complete33
  · exact complete34
  · exact complete35
  · exact complete36
  · exact complete37
  · exact complete38
  · exact complete39

theorem row_checked (g : Fin 40) (i : Fin (table g).val.size) :
    leafCheck Leaf.actual (((table g).val.get i).toLeaf (terms g)) = true :=
  packed_sound ((table g).property i)

end DiskCovering.N24.B14.LeafRoutes
