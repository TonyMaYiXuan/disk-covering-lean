module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked10
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.Census
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨543, "f2 1121ecf9vom4d44y 11259y3smh2mvmlv 11259y3smh2mx0z7 11259y3smh2mx16a 11259y6k0bs7qxbm 11259y6keax3gx0y 1125ahqiqtuunlf7 1125ahqj4szqdl4j 1125ahqj4szqdlbm 1125ahqj4szqezoy 1125ahqj4t00d6ia 1125ahqj4uyhi1pv 1125ahqj4uyhi1wy 1125ahqj4uyhjgaa 1125ahqj4uyrg8j7 1125ahqj4uyrg8qa 1125ahqj4uyrhmwj 1125ahqj4uyrhn3m 1125ahqj4uyrj1gy 1125ahqj4uz1ftwy 1125ahqj4uz1h8aa 1125ahqj4wxim3oy 1125ahqj4wxskaia 1125ahqj4wxslovm 1125ahqjiu3n7mlv 1125ahqjiu3n7msy 1125ahqjiw2ec3ea 1125ahqjiw2oaa7m 1125ahqjiw2oboky 1125ahtainpb7h9v 1125ahtaipo2bxv7 1125ahtaipo2by2a 1125ahtaipo2dcfm 1125ahtaipoca4oj 1125ahtaipoca4vm 1125ahtaipocbj1v 1125ahtaipocbj8y 1125ahtaipoccxma 1125ahtaipom9q2a 1125ahtaipomb4fm 1125ahtairn3fzn7 1125ahtairn3fzua 1125ahtairnde6nm 1125ahtairndfl0y 1125ahtawosy1xkj 1125ahtawosy1xrm 1125ahtawosy3c4y 1125ahtawot804dv 1125ahtawot804ky 1125ahtawot81ir7 1125ahtawot81iya 1125ahtawot82xbm 1125ahtawothzprm 1125ahtawoti144y 1125ahtawqrz4kz7 1125ahtawqrz4l6a 1125ahtawqrz5zcj 1125ahtawqrz5zjm 1125ahtawqrz7dwy 1125ahtawqs92rsj 1125ahtawqs92rzm 1125ahtawqs9465v 1125ahtawqs946cy 1125ahtawqs95kj7 1125ahtawqs95kqa 1125ahtawqs95kxd 1125ahtawsr0a1bm 1125ahtbapwuvz8y 1125ahtbapx4u62a 1125ahtbapx4vkfm 1125ahtbarvw010y 1125ahw1wkdx5fea 1125ahw2ajisvf3m 1125ahw2alhjzvoy 1125ahw2alhty2ia 1125ahw2alhtzgvm 1125ahw2okmfpvea 1125ahw2okmpo27m 1125ahw2okmppgky 1125ahw2omlgtx6a 1125b1d9n8uw290y 1125b1g113kgw56a 1125b1g1f2pckqb7 1125b1g1f2pcm4oj 1125b1g1f2pcm4vm 1125b1g1f4o3ql9v 1125b1g1f4o3qlgy 1125b1g1f4odosaa 1125b1g1f4odq6nm 1125b1issxexg10y 1125b1isszdokhf7 1125b1isszdokhma 1125b1isszdyiofm 1125b1isszdyk2sy 1125b1it6yikahbm 1125b1it6yiu8o4y 1125b1it6yiua2ia 1125b1it70hlej3m 11295jsbd7k4cw8j 11295jsbd9ivhctv 11295jsbd9ivhd0y 11295jsbd9ivirea 11295jsbd9j5fjn7 11295jsbd9j5fjua 11295jsbd9j5gy0j 11295jsbd9j5gy7m 112963f1hmbd7igj 112963f1hmbd7inm 112963f1hmbn73ua 112963f1hoaebkfm 112963f1vlg8xi5v 112963f1vlg8xicy 112963f1vlg8ywj7 112963f1vlg8ywqa 112963f1vlgivoz7 112963f1vlgivp6a 112963f1vlgix3cj 112963f1vlgix3jm 112963f1vnf01yr7 112963f1vnf01yya 112963f1vnf03d4j 112963f1vnf03dbm 112963f1vnfa05kj 112963f1vnfa05rm 112963f1vnfa1jxv 112963f1vnfa1k4y 112963f1vnfa2yia 112963f1vnfjzqya 112963f1vnfk15bm 112963f1vpe160j7 112963f1vpe160qa 112963f1vpeb47jm 112963f1vpeb5lwy 112963f29mk5q59v 112963f29mk5q5gy 112963f29mk5rjn7 112963f29mk5rjua 112963f29mk5sy7m 112963f29mkfpqnm 112963f29oiww08j 112963f29oiww0fm 112963f29oiwxesy 112963f29oj6u78y 112963f29oj6vlma 112963hsvh0y1elv 112963hsvh0y1esy 112963ht9g5treb7 112963ht9g5treia 112963ht9g5tssoj 112963ht9g5tssvm 112963ht9g63pl4j 112963ht9g63plbm 112963ht9g63qzhv 112963ht9g63qzoy 112963ht9i4kvuwj 112963ht9i4kvv3m 112963ht9i4kx99v 112963ht9i4kx9gy 112963ht9i4uu1pv 112963ht9i4uu1wy 112963ht9i4uvg37 112963ht9i4uvgaa 112963ht9i4uwugj 112963ht9i4uwunm 112963ht9i54s8j7 112963ht9i54s8qa 112963ht9i54tmwj 112963ht9i54tn3m 112963ht9i54v19v 112963ht9i54v1gy 112963ht9k3c0bhv 112963ht9k3c0boy 112963ht9k3c1q2a 112963ht9k3lyib7 112963ht9k3lyiia 112963ht9k3lzwoj 112963ht9k3lzwvm 112963ht9k3m1b8y 112963ht9k3vwp4j 112963ht9k3vwpbm 112963ht9k3vy3hv 112963ht9k3vy3oy 112963ht9k3vzhv7 112963ht9k3vzi2a 112963htnfaphe0j 112963htnfaphe7m 112963htnfapisky 112963htnfazfktv 112963htnfazgz77 112963htnfazgzea 112963htnh9glulv 112963htnh9glusy 112963htnh9gn8z7 112963htnh9gn96a 112963htnh9qk1f7 112963htnh9qk1ma 112963htnh9qlfsj 112963htnh9qlfzm 112963htnh9qmu5v 112963htnh9qmucy 112963htnha0i88j 112963htnha0i8fm 112963htnha0jmlv 112963htnha0jmsy 112963htnha0l0z7 112963htnha0l16a 112963htnj87qb77 112963htnj87qbea 112963htnj87rpkj 112963htnj87rprm 112963htnj8hoi0j 112963htnj8hoi7m 112963htnj8hpwdv 112963htnj8hpwky 112963htnj8hrar7 112963htnj8hraya 112963htnj8rmotv 112963htnj8rmp0y 112963htnj8ro377 112963htnj8ro3ea 112963htnj8rphkj 112963htnj8rphrm 112963htnj91ma7m 112963htnl78ud6a 112963htnl78vrjm 112963htnl7isjzm 112963htnl7sqqsy 112963hu1gembfhv 112963hu1gembfoy 112963hu1gew9mia 112963hu1gewb0vm 112963hu1iddfw37 112963hu1iddfwaa 112963hu1iddhanm 112963hu1idne2wj 112963hu1idne33m 112963hu1idnfh9v 112963hu1kc4kcvm 112963hu1kceijoy 112963hu1kcogqia 112963kkncufnxv7 112963kkncufny2a 112963kkncufpc8j 112963kkncufpcfm 112963kkncupnj8y 112963kknet6tt0y 112963kknetgrzua 112963kl1bzbdxkj 112963kl1bzbdxrm 112963kl1bzbfbxv 112963kl1bzbfc4y 112963kl1bzbgqia 112963kl1bzldiya 112963kl1dy2ie5v 112963kl1dy2iecy 112963kl1dy2jsj7 112963kl1dy2jsqa 112963kl1dy2l73m 112963kl1dycgkz7 112963kl1dycgl6a 112963kl1dychzcj 112963kl1dychzjm 112963kl1dycjdpv 112963kl1fwto9bm 112963kl1fx3mg4y 112963klfb475bn7 112963klfb475bua 112963klfb4h3inm 112963klfd2y9s8j 112963klfd2y9sfm 112963klfd387z1v 112963klfd387z8y 112963klfd389df7 112963klff1pe90y 112963klff1zcfua 112963klff29amnm 11296n1se1b4mkoj 11296n1se1b4mkvm 11296n1se1b4nz1v 11296n1se1b4nz8y 11296n1se1bekrhv 11296n1se1bekroy 11296n1se1bem5v7 11296n1se1bem62a 11296n1se3a5qmgj 11296n1ss0gaar77 11296n1ss0gac5kj 11296n4jru1yc08j 11296n4jru1yc0fm 11296n4jru1ydesy 11296n4jru28a71v 11296n4jru28blf7 11296n4jru28blma 11296n4jrw0pggtv 11296n4jrw0pgh0y 11296n4jrw0phv77 11296n4jrw0phvea 11296n4jrw0zenn7 11296n4jrw0zenua 11296n4jrw0zg20j 11296n4jrw0zg27m 11296n4jrw0zhgdv 11296n4jrw19cugj 11296n4jrw19cunm 11296n4jrw19e8tv 11296n4jrw19e90y 11296n4jrxzgkxf7 11296n4jrxzgmbzm 11296n4jrxzqj48j 11296n4jrxzqj4fm 11296n4jrxzqkilv 11296n4jrxzqkisy 11296n4jry00ipf7 11296n4jry00ipma 11296n4k5v5l6gj7 11296n4k5v5l6gqa 11296n4k5v5l7uwj 11296n4k5v5l7v3m 11296n4k5v5v4ncj 11296n4k5v5v4njm 11296n4k5v5v61pv 11296n4k5v5v61wy 11296n4k5v5v7g37 11296n4k5v652u5v 11296n4k5v652ucy 11296n4k5v6548j7 11296n4k5v6548qa 11296n4k5v655mwj 11296n4k5x4cax4j 11296n4k5x4caxbm 11296n4k5x4ccbhv 11296n4k5x4m93xv 11296n4k5x4m944y 11296n4k5x4maib7 11296n4k5x4maiia 11296n4k5x4mbwoj 11296n4k5x4w7ar7 11296n4k5x4w7aya 11296n4k5x4w8p4j 11296n4k5x4w8pbm 11296n4k5x4wa3hv 11296n4k5z3dez3m 11296n4k5z3nd5pv 11296n4kjuaqw1f7 11296n4kjuaqw1ma 11296n4kjub0u8fm 11296n4kjw9hz3n7 11296n4kjw9hz3ua 11296n4kjw9i0i0j 11296n4kjw9i0i7m 11296n4kjw9ryotv 11296n4kjw9s0377 11296n4kjy894ysy 11296n4kjy8j35f7 11296n7b5qqk9y5v 11296n7b5qqk9ycy 11296n7b5qqu84z7 11296n7b5spbd0dv 11296n7b5spbeer7 11296n7bjpv60coj 11296n7bjpv60cvm 11296n7bjpv61r1v 11296n7bjpv61r8y 11296n7bjpvfyjhv 11296n7bjpvfyjoy 11296n7bjpvfzxv7 11296n7bjpvfzy2a 11296n7bjpvg1c8j 11296n7bjpvpwqb7 11296n7bjpvpwqia 11296n7bjpvpy4oj 11296n7bjpvpzj1v 11296n7bjru73037 11296n7bjru730aa 11296n7bjru74egj 11296n7bjru74enm 11296n7bjru75stv 11296n7bjruh2l9v 11296n7bjruh3zn7 11296n7bjtt871v7 11296n7bxp0bpxrm 11296n7bxp0brbxv 11296n7bxp0lo4dv 11296n7bxqz2szsj 11296n7bxqz2szzm 11296n7bxqz2ue5v 11296n7bxqz2vsj7 11296n7bxqzcskz7 11296n7bxsxu094j 11296n7bxsy3x1kj 11296na3blonoab7 11296na3bloxmh4j 11296na3bnnoqxpv 112976u223rkj5f7 112976u223rkj5ma 112976u223rkkjsj 112976u225qbnm0j 112976u225qbnm7m 112976u225qbp0dv 112976u225qln777 112976u2g4v7dlpv 112976u2g4v7f037 112976u2g4vhd6wj 112976u2g6u8hnhv 112976wttzks8w8j 112976wttzl2731v 112976wtu1jtbjn7 112d1p93s6el3pkj 112d28t2ioh80dv7 112d28t2iohhykoj 112d28t2iohhzz1v 112d28t2wnm3qdkj 112d28t2wnmdokdv 112d28t2wnmdpyr7 112d28t2wpl4t0z7 112d28t2wpl4ufcj 112d28t2wplesm5v 112d28vuaibok9pv 112d28vuaibyigj7 112d28vuaibyjuwj 112d28vuakapmx4j 112d28vuakapobhv 112d28vuojflcwtv 112d2siksw8332gj 112d2siksy6u7j1v 11ttw9sbzzraufxv 11ttw9sbzzraug4y 11ttw9scdyw6kfn7 11ttw9scdyw6kfua 11ttw9scdyw6lu0j 11ttw9scdyw6lu7m 11ttw9scdywgimgj 11ttw9scdywgk0tv 11ttw9scdywgk10y 11ttw9sce0uxow8j 11ttw9sce0uxowfm 11ttw9sce0uxqalv 11ttw9sce0uxqasy 11ttw9sce0v7n31v 11ttw9sce0v7n38y 11ttw9sce0v7ohf7 11ttw9sce0v7ohma 11ttw9sce2tysy0j 11ttw9scs003d2r7 11ttw9scs003eh4j 11ttw9v3rtlrebsj 11ttw9v3rtlrebzm 11ttw9v3rtlrfq5v 11ttw9v3rtlrfqcy 11ttw9v3rtm1cilv 11ttw9v3rtm1cisy 11ttw9v3rtm1dwz7 11ttw9v3rtm1dx6a 11ttw9v3rvkiisdv 11ttw9v3rvkiisky 11ttw9v3rvkik6r7 11ttw9v3rvkik6ya 11ttw9v3rvksgz77 11ttw9v3rvksgzea 11ttw9v3rvksidkj 11ttw9v3rvksidrm 11ttw9v3rvksjs4y 11ttw9v3rvl2gkdv 11ttw9v3rvl2gkky 11ttw9v3rvl2hyya 11ttw9v3rxjjlfsj 11ttw9v3rxjjlfzm 11ttw9v3rxjjmu5v 11ttw9v3rxjjmucy 11ttw9v3rxjjo8qa 11ttw9v3rxjtl0z7 11ttw9v3rxjtl16a 11ttw9v45upe8s37 11ttw9v45upe8saa 11ttw9v45upea6gj 11ttw9v45upea6nm 11ttw9v45upo6ywj 11ttw9v45upo6z3m 11ttw9v45upo8d9v 11ttw9v45upo8dgy 11ttw9v45upy6k37 11ttw9v45upy6kaa 11ttw9v45wofbfhv 11ttw9v45wofbfoy 11ttw9v45wofctv7 11ttw9v45wofcu2a 11ttw9v45wopb0oj 11ttw9v4jvtb2tkj 11ttw9v4jvtl10dv 11ttw9xvjpf90v1v 11ttw9xvjpf929f7 11ttw9xvjre05bn7 11ttw9xvjre06q0j 11ttwthua9gn3eb7 11ttwthua9gn3eia 11ttwthua9gn4soj 11ttwthua9gn4svm 11ttwthua9gx1l4j 11ttwthua9gx1lbm 11ttwthua9gx2zhv 11ttwthua9gx2zoy 11ttwthua9h716b7 11ttwthuabfo61pv 11ttwthuabfo7g37 11ttwthuo8lite0j 11ttwthuo8lite7m 11ttwthuo8liusdv 11ttwthuo8lsrktv 11ttwthuo8lsrl0y 11ttwthuo8lssz77 11ttwthuo8lsszea 11ttwthuo8lsudrm 11ttwthuo8m2r60j 11ttwthuo8m2r67m 11ttwthuo8m2skky 11ttwthuoakjw1f7 11ttwthuoakjw1ma 11ttwthuoakjxfsj 11ttwthuoakjxfzm 11ttwthuoakjyucy 11ttwthuoaktvmlv 11ttwthuoaktvmsy 11ttwthuoaktx16a 11ttwthuocjl03ea 11ttwthv29pfnfhv 11ttwthv29pfnfoy 11ttwthv29pfou2a 11ttwthv29pplmb7 11ttwthv29pplmia 11ttwthv2bogq33m 11ttwtkm23bdmvcj 11ttwtkm23bdmvjm 11ttwtkm23bnl25v 11ttwtkm25a4rbxv 11ttwtkm25a4rc4y 11ttwtkm25aepir7 11ttwtkm25aepiya 11ttwtkmg4f0hbua 11txsf94sxqnb8z7 11txsf94sxqnb96a 11txsf94sxqx9fzm 11txsf956wvszfoy"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex (appendDigits "") keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) (appendDigits "") priceIndex w || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 542 := by native_decide

private theorem slice0 : slice 16 10 0 route = true := by native_decide
private theorem slice1 : slice 16 10 1 route = true := by native_decide
private theorem slice2 : slice 16 10 2 route = true := by native_decide
private theorem slice3 : slice 16 10 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 16 10 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=16) (hk : A.rim.size=10)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    : ∃ (rev : Bool) (S : Reading 10 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (by intro h; omega) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim ((DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing.advance_excludes A S hb (by decide) hQ ho hn hu.le hz hd).1
      (present_mem (appendDigits "") priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.Census
