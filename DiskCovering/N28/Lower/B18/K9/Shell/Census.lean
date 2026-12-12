module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B18.K9.Shell
public import DiskCovering.N28.Lower.Classification.OriginalRings
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Classification.OriginalRings

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Census
open DiskCovering.N28.Lower.B18.K9.NineShell (keyGroups)
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨160, "4f 57mnx4l0hb075f 57mnzvyv6vu3ar 57mnzvyv6vvho3 57mnzvyv6vvhv6 57mnzvyv75sa43 57mnzvyv75tohf 57mnzvyv75tooi 57mnzvyx5myjw3 57mnzvyx5mzy9f 57mnzvyx5wwqpf 57mnzvyx5wy52r 57mnzvyx5wy59u 57mnzwcubrk303 57mnzwcubrlhdf 57mnzwcuc1jo6r 57mnzwcwaiojlf 57mnzwcwaipxyr 57mnzwcwaipy5u 57mnzwcwasmqer 57mnzwcwaso4s3 57mnzwcwaso4z6 57mnzwcwaspj5f 57mnzwcwaspjci 57mnzwcy9jsldf 57mo2ncpwgnzg3 57mo2ncpwqnkmr 57mo2ncrvhs183 57mo2nqp1cdz5f 57mo2nqp1cfdir 57mo2nqp1mdkc3 57mo2nqr03ifqr 57mo2nqr03ju43 57mo2nqr03jub6 57mo2nqr0dgmk3 57mo2nqr0di0xf 57mo2nqr0di14i 57mo2nqr0djfar 57mo2nqr0ng7qr 57mo2nqsz4mhir 57mo2o4q5980mr 57mo2o4s40ch83 57n7mmh930ep83 57n7mmh930g3lf 57n7mmh93aeaer 57n7mmhb21ir03 57n7mmva6x8qpf 57n7pdv3sl8ldf 57n7pdv3sv86k3 57n7pdv5rmcn5f 57n7pe92xgyl2r 57n7pe92xgzzg3 57n7pe92xqy69f 57n7pe94w831o3 57n7pe94w84g1f 57n7pe94wi18hf 57n7pe94wi2mur 5bi9oepnnee0c3 5bi9oepnnefepf 5bi9oepnnefewi 5bi9oepnnoc75f 5bi9oepnnodlir 5bi9oepnnodlpu 5bi9oeppm5igxf 5bi9oeppm5jvar 5bi9oeppmfgnqr 5bi9oeppmfi243 5bi9oeppmfi2b6 5bi9oeppmfjgoi 5bi9of3msa401f 5bi9of3msa5eer 5bi9of3msk3l83 5bi9of3or18gmr 5bi9of3or19v03 5bi9of3or19v76 5bi9of3orb6ng3 5bi9of3orb81tf 5bi9of3orb820i 5bi9of3orb9g6r 5bi9of3orl68mr 5bi9of3qq2cier 5bi9r63icz7whf 5bi9r63icz9aur 5bi9r63id97ho3 5bi9r63kc0by9f 5bi9r6hhhuxw6r 5bi9r6hhhuzak3 5bi9r6hhi4xhdf 5bi9r6hjgm2cs3 5bi9r6hjgm3r5f 5bi9r6hjgw0jlf 5bi9r6hjgw1xyr 5bitb581jiym9f 5bitb581jj00mr 5bitb581jj00tu 5bitb581jswt2r 5bitb581jsy7g3 5bitb581jsy7n6 5bitb583ia32ur 5bitb583ia4h83 5bitb583ik19o3 5bitb583ik2o1f 5bitb583ik2o8i 5bitb583ik42er 5bitb583iu0uur 5bitb5m0oeolyr 5bitb5m0oeq0c3 5bitb5m0ooo75f 5bitb5m2n5t2k3 5bitb5m2n5ugxf 5bitb5m2nfr9df 5bitb5m2nfsnqr 5bitdwlw93sier 5bitdwlw93tws3 5bitdwlw93twz6 5bitdwlw9dqp83 5bitdwlw9ds3lf 5bitdwlw9ds3si 5bitdwlw9dthyr 5bitdwly7uwz03 5bitdwly7uyddf 5bitdwly84v5tf 5bitdwly84wk6r 5bitdwzvdzii43 5bitdwzvdzjwhf 5bitdwzvdzjwoi 5bitdwzve9goxf 5bitdwzve9i3ar 5bitdwzxcqmypf 5bitdwzxcqod2r 5bitdwzxd0l5ir 5bitdwzxd0mjw3 5bitdwzxd0mk36 5bitdwzxd0ny9f 5bitdwzxd0nygi 5bitdwzxdakqpf 5bitdwzxdakqwi 5bitdwzxdam52r 5bitdwzxdam59u 5bitdwzzbrr0hf 5bitdwzzbrr0oi 5bitdwzzbrseur 5bitdwzzbrsf1u 5bitdwzzc1p7ar 5bitdwzzc1p7hu 5bitdwzzc1qlo3 5bitdxdwhwcjsi 5bitdxdwhwdxyr 5bitdxdwhwdy5u 5bitdxdwi6aqer 5bitdxdwi6aqlu 5bitdxdwi6c4s3 5bitdxdygnh0du 5bitdxdygniek3 5bitdxdygxf703 5bitgods2vemur 5bitgods2ven1u 5bitgods2vg183 5bitgodu1ckwtu 5feyry0zj5f0oi"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (Classification.AnnularCheck.key .b18 (appendDigits "" w)) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 159 := by native_decide

private theorem slice0 : slice 18 9 0 route = true := by native_decide
private theorem slice1 : slice 18 9 1 route = true := by native_decide
private theorem slice2 : slice 18 9 2 route = true := by native_decide
private theorem slice3 : slice 18 9 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 18 9 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=18) (hk : A.rim.size=9)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    : ∃ (rev : Bool) (S : Reading 9 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (by intro h; omega) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim (Classification.OriginalRings.original_18_9 A hb hQ ho hn hu.le S
      (present_mem id priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Census
