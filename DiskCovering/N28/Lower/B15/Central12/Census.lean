module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B15.Central12
public import DiskCovering.N28.Lower.Classification.OriginalRings
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Classification.OriginalRings

@[expose] public section

namespace DiskCovering.N28.Lower.B15.Central12.Census
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨154, "49 1g1viu5uutc9k13ihpu 1g1vjlql16mrxh15f76 1g1vjlqlktdabd5q14i 1g1vjlqlktdoaibct9u 1g20yxk05c2x5cakkz6 1g20zp4qbmm1m3w7rci 1g20zp4qbpdfgth1nhu 1g20zp4qbpdfgth31v6 1g20zp4qbpdfis86436 1g20zp4qbpdfis87igi 1g20zp4qbpdfisi5p9u 1g20zp4qbpdthx3xi5u 1g20zp4qbpdthxdvoz6 1g20zp4qv9ck1yry88i 1g20zp4qvc3xwocs4du 1g20zp4qvc3xwomqb76 1g20zp4qvc3xwomqbe9 1g20zp4qvc4btuhdnhu 1g20zp4qvc4bvt8i436 1g20zp4qvc4bvtiewj6 1g20zp4qvc4bvtigawi 1g20zp4qvc4bvtigb3l 1g20zp4qvc4bvtihp9u 1g20zp4qvc4bvtihpgx 1g20zp4qvc4bxrzmkoi 1g20zp4qvc4bxs9krox 1g20zp4qvc4bxs9m629 1g20zp4qvevbrdxm0j6 1g20zp4qvevpshuenu9 1g20zp4qvevpshug27l 1g20zp8lxdw6b8qrfhu 1g20zp8lxdwkadwfm0i 1g20zp8lxdwkadwfm7l 1g20zp8mh0mop4vc1f6 1g20zp8mh0n2o9r214i 1g20zp8mh0n2oa0ytki 1g20zp8mh0n2oa107xu 1g20zp8mh0n2oa1084x 1g20zp8mh0n2oa11mb6 1g20zp8mh0n2oa11mi9 1g20zp8mh0n2q8i6hpu 1g20zp8mh0n2q8s633l 1g20zp8mh3e2jug5xki 1g20zp8mh3e2juq44du 1g20zp8mh3e2juq44kx 1g20zp8mh3egizbvx9u 1g20zp8mh3egizlu436 1g20zp8mh3egizlu4a9 1g20zp8mh3egizlvigi 1g20zp8mh3egizlvinl 1g20zp8mh3egky30dv6 1g20zp8mh3egkycykoi 1g20zp8mh3egkycykvl 1g20zp8mh3egkyczz1u 1g20zp8mh3egkyczz8x 1g20zp8mh3egkymwrox 1g20zp8mh3eui4hk3zl 1g20zp8n0ndl265ktv6 1g20zp8n0ndl265ku29 1g210gpgi2nxw85ufxu 1g210gph1pega4af1v6 1g210gph1peu99651ki 1g210gph1peu99g1u0i 1g210gph1peu99g38du 1g210gph1peu99g38kx 1g210gph1peub7x9i5u 1g210gph1s5u4tv8y0i 1g210gph1s683z0x4j6 1g210gtc3r6ooooecz6 1g210gtcndx72ksyywi 1g210gtcndxl1pooylu 1g210gtcndxl1pylr1u 1g210gtcndxl1pyn5f6 1g210gtcndxl1pyn5m9 1g210gtcngokxadsv1u 1g210gtcngoywf9iur6 1g210gtcngoywfjh1ki 1g210gtcngoywfjh1rl 1g210gtcngoyye0nbci 1g210gtcngoyyeali5u 1g210gtcngoyyealicx 1g210gtcngoyyeamwj6 1g210gtd70npggxjktu 1g210gtd70o3flt9kj6 1g210gtd70o3fm37rci 1g210gtd70o3fm37rjl 1g210gtd70o3hkke14i 1g210gtd73f3b6idgz6 1g210gtd73fhabe3goi 1g210gtd73fhabo1nhu 1g210gtd73fhabo1nox 1g210gtd73fhca57x9u 1g210gtd73fhcaf6436 1g210gtd73fhcaf7igi 1g210gtd73fv9gjrn76 1g210gtd73fv9gjt1ki 1g210gtd73fvbf0xwz6 1g210gtd73fvbfaw3si 1g210gtd73fvbfaxi5u 1g210gtd73fvbfkvoz6 1g26fsmr7wmtwjxs4du 1g26fsmr7wmtwjxtir6 1g26fsmrrjdcag2cqb6 1g26fsmrrjdcag2e4oi 1g26fsmrrjdq7m6y9f6 1g26fsmrrjdq7m6znsi 1g26fsmrrjdq9ky44du 1g26fsmrrjdq9l80wtu 1g26fsmrrjdq9l82b76 1g26fsmrrjdqbjp8kz6 1g26fsmrrm4q55n6mgi 1g26fsmrrm4q55n80tu 1g26fsmrrm544aiy0j6 1g26fsmrrm544asusz6 1g26gk7hxwnulx8v776 1g26gk7hxwnulx8wlki 1g26gk7hxwnunvzznsi 1g26gk7hxwnunw0125u 1g26gk7hxwnunw9z8z6 1g26gk7hxwo8l24l6wi 1g26gk7hxwo8n0vpnhu 1g26gk7hxwo8n0vr1v6 1g26gk7hxwo8n15nub6 1g26gk7hxwo8n15p8oi 1g26gk7hxwo8ozmvigi 1g26gk7hxzf8ilktjxu 1g26gk7hxzf8ilkuyb6 1g26gk7hxzfmhqgjjn6 1g26gk7hxzfmhqgky0i 1g26gk7hxzfmhqqhqgi 1g26gk7hxzfmhqqj4tu 1g26gk7hxzfmjp7pelu 1g26gk7hxzfmjphnlf6 1g26gk7hxzg0gvm94j6 1g26gk7ihjer0x0bnsi 1g26gk7ihjer0xa8g8i 1g26gk7ihm64vml45ki 1g26gk7ihm64vml5jxu 1g26gk7ihm64vmv3qr6 1g26gk7ihm64xlca0j6 1g26gkbdjnydc5q9bn6 1g26gkbe3aovo33o2lu 1g26gkbe3aovo33pgz6 1h4wwot4r67m5jfqdki 1h4wwot4r67m7i6uu5u 1h4wwot4r67m7i6w8j6 1h4wwot4r6806n2ktv6 1h4wwot4r6806n2m88i 1h4wwot4r8ze1cng4du 1h4wwot4r8ze1cxeb76 1h4wwot5avpwf8s0qb6 1h4wwot5avpwf91yx4i 1h4wwox0wk8n9obnar6"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 153 := by native_decide

private theorem slice0 : slice 15 12 0 route = true := by native_decide
private theorem slice1 : slice 15 12 1 route = true := by native_decide
private theorem slice2 : slice 15 12 2 route = true := by native_decide
private theorem slice3 : slice 15 12 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 15 12 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=15) (hk : A.rim.size=12)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    (triple : (word A (Classification.AnnularOrbit.base A hk)).count 3≤1)
    : ∃ (rev : Bool) (S : Reading 12 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (fun _ => triple) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · exact False.elim (Classification.OriginalRings.original_15_12 A hb hQ ho hn hu.le S
      (present_mem id priceIndex pay))
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B15.Central12.Census
