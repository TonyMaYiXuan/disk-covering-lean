module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B17.K9.Shell
public import DiskCovering.N28.Lower.B17.AnnularDeficit
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B17.K9.Shell
meta import DiskCovering.N28.Lower.B17.AnnularDeficit

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Census
open DiskCovering.N28.Lower.B17.K9.NineShell (at_key blocks keyGroups)
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨96, "2n 57mnx4l0hb06yb 57mnx4l2gc48xe 57mnzvkw2043eb 57mnzvyt84pmib 57mnzvyv6vsoqb 57mnzvyv6vu33n 57mnzvyv6vu3aq 57mnzvyv6vvhgz 57mnzvyv6vvho2 57mnzvyv75s9wz 57mnzvyv75sa42 57mnzvyv75toab 57mnzvyv75tohe 57mnzvyx5myjoz 57mnzvyx5wwqib 57mnzvyx5wy4vn 57mnzwcubrk2sz 57mnzwcwaiojeb 57mnzwcwasmq7n 57mnzwcwaso4kz 57mo2ncpwgnz8z 57mo2ncpwgnzg2 57mo2nqp1cdyyb 57mo2nqr03ifjn 57mo2nqr0dgmcz 57mo2nqr0di0qb 57n7mm39y4opbn 57n7mmh930ep0z 57n7pdv3sl8l6b 57n7pe92xgykvn 5bi9lnbsxtk3zn 5bi9oebmjrjjub 5bi9oeboiio0fn 5bi9oeplon9jjn 5bi9oepnneclrn 5bi9oepnnee04z 5bi9oepnnee0c2 5bi9oepnnefeib 5bi9oepnnefepe 5bi9oepnnoc6yb 5bi9oepnnoc75e 5bi9oepnnodlbn 5bi9oepnnodliq 5bi9oeppm5igqb 5bi9oeppm5igxe 5bi9oeppm5jvaq 5bi9oeppmfgnjn 5bi9oeppmfgnqq 5bi9oeppmfi1wz 5bi9of3msa3zub 5bi9of3msa401e 5bi9of3or18gfn 5bi9of3or18gmq 5bi9of3orb6n8z 5bi9of3orb81mb 5bi9r63icz7wab 5bi9r6hhhuxvzn 5bi9r6hjgm2ckz 5bitb57zkhvynn 5bitb57zkru5gz 5bitb581j90f8z 5bitb581jix7oz 5bitb581jiym2b 5bitb581jiym9e 5bitb581jj00fn 5bitb581jj00mq 5bitb581jswsvn 5bitb581jswt2q 5bitb581jsy78z 5bitb583ia32nn 5bitb583ia32uq 5bitb583ik19gz 5bitb583ik2nub 5bitb5m0oeolrn 5bitb5m2n5t2cz 5bitdwlw93r3ub 5bitdwlw93si7n 5bitdwlw93sieq 5bitdwlw93twkz 5bitdwlw93tws2 5bitdwlw9dqp0z 5bitdwlw9dqp82 5bitdwlw9ds3eb 5bitdwly7uwysz 5bitdwly84v5mb 5bitdwzvdzihwz 5bitdwzvdzii42 5bitdwzvdzjwab 5bitdwzve9goqb 5bitdwzxcqmyib 5bitdwzxcqmype 5bitdwzxcqocvn 5bitdwzxd0l5bn 5bitdwzxd0mjoz 5bitdwzxd0mjw2"⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 95 := by native_decide

private theorem slice0 : slice 17 9 0 route = true := by native_decide
private theorem slice1 : slice 17 9 1 route = true := by native_decide
private theorem slice2 : slice 17 9 2 route = true := by native_decide
private theorem slice3 : slice 17 9 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 17 9 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

abbrev cut : ℚ := 201/100

private theorem residualKeys : residual.all (present (keys := keyGroups.flatten) id priceIndex) = true := by native_decide

def originalShape {ks : List Nat} (B : Block ks) : Bool :=
  B.rows.all fun r => (present (keys := residual) id restIndex r.key ||
    Classification.AnnularCheck.rowCheck 17 9 .b15 r) && DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck 9 cut r

private theorem shape000 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block000.certified = true := by native_decide
private theorem shape001 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block001.certified = true := by native_decide
private theorem shape002 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block002.certified = true := by native_decide
private theorem shape003 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block003.certified = true := by native_decide
private theorem shape004 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block004.certified = true := by native_decide
private theorem shape005 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block005.certified = true := by native_decide
private theorem shape006 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block006.certified = true := by native_decide
private theorem shape007 : originalShape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block007.certified = true := by native_decide

private theorem shapes : blocks.Forall (fun b => originalShape b.2 = true) := by
  simp only [blocks,List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007, True.intro⟩

theorem residual_price (w : Nat) (hw : w∈residual) : w∈keyGroups.flatten :=
  present_mem id priceIndex (List.all_eq_true.mp residualKeys w hw)

theorem row_shape (B) (hB : B∈blocks) (r : Row) (hr : r∈B.2.rows) :
    DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck 9 cut r=true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr)).2

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=17) (hk : A.rim.size=9)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    : ∃ (rev : Bool) (S : Reading 9 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (by intro h; omega) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · by_cases hit : appendDigits "" (word A S) ∈ residual
    · exact ⟨rev,S,hit⟩
    · obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ (present_mem id priceIndex pay)
      have test := List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1 with left | right
      · exact False.elim (hit (he ▸ present_mem id restIndex left))
      · exact False.elim (Classification.AnnularCheck.excluded_row A S .b15 hb (by decide) hQ ho hn hu.le B.2 r hr right he)
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

/-- Uniform strict central deficit bound from all priced original words, including every residual key. -/
theorem central_deficit (hb : C.count=17) (hk : A.rim.size=9)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3) :
    DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A < (cut:ℝ)*upperRadius^2 := by
  obtain ⟨rev,S,h⟩ := remaining A hb hk hQ ho hn hu span
  have key := present_mem id priceIndex (List.all_eq_true.mp residualKeys _ h)
  obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ key
  have checked := List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr
  exact DiskCovering.N28.Lower.B17.AnnularDeficit.less_of_row A S hb (by decide) hQ ho hn hu.le span cut B.2 r hr
    (Bool.and_eq_true_iff.mp checked).2 he

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Census
