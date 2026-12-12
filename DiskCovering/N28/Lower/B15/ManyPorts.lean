module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B15.ManyRows
public import DiskCovering.N28.Lower.B15.SingleLeaf
public import DiskCovering.N28.Lower.B15.K12.Ports
meta import DiskCovering.N28.Lower.B15.ManyRows
meta import DiskCovering.N28.Lower.B15.K12.Ports

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyPorts
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B15.ManyShapes

def scale (k : Nat) (s : Shape) := 256^(":"++ports k s).toList.length
def tail (k : Nat) (s : Shape) := ascii (":"++ports k s)
def checkedRow (k : Nat) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) := (descriptors k).all fun s=>
  r.key%scale k s != tail k s || r.charges.all (DiskCovering.N28.Lower.B15.ManyRows.test (fun j : Fin k=>Classification.WordKey.digit k (r.key/scale k s) j.val) s)

private def rules (k : Nat) : List (Shape × Nat × Nat) :=
  (descriptors k).map fun s => (s, scale k s, tail k s)

private def checkPrepared (k : Nat) (rules : List (Shape × Nat × Nat)) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) : Bool :=
  rules.all fun p => r.key % p.2.1 != p.2.2 ||
    r.charges.all (DiskCovering.N28.Lower.B15.ManyRows.test (fun j : Fin k => Classification.WordKey.digit k (r.key/p.2.1) j.val) p.1)

private theorem check_prepared_eq (k : Nat) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) :
    checkPrepared k (rules k) r = checkedRow k r := by
  simp only [checkPrepared, rules, checkedRow, List.all_map, Function.comp_def]

@[noinline] private def scanBlocks (k : Nat) (rs : List (Shape × Nat × Nat))
    (bs : List (Σ ks : List Nat, DiskCovering.N28.Lower.Energy.Area.Network.Block ks)) : Bool :=
  bs.all fun b => b.2.rows.all (checkPrepared k rs)

private theorem scan_sound (k : Nat) {bs : List (Σ ks : List Nat, DiskCovering.N28.Lower.Energy.Area.Network.Block ks)}
    (h : scanBlocks k (rules k) bs = true) : bs.Forall (fun b => b.2.rows.all (checkedRow k) = true) := by
  apply List.forall_iff_forall_mem.mpr
  intro b member
  have ok := List.all_eq_true.mp h b member
  apply List.all_eq_true.mpr
  intro row hr
  rw [← check_prepared_eq k row]
  exact List.all_eq_true.mp ok row hr

private theorem tenPassed : scanBlocks 10 (rules 10) DiskCovering.N28.Lower.B15.Ports10.blocks = true := by native_decide

private theorem tenRows : DiskCovering.N28.Lower.B15.Ports10.blocks.Forall (fun b=>b.2.rows.all (checkedRow 10)=true) :=
  scan_sound 10 tenPassed

private theorem elevenPassed : scanBlocks 11 (rules 11) DiskCovering.N28.Lower.B15.Ports11.blocks = true := by native_decide

private theorem elevenRows : DiskCovering.N28.Lower.B15.Ports11.blocks.Forall (fun b=>b.2.rows.all (checkedRow 11)=true) :=
  scan_sound 11 elevenPassed

private def tenKeyIndex := Classification.AnnularCensus.lookupIndex id DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten
private def elevenKeyIndex := Classification.AnnularCensus.lookupIndex id DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten
attribute [irreducible] tenKeyIndex elevenKeyIndex

private def hasTenKey (v : Nat) := Classification.AnnularCensus.present (keys:=DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten) id tenKeyIndex v
private def hasElevenKey (v : Nat) := Classification.AnnularCensus.present (keys:=DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten) id elevenKeyIndex v

private theorem tenHits : ∀ c∈DiskCovering.N28.Lower.B15.WholePorts.residual10,∀ s∈descriptors 10,hasTenKey (key 10 c s)=true := by native_decide
private theorem tenMenu (c : Nat) (hc : c∈DiskCovering.N28.Lower.B15.WholePorts.residual10) (s : Shape) (hs : s∈descriptors 10) :
    key 10 c s∈DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten :=
  Classification.AnnularCensus.present_mem (keys:=DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten) id tenKeyIndex (tenHits c hc s hs)

def special (k : Nat) (s : Shape) := s.kind=.pair ∧ k=11 ∧ s.u=6 ∧ s.s=5
instance (k : Nat) (s : Shape) : Decidable (special k s) := by unfold special; infer_instance
private theorem elevenHits : ∀ c∈DiskCovering.N28.Lower.B15.WholePorts.residual11,∀ s∈descriptors 11, (special 11 s → 0<s.link) →
    hasElevenKey (key 11 c s)=true ∨ (special 11 s ∧ hasElevenKey (key 11 c (stripLink s))=true) := by native_decide
private theorem elevenMenu (c : Nat) (hc : c∈DiskCovering.N28.Lower.B15.WholePorts.residual11) (s : Shape) (hs : s∈descriptors 11)
    (link : special 11 s → 0<s.link) : key 11 c s∈DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten ∨
    (special 11 s ∧ key 11 c (stripLink s)∈DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten) := by
  rcases elevenHits c hc s hs link with direct|⟨marked,plain⟩
  · exact Or.inl (Classification.AnnularCensus.present_mem (keys:=DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten) id elevenKeyIndex direct)
  · exact Or.inr ⟨marked,Classification.AnnularCensus.present_mem (keys:=DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten) id elevenKeyIndex plain⟩

private theorem finite10 : ∀ s∈descriptors 10,tail 10 s<scale 10 s ∧ 10+deepCount s≤13 := by native_decide
private theorem finite11 : ∀ s∈descriptors 11,tail 11 s<scale 11 s ∧ 11+deepCount s≤13 ∧ stripLink s∈descriptors 11 := by native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} {S : Reading k A.rim.size rev} (L : DiskCovering.N28.Lower.B15.ManyChart.FrameSites S)

private theorem row_fits (size : k=10 ∨ k=11) (M : Mark) (listed : M.shape∈descriptors k) (safe' : safe k M L.T.patch=true)
    (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) (ok : checkedRow k r=true) (id : r.key=key k (appendDigits "" (word A S)) M.shape)
    (h15 : C.count=15) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15)
    (hp : PrivateWitnesses d σ) : ∃ Z : Site→Point,∀ q∈r.charges,q.Physical Z := by
  let g:=fun j : Fin k=>A.advance (S.map j)
  obtain ⟨O,H⟩:=actual_faces A S h15 (NeZero.pos k) Q (DiskCovering.N28.Lower.B15.OwnerChords.no_outer_triangle h15 free)
  have domain : tail k M.shape<scale k M.shape ∧ k+deepCount M.shape≤13:=by
    rcases size with rfl|rfl
    · exact finite10 _ listed
    · exact ⟨(finite11 _ listed).1,(finite11 _ listed).2.1⟩
  change r.key=appendDigits "" (word A S)*scale k M.shape+tail k M.shape at id
  have suffix : r.key%scale k M.shape=tail k M.shape:=by rw [id,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt domain.1]
  have code : r.key/scale k M.shape=appendDigits "" (word A S):=by
    rw [id,Nat.mul_comm _ (scale k M.shape),Nat.mul_add_div (by dsimp [scale]; positivity),Nat.div_eq_of_lt domain.1,Nat.add_zero]
  have digits : (fun i : Fin k=>Classification.WordKey.digit k (r.key/scale k M.shape) i.val)=g:=by
    funext i; rw [code]
    exact Classification.WordKey.of_digits g (fun j=>by have:=DiskCovering.N28.Lower.B15.OwnerClusters.advance_le_three A h15 hn Q (S.map j); dsimp [g]; omega) i
  have charges:=List.all_eq_true.mp ok M.shape listed
  simp only [suffix,bne_self_eq_false,Bool.false_or,digits] at charges
  obtain ⟨v,vi,low⟩ := DiskCovering.N28.Lower.B15.StrictFrame.small A h15 hu hn hp
  exact ⟨DiskCovering.N28.Lower.B15.ManyRows.point S O L M,fun q hq=>DiskCovering.N28.Lower.B15.ManyRows.physical S O L M size h15 hu hn vi low H domain.2 safe'
    (List.all_eq_true.mp charges q hq)⟩

theorem ten (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ) :
    A.rim.size≠10 := by
  intro hk
  obtain ⟨rev,S,wordHit⟩:=(DiskCovering.N28.Lower.B15.StrictFrame.words A h15 hu hn hp).1 hk
  let L:=DiskCovering.N28.Lower.B15.ManyChart.chart S h15 hk Q
  obtain ⟨M,listed,pass,_⟩:=DiskCovering.N28.Lower.B15.ManySearch.actual L hk h15 (Or.inl rfl) Q hu hn hp
  obtain ⟨b,hb,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports10.at_key _ (tenMenu _ wordHit _ listed)
  have check:=List.all_eq_true.mp (List.forall_iff_forall_mem.mp tenRows b hb) r hr
  obtain ⟨Z,paid⟩ := row_fits L (Or.inl rfl) M listed pass r check id h15 hu hn Q free hp
  exact denied Z paid

theorem eleven (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ) :
    A.rim.size≠11 := by
  intro hk
  obtain ⟨rev,S,wordHit⟩:=(DiskCovering.N28.Lower.B15.StrictFrame.words A h15 hu hn hp).2.1 hk
  let L:=DiskCovering.N28.Lower.B15.ManyChart.chart S h15 hk Q
  let code:=appendDigits "" (word A S)
  obtain ⟨M,listed,pass,conditional⟩:=DiskCovering.N28.Lower.B15.ManySearch.actual L hk h15 (Or.inr rfl) Q hu hn hp
  have pay (P : Mark) (hs : P.shape∈descriptors 11) (ok : safe 11 P L.T.patch=true) (used : key 11 code P.shape∈DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten) : False:=by
    obtain ⟨b,hb,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports11.at_key _ used
    have check:=List.all_eq_true.mp (List.forall_iff_forall_mem.mp elevenRows b hb) r hr
    obtain ⟨Z,paid⟩ := row_fits L (Or.inr rfl) P hs ok r check id h15 hu hn Q free hp
    exact denied Z paid
  rcases elevenMenu _ wordHit _ listed (fun h=>(conditional h).1) with direct|⟨sp,basic⟩
  · exact pay M listed pass direct
  · exact pay {M with shape:=stripLink M.shape} (finite11 _ listed).2.2 (conditional sp).2 basic

private theorem sizes : ∀ r∈Classification.SupportPrice.originalRows,r.1=15 → 9≤r.2.1 ∧ r.2.1≤12 :=by native_decide

/-- All owner-chord, exterior leaf, fan and central cases are evaluated on
the original projected Voronoi diagram in the strict smaller radius. -/
theorem exclude (A : Frame d σ C) (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ) : False :=by
  have Q:=DiskCovering.N28.Lower.B15.SingleLeaf.saturated A h15 free hu hn hp
  obtain ⟨lo,hi⟩:=sizes _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h15
  change 9 ≤ A.rim.size at lo
  change A.rim.size ≤ 12 at hi
  have nine := DiskCovering.N28.Lower.B15.NineShell.excluded (DiskCovering.N28.Lower.B15.StrictFrame.competitor A hu hn) hp h15 A Q
  have a:=ten (A:=A) h15 hu hn Q free hp
  have b:=eleven (A:=A) h15 hu hn Q free hp
  have c:=K12.TwelvePorts.exclude (A:=A) h15 hu hn Q free hp
  rcases (by omega : A.rim.size = 9 ∨ A.rim.size = 10 ∨ A.rim.size = 11 ∨ A.rim.size = 12) with h | h | h | h
  · exact nine h
  · exact a h
  · exact b h
  · exact c h

end
end DiskCovering.N28.Lower.B15.ManyPorts
