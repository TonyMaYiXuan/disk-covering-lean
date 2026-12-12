module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitWindow
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipExit
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitProfiles
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansProduct
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitShortWalk
public import DiskCovering.N29.Lower.B17.OrbitBridge
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitWindow
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipExit
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitProfiles
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansProduct
meta import DiskCovering.N29.Lower.B17.OrbitBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset checked sound word)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical

set_option maxRecDepth 1000000 in
theorem reflection : DiskCovering.N29.Lower.B17.B17Unit22.words.all (fun w=>decide (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w)=w))=true:=by native_decide

def bilateral (k:Fin 471) (w:List Int) :=
  DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k w && DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.reverseWord w)

theorem unblocked {k:Fin 471} {w:List Int} (b:Bool) (mem:w∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (live:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k w=false): bilateral k (usedWord b w)=false:=by
  have twice:=of_decide_eq_true (List.all_eq_true.mp reflection w mem)
  cases b <;> simp [bilateral,usedWord,live,twice]

/-- A route identifies a check with its data address. Matrix addresses are local to the current bank. -/
inductive Route where
  | named (row:Nat)
  | winding
  | tip (shell:Fin 10)
  | profile
  | principal
  | window (row:Nat)
  deriving Inhabited

def windowAt (k:Fin 471) (e:Fin 10) (w:List Int) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) :=
  decide (k=c.key ∧ e=c.earIndex) && (List.finRange 11).all (fun j=>
    decide (c.data.box.lo.get j≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w j.val ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w j.val≤c.data.box.hi.get j))

def edgeAt (rows:List Nat) (a b:Fin 29):Bool:=
  decide (a≠b) && rows.any (fun f=>f.testBit a.val && f.testBit b.val)

theorem edgeAt_rows (w:Central.Classification.SeventeenCentral.SourceRods.Word) (a b:Fin 29):edgeAt (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRows w) a b=edge w a b:=by
  simp only [edgeAt,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRows_eq,List.any_map,Function.comp_def,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.face_bit,edge,Bool.decide_and]

/-- A four-clique uses six tests on the same labelled faces. Materialize their masks once. -/
@[noinline] def cliqueAt (rows:List Nat) (a b c d:Fin 29):Bool:=
  let q:=edgeAt rows
  decide (q a b=true ∧ q a c=true ∧ q a d=true ∧ q b c=true ∧ q b d=true ∧ q c d=true)

def tipAt (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Fin 10):Bool:=
  Lower.NativeKernel.Orbit.tipAtFast DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.coreMasksArr w.shape.val w.single w.ear.val w.cuts j.val

private theorem tip_edge_eq (w:Central.Classification.SeventeenCentral.SourceRods.Word) (a b:Fin 29):
    Lower.NativeKernel.Orbit.edgeArr (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRowsArr w) a.val b.val=edgeAt (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRows w) a b:=
  Lower.B17.OrbitBridge.edgeArr_eq (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRowsArr w) a b

private theorem ownerAtCut_val (c:Int):
    (c%17).toNat%29=(Central.Classification.SeventeenCentral.SourceRods.ownerAtCut c).val:=by
  simp [Central.Classification.SeventeenCentral.SourceRods.ownerAtCut,Central.Classification.SeventeenCentral.SourceRods.site]

private theorem shellAt_val (s:Nat):
    (17+s%10)%29=(Central.Classification.SeventeenCentral.SourceRods.shellAt s).val:=rfl

theorem tipAt_eq_cliqueAt (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Fin 10):
    tipAt w j=
      let s:=(w.ear.val+j.val)%10
      cliqueAt (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRows w) (Central.Classification.SeventeenCentral.SourceRods.shellAt (s+9)) (Central.Classification.SeventeenCentral.SourceRods.shellAt s)
        (Central.Classification.SeventeenCentral.SourceRods.shellAt (s+1)) (Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (Central.Classification.SeventeenCentral.SourceRods.read w j.val)):=by
  unfold tipAt Lower.NativeKernel.Orbit.tipAtFast cliqueAt
  change (let rows:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.faceRowsArr w
    let s:=(w.ear.val+j.val)%10
    let a:=(17+(s+9)%10)%29
    let b:=(17+s%10)%29
    let c:=(17+(s+1)%10)%29
    let d:=((w.cuts.getD j.val 0%17).toNat)%29
    Lower.NativeKernel.Orbit.edgeArr rows a b && Lower.NativeKernel.Orbit.edgeArr rows a c &&
      Lower.NativeKernel.Orbit.edgeArr rows a d && Lower.NativeKernel.Orbit.edgeArr rows b c &&
      Lower.NativeKernel.Orbit.edgeArr rows b d && Lower.NativeKernel.Orbit.edgeArr rows c d)=_
  have hread:w.cuts.getD j.val 0=Central.Classification.SeventeenCentral.SourceRods.read w j.val:=
    Array.getD_eq_getD_getElem?
  rw [hread,ownerAtCut_val]
  dsimp only
  simp only [shellAt_val,tip_edge_eq,Bool.decide_and,Bool.decide_eq_true,Bool.and_assoc]

theorem tipAt_eq (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Fin 10):tipAt w j=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.tip w j:=by
  rw [tipAt_eq_cliqueAt]
  simp only [cliqueAt,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.tip,clique,edgeAt_rows]

def supplierRow (s:Fin 10):Fin 39:=⟨17+s.val,by have h:=s.isLt;omega⟩

/-- Each one-owner face has an explicit address amongst the 39 original rows. -/
def profileAt (w:Central.Classification.SeventeenCentral.SourceRods.Word):Bool:=
  (List.finRange 10).all (fun s=>decide
    ({shellLabel s,shellLabel (s+1),ownerLabel (endOwner w s)}=Central.Classification.SeventeenCentral.SourceRods.row w (supplierRow s))) &&
  decide (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.histogram (ownerCount w)∉Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.allowed)

theorem profileAt_sound (w:Central.Classification.SeventeenCentral.SourceRods.Word) (h:profileAt w=true):wrongProfile w=true:=by
  unfold profileAt at h
  unfold wrongProfile
  obtain ⟨rows,forbidden⟩:=Bool.and_eq_true_iff.mp h
  apply decide_eq_true
  exact ⟨fun s=>⟨supplierRow s,of_decide_eq_true (List.all_eq_true.mp rows s (List.mem_finRange s))⟩,
    of_decide_eq_true forbidden⟩

def applies (windows:Array DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) (k:Fin 471) (e:Fin 10) (w:List Int) (route:Route) :=
  let s:=packet k e w
  match route with
  | .named i=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.test s i
  | .winding=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed s DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank
  | .tip j=>tipAt s j
  | .profile=>profileAt s
  | .principal=>bilateral k w
  | .window i=>match windows[i]? with
    | none=>false
    | some c=>windowAt k e w c

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

theorem original (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (A:Autonomous d m r D.labels Q) (hn:n=29) (full:Q=Finset.univ\positiveOwners d) (coarse:10/49≤r)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (live:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked C.key (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)=false) (p:Central.Classification.SeventeenCentral.Catalog.Pose) (fits:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p)
    (windows:Array DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record)
    (certified:∀ (i:Nat) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record),windows[i]?=some c → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true) (route:Route)
    (geo:Geometry (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.original C M cap E ok p fits):
    applies windows C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p)
      (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)) route=false:=by
  cases route with
  | named i=>
    apply Bool.eq_false_iff.mpr
    intro h
    change DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.test (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) i=true at h
    exact Bool.noConfusion ((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk.sound i h).symm.trans geo.no_named)
  | winding=>exact geo.no_outer
  | tip j=>
    change tipAt (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) j=false
    exact (tipAt_eq _ _).trans (geo.no_tip j)
  | profile=>
    change profileAt (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p)=false
    apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.noConfusion ((profileAt_sound _ h).symm.trans (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.profile C M A hn full coarse cap E ok p fits))
  | principal=>exact unblocked _ ok live
  | window i=>
    let a := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p
    let w := usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)
    change (match windows[i]? with | none=>false | some c=>windowAt C.key a w c)=false
    cases eq:windows[i]? with
    | none=>rfl
    | some c=>
      apply Bool.eq_false_iff.mpr
      intro yes
      unfold windowAt at yes
      obtain ⟨address,inWindow⟩:=Bool.and_eq_true_iff.mp yes
      obtain ⟨key,ear⟩ : C.key=c.key ∧ a=c.earIndex := of_decide_eq_true address
      exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window.excluded C M cap E ok p fits c (certified i c eq) key ear (fun j=>
        of_decide_eq_true (List.all_eq_true.mp inWindow j (List.mem_finRange j)))

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Ledger
