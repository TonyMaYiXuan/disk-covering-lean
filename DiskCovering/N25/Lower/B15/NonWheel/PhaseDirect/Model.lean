module

public import DiskCovering.N25.Lower.B15.NonWheel.PriceModel
public import DiskCovering.N25.Lower.B15.NonWheel.SourceFaces
public import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

/-! A compact public footprint for one already priced physical form. Only its
central incidences and the included original rim faces depend on the target. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior K9.Exterior.NineExterior.WheelFaces
abbrev Tip := DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Tip
abbrev Faces := Finset (Finset Nat)

structure Need where
  a : Fin 10
  b : Fin 10
  c : Fin 10
  deriving DecidableEq,Inhabited

def Need.fires (n : Need) (f : Faces) : Bool :=
  if n.b=n.c then f.checkAny fun t=>decide (n.a.val∈t ∧ n.b.val∈t)
  else decide ({n.a.val,n.b.val,n.c.val}∈f)

theorem Need.sound (n : Need) (f : Faces) (h : n.fires f=true) :
    fits f (.central n.a n.b n.c)=true := by
  apply (Finset.checkAny_eq_true _ _).mpr
  by_cases eqn : n.b=n.c
  · rw [Need.fires,ite_eq_left eqn] at h
    obtain ⟨t,ht,test⟩ := (Finset.checkAny_eq_true _ _).mp h
    obtain ⟨ha,hb⟩ := of_decide_eq_true test
    exact ⟨t,ht,decide_eq_true ⟨ha,hb,eqn ▸ hb⟩⟩
  · rw [Need.fires,ite_eq_right eqn] at h
    exact ⟨_,of_decide_eq_true h,decide_eq_true (by simp)⟩

structure Light where
  needs : List Need
  tags : List Tag
  deriving Inhabited

def Light.covers (l : Light) (w : Word) : K9.Exterior.NineExterior.Kind → Bool
  | .central a b c => decide (⟨a,b,c⟩∈l.needs)
  | .physical a b c => l.tags.any fun t=>t.rim && decide ({a,b,c}⊆t.sites w)
  | _ => true

def Light.link (l : Light) (i : Fin 674) (s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature) : Bool :=
  ((List.finRange 9).all (fun j=>decide (s.base.layout j=K9.Exterior.NineExterior.WheelAtlas.word i j)) &&
    decide (l.tags=s.tags)) && s.base.triangles.all (fun t=>l.covers (K9.Exterior.NineExterior.WheelAtlas.word i) t.kind)

def Light.fires (l : Light) (i : Fin 674) (fs : Faces) (tip : Tip) : Bool :=
  l.tags.all (fun t=>t.valid (K9.Exterior.NineExterior.WheelAtlas.word i) tip) && l.needs.all (fun n=>n.fires fs)

private theorem legal {i : Fin 674} {l : Light} {fs : Faces} {tip : Tip}
    (fires : l.fires i fs tip=true) (k : K9.Exterior.NineExterior.Kind) (cov : l.covers (K9.Exterior.NineExterior.WheelAtlas.word i) k=true) :
    DiskCovering.N25.Lower.B15.PhaseExtra.legal (K9.Exterior.NineExterior.WheelAtlas.word i) fs tip l.tags k=true := by
  obtain ⟨angles,inner⟩ := Bool.and_eq_true_iff.mp fires
  cases k with
  | isolated a => rfl
  | adjacentOwners a => rfl
  | outside a => rfl
  | unitStep a => rfl
  | central a b c =>
    let n : Need := ⟨a,b,c⟩
    have h : n∈l.needs := of_decide_eq_true cov
    exact n.sound fs (List.all_eq_true.mp inner n h)
  | physical a b c =>
    obtain ⟨t,ht,r⟩ := List.any_eq_true.mp cov
    obtain ⟨rim,subset⟩ := Bool.and_eq_true_iff.mp r
    exact List.any_eq_true.mpr ⟨t,ht,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rim,List.all_eq_true.mp angles t ht⟩,subset⟩⟩

theorem Light.sound {i : Fin 674} {l : Light} {s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature}
    (linked : l.link i s=true) {fs : Faces} {tip : Tip} (h : l.fires i fs tip=true) :
    s.holds (K9.Exterior.NineExterior.WheelAtlas.word i) fs tip=true := by
  have ⟨header,covered⟩ := Bool.and_eq_true_iff.mp linked
  have ⟨word,same⟩ := Bool.and_eq_true_iff.mp header
  apply Bool.and_eq_true_iff.mpr
  refine ⟨word,List.all_eq_true.mpr ?_⟩
  intro t ht
  rw [←of_decide_eq_true same]
  exact legal h t.kind (List.all_eq_true.mp covered t ht)

def Paid (s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature) : Prop :=
  ∃ p : DiskCovering.N25.Lower.B15.PhaseExtra.Priced,DiskCovering.N25.Lower.B15.PhaseExtra.ok p=true ∧ p.signature=s

def mainShape (ss : List DiskCovering.N25.Lower.B15.PhaseArea.Shape) (b : DiskCovering.N25.Lower.B15.PhaseArea.Public DiskCovering.N25.Lower.B15.PhaseArea.arcs)
    (align : b.shapes=ss) (j : Fin ss.length) : {s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature // Paid s} :=
  ⟨⟨ss.get j,[]⟩,by
    have mem : ss.get j∈b.rows.map PhaseArea.Entry.shape := by
      rw [b.aligned,align]
      exact List.get_mem ss j
    obtain ⟨p,hp,eqn⟩ := List.mem_map.mp mem
    exact ⟨⟨p,[]⟩,List.all_eq_true.mp b.checked p hp,by simp only [PhaseExtra.Priced.signature,eqn]⟩⟩

def extraShape (b : {ss : List DiskCovering.N25.Lower.B15.PhaseExtra.Signature // DiskCovering.N25.Lower.B15.PhaseExtra.Certified ss})
    (j : Fin b.val.length) : {s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature // Paid s} :=
  ⟨b.val.get j,b.property _ (List.get_mem _ _)⟩

structure Data where
  key : Fin 674
  light : Light
  src : {s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature // Paid s}

def Data.decodeMain (key : Fin 674) (light : Light) (shapes : List DiskCovering.N25.Lower.B15.PhaseArea.Shape)
    (bank : DiskCovering.N25.Lower.B15.PhaseArea.Public DiskCovering.N25.Lower.B15.PhaseArea.arcs) (align : bank.shapes=shapes) (index : Nat) :
    Option Data :=
  if within : index<shapes.length then
    some ⟨key,light,mainShape shapes bank align ⟨index,within⟩⟩
  else none

def Data.decodeExtra (key : Fin 674) (light : Light)
    (bank : {ss : List DiskCovering.N25.Lower.B15.PhaseExtra.Signature // DiskCovering.N25.Lower.B15.PhaseExtra.Certified ss}) (index : Nat) :
    Option Data :=
  if within : index<bank.val.length then
    some ⟨key,light,extraShape bank ⟨index,within⟩⟩
  else none

def Data.check (d : Data) := d.light.link d.key d.src.val

structure Ticket where
  key : Fin 674
  light : Light
  source : ∃s : DiskCovering.N25.Lower.B15.PhaseExtra.Signature,Paid s ∧ light.link key s=true

def bind (d : Data) (ok : d.check=true) : Ticket :=
  ⟨d.key,d.light,⟨d.src.val,d.src.property,ok⟩⟩

def bindAll (rows : List Data) (approved : rows.all Data.check=true) : List Ticket :=
  rows.attach.map (fun d=>bind d.val (List.all_eq_true.mp approved d.val d.property))

theorem rejects {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB)
    (q : Ticket) (id : q.key=s.key) (h : q.light.fires s.key s.core.faces s.book.mark=true) : False := by
  obtain ⟨sig,paid,linked⟩ := q.source
  rw [id] at linked
  have hit := Light.sound linked h
  obtain ⟨p,ok,eqn⟩ := paid
  rw [←eqn] at hit
  change p.signature.holds (K9.Exterior.NineExterior.WordTest.digits (K9.Exterior.Words.NineExterior.Outer.data.keys.getD s.key.val 0)) _ _=true at hit
  rw [←s.word_eq] at hit
  let K := DiskCovering.N25.Lower.B15.NonWheel.SourceFaces.labels C D P hB s.map s.reversed
  exact DiskCovering.N25.Lower.B15.PhaseExtra.originalRow _ K s.book (DiskCovering.N25.Lower.B15.NonWheel.SourceFaces.subset C D P hB s.map s.reversed s.matches) p ok hit

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect
