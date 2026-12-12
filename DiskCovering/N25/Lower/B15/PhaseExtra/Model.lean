module

public import DiskCovering.N25.Lower.B15.PhaseArea.Actual
public import DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Numeric budgets with additional original exterior faces selected by the omitted owner. -/
namespace DiskCovering.N25.Lower.B15.PhaseExtra
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior K9.Exterior.NineExterior.WheelFaces DiskCovering.N25.Lower.B15.PhaseArea

structure Signature where
  base : DiskCovering.N25.Lower.B15.PhaseArea.Shape
  tags : List Tag
  deriving DecidableEq, Inhabited

structure Priced where
  row : DiskCovering.N25.Lower.B15.PhaseArea.Entry
  tags : List Tag
  deriving Inhabited

def Priced.signature (p : Priced) : Signature := ⟨p.row.shape,p.tags⟩

def ok (p : Priced) : Bool := DiskCovering.N25.Lower.B15.PhaseArea.accepted arcs p.row

def legal (w : Word) (fs : Finset (Finset Nat)) (tip : Option (Fin 15))
    (tags : List Tag) (k : K9.Exterior.NineExterior.Kind) : Bool :=
  match k with
  | .physical a b c => tags.any fun t =>
      (t.rim && t.valid w tip) && decide ({a,b,c}⊆t.sites w)
  | k => fits fs k

def Signature.holds (s : Signature) (w : Word) (fs : Finset (Finset Nat)) (tip : Option (Fin 15)) : Bool :=
  (List.finRange 9).all (fun i=>decide (s.base.layout i=w i)) &&
    s.base.triangles.all (fun t=>legal w fs tip s.tags t.kind)

theorem available {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) (B : K9.Exterior.NineExterior.FanBook.Book C T) {fs : Finset (Finset Nat)} (sub : fs⊆K.faces)
    (tags : List Tag) (k : K9.Exterior.NineExterior.Kind) (pass : legal w fs B.mark tags k=true) : T.Available k := by
  cases k with
  | isolated v => trivial
  | adjacentOwners i => trivial
  | outside i => trivial
  | unitStep i => trivial
  | central a b c => exact K.available _ (DiskCovering.N25.Lower.B15.PhaseArea.fits_mono sub (.central a b c) pass)
  | physical a b c =>
    obtain ⟨t,_,cert⟩ := List.any_eq_true.mp pass
    obtain ⟨rt,inc⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨isRim,valid⟩ := Bool.and_eq_true_iff.mp rt
    have contain : ({a,b,c}:Finset (Fin 25))⊆t.sites w := of_decide_eq_true inc
    have imageSub : ({a,b,c}:Finset (Fin 25)).image T.site⊆(t.sites w).image T.site := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨v,contain hv,rfl⟩
    have h := (K9.Exterior.NineExterior.WheelFaces.rim_original B t isRim valid).of_subset imageSub
    simpa [K9.Exterior.NineExterior.SparseOriginal.Available] using h

theorem originalRow {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w)
    (K : CoreLabels T) (B : K9.Exterior.NineExterior.FanBook.Book C T) {fs : Finset (Finset Nat)} (sub : fs⊆K.faces)
    (p : Priced) (checked : ok p=true) (hit : p.signature.holds w fs B.mark=true) : False := by
  have ⟨words,triangles⟩ := Bool.and_eq_true_iff.mp hit
  apply DiskCovering.N25.Lower.B15.PhaseArea.original_of_available T K arcs PhaseArea.ArcCheck.approved p.row checked
  · exact funext (fun i=>of_decide_eq_true (List.all_eq_true.mp words i (List.mem_finRange i)))
  · intro f hf
    apply available K B sub p.tags
    exact List.all_eq_true.mp triangles f.t (List.mem_map_of_mem hf)

structure Book where
  shapes : List Signature
  rows : List Priced
  checked : rows.all ok=true
  aligned : rows.map Priced.signature=shapes

def Certified (sigs : List Signature) : Prop :=
  ∀ s∈sigs, ∃ p : Priced,ok p=true ∧ p.signature=s

def bucket (sigs : List Signature) (b : Book) (h : b.shapes=sigs) : {ss : List Signature // Certified ss} :=
  ⟨sigs,by
    intro s mem
    rw [←h,←b.aligned] at mem
    obtain ⟨p,hp,eqn⟩ := List.mem_map.mp mem
    exact ⟨p,List.all_eq_true.mp b.checked p hp,eqn⟩⟩

def slice (b : {ls : List Signature // Certified ls}) (start count : Nat) :
    {ls : List Signature // Certified ls} :=
  ⟨(b.val.drop start).take count, fun s hs =>
    b.property s (List.mem_of_mem_drop (List.mem_of_mem_take hs))⟩

def wordKey (w : Word) : Nat :=
  (List.finRange 9).foldl (fun n i=>5*n+w i) 0

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then some (⟨v, h⟩, c) else none

private def readTag : Exact.Certificate.CompactStream.Reader Tag := fun c => do
  let (tag, c) ← Exact.Certificate.CompactStream.readNat c
  match tag with
  | 0 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← Exact.Certificate.CompactStream.readNat c
      return (.ordinary i k, c)
  | 1 =>
      let (i, c) ← readFin 9 c
      let (k, c) ← Exact.Certificate.CompactStream.readNat c
      return (.chord i k, c)
  | 2 =>
      let (p, c) ← readFin 15 c
      return (.ear p, c)
  | 3 =>
      let (i, c) ← readFin 9 c
      return (.spoke i, c)
  | _ => none

private def readSignature : Exact.Certificate.CompactStream.Reader Signature := fun c => do
  let (base, c) ← DiskCovering.N25.Lower.B15.PhaseArea.readShape c
  let (tags, c) ← Exact.Certificate.CompactStream.readList readTag c
  return (⟨base, tags⟩, c)

private def readPricedFor : List Signature → Exact.Certificate.CompactStream.Reader (List Priced)
  | [], c => some ([], c)
  | s :: ss, c => do
      let (e, c) ← DiskCovering.N25.Lower.B15.PhaseArea.readEntryFor s.base c
      let (rest, c) ← readPricedFor ss c
      return (⟨e, s.tags⟩ :: rest, c)

private theorem readPricedFor_map_sig (ss : List Signature) (c : Exact.Certificate.CompactStream.Cursor)
    (ps : List Priced) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readPricedFor ss c = some (ps, c')) :
    ps.map Priced.signature = ss := by
  induction ss generalizing c ps c' with
  | nil =>
      simp only [readPricedFor, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | cons s rest ih =>
      simp only [readPricedFor, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨e, c1⟩, he, ⟨ps', c2⟩, hrest, hmk⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hmk
      rw [← hmk.1, List.map_cons]
      have hsig : Priced.signature ⟨e, s.tags⟩ = s := by
        cases s with
        | mk base tags =>
            simp only [Priced.signature]
            rw [DiskCovering.N25.Lower.B15.PhaseArea.readEntryFor_shape base c e c1 he]
      rw [hsig, ih c1 ps' c2 hrest]

@[no_expose] def decodeSignatures (p : Exact.Certificate.CompactStream.Payload) : Option (List Signature) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSignature)

@[no_expose] def decodePriced (ss : List Signature) (p : Exact.Certificate.CompactStream.Payload) : Option (List Priced) :=
  Exact.Certificate.CompactStream.parse p (readPricedFor ss)

@[no_expose] def checkBlock (count : Nat) (sp pp : Exact.Certificate.CompactStream.Payload) : Bool :=
  match decodeSignatures sp with
  | none => false
  | some ss =>
      ss.length == count &&
      match decodePriced ss pp with
      | none => false
      | some ps => ps.all ok

private theorem decodePriced_aligned (ss : List Signature) (p : Exact.Certificate.CompactStream.Payload) (ps : List Priced)
    (h : decodePriced ss p = some ps) :
    ps.map Priced.signature = ss := by
  simp only [decodePriced, Exact.Certificate.CompactStream.parse, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨vals, _, ⟨ps', c'⟩, hread, hfin⟩
  split at hfin
  · simp only [Option.some.injEq] at hfin
    rw [← hfin]
    exact readPricedFor_map_sig ss ⟨vals, 0⟩ ps' c' hread
  · cases hfin

@[no_expose] def publishBlock (count : Nat) (sp pp : Exact.Certificate.CompactStream.Payload)
    (h : checkBlock count sp pp = true) :
    {b : Book // b.shapes = (decodeSignatures sp).getD []} := by
  unfold checkBlock at h
  cases hs : decodeSignatures sp with
  | none => simp [hs] at h
  | some ss =>
      simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
      cases hp : decodePriced ss pp with
      | none => simp [hp] at h
      | some ps =>
          simp only [hp] at h
          exact ⟨⟨ss, ps, h.2, decodePriced_aligned ss pp ps hp⟩, rfl⟩

end DiskCovering.N25.Lower.B15.PhaseExtra
