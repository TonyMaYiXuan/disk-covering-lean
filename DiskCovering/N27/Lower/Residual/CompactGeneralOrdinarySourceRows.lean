module

public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

/-! Lightweight data-projection equivalence for compact ordinary catalogs.

Every compact block (`BlockNNN`) already executes and audits the complete
`CompactGeneralOrdinary.decode` and `CompactGeneralOrdinary.check` gate.
A catalog only needs to know that concatenating the blocks' decoded entries'
`certificate.data` fields matches `Sources.rows`.  Instead of re-evaluating
`HarmonicReplay.propose`, quadratic matrix construction and `RationalLDL.final`
for every block inside a single `Catalog` `native_decide`, this module
provides `decodeDataOnly` (skipping all arithmetic certificate fields) and
proves its exact monadic equivalence whenever `decode` succeeds.
-/
namespace DiskCovering.N27.Residual.CompactGeneralOrdinarySourceRows
open PhaseClosure.CompactSourcesCodec
open GeneralOrdinaryPhysical OrdinaryEnergy CompactGeneralOrdinary

def skipModel (k : Nat) : Parser Unit := do
  let _ ← vector k rat
  let _ ← vector k scaledBounds
  let _ ← vector k scaledBounds
  let _ ← vector k scalar
  pure ()

def parseNetworkData (B : Nat) (sources : Nat → Option Data) : Parser Data := do
  let d ← value (sources (← nat))
  let free := d.geometry.N + d.geometry.faces.length
  let raw := ((List.finRange d.geometry.rods.length).filter
    (fun r => decide (0 < d.weightNat r))).toArray
  let e := raw.size
  let rawRod : Fin e → d.Rod := fun i => raw[i.val]'i.isLt
  let table := OrdinaryRodTable.materialize d.geometry
  let edgesList ← (List.finRange e).mapM (fun i => do
    let endpoints := OrdinaryRodTable.ends table (rawRod i)
    let a ← checkedFin (B+free) (label B d.geometry.N endpoints.1)
    let b ← checkedFin (B+free) (label B d.geometry.N endpoints.2)
    pure (a,b))
  let edgesArray := edgesList.toArray
  if _he : edgesArray.size = e then
    let k ← nat
    let _ ← vector k (pair (fin B) (fin B))
    skipModel k
    pure d
  else reject

def skipMoment (B : Nat) : Parser Unit := do
  let _ ← rat
  let _ ← list (pair rat (momentRow B))
  let _ ← rat
  let _ ← vector B rat
  pure ()

def skipEvidence (B : Nat) : Parser Unit := do
  match ← nat with
  | 0 => let _ ← rat; pure ()
  | 1 =>
      let rank ← nat
      let _ ← rat
      if rank = 0 then pure ()
      else do
        let _ ← matrix rank
        let _ ← vector B (fin rank)
        pure ()
  | 2 => skipMoment B
  | _ => reject

def parseEntryData (B : Nat) (sources : Nat → Option Data) : Parser Data := do
  let d ← parseNetworkData B sources
  skipEvidence B
  pure d

def documentData (B : Nat) (sources : Nat → Option Data) : Parser (List Data) := do
  let version ← nat
  let owners ← nat
  if version ≠ 3 ∨ owners ≠ B then reject else
    let pool ← array (parseEntryData B sources)
    let indices ← list (fin pool.size)
    pure (indices.map (fun i => pool[i.val]'i.isLt))

def decodeDataOnly (B : Nat) (sources : Nat → Option Data) (code : String) : Option (List Data) :=
  parseCompressed (documentData B sources) code

private def Rel {α β : Type} (f : α → β) (p : Parser α) (q : Parser β) : Prop :=
  ∀ s, match p s, q s with
    | none, none => True
    | some (a, s₁), some (b, s₂) => f a = b ∧ s₁ = s₂
    | _, _ => False

private theorem rel_same {α : Type} (p : Parser α) : Rel id p p := by
  intro s
  cases p s <;> simp

private theorem rel_pure {α β : Type} (f : α → β) (a : α) :
    Rel f (pure a) (pure (f a)) := by
  intro s
  simp [pure, StateT.pure]

private theorem rel_bind {α₁ β₁ α₂ β₂ : Type}
    {f : α₁ → β₁} {g : α₂ → β₂}
    {p : Parser α₁} {q : Parser β₁}
    {k₁ : α₁ → Parser α₂} {k₂ : β₁ → Parser β₂}
    (hp : Rel f p q) (hk : ∀ a, Rel g (k₁ a) (k₂ (f a))) :
    Rel g (p >>= k₁) (q >>= k₂) := by
  intro s
  have hs := hp s
  cases hp_s : p s with
  | none =>
      cases hq_s : q s with
      | none => simp [bind, StateT.bind, hp_s, hq_s]
      | some v₂ => simp [hp_s, hq_s] at hs
  | some v₁ =>
      cases hq_s : q s with
      | none => simp [hp_s, hq_s] at hs
      | some v₂ =>
          rcases v₁ with ⟨a, s₁⟩
          rcases v₂ with ⟨b, s₂⟩
          simp only [hp_s, hq_s] at hs
          rcases hs with ⟨rfl, rfl⟩
          simp only [bind, StateT.bind, hp_s, hq_s]
          exact hk a s₁

private theorem rel_bind_same {α γ₁ γ₂ : Type} {g : γ₁ → γ₂}
    (p : Parser α) {k₁ : α → Parser γ₁} {k₂ : α → Parser γ₂}
    (hk : ∀ a, Rel g (k₁ a) (k₂ a)) :
    Rel g (p >>= k₁) (p >>= k₂) :=
  rel_bind (rel_same p) hk

private theorem rel_map_unit {α β : Type} (c : α → β) {p : Parser α} {q : Parser Unit}
    (hp : Rel (fun _ => ()) p q) :
    Rel (fun _ => ()) (p >>= fun a => pure (c a)) q := by
  intro s
  have hs := hp s
  cases hp_s : p s with
  | none =>
      cases hq_s : q s with
      | none => simp [bind, StateT.bind, hp_s]
      | some v => simp [hp_s, hq_s] at hs
  | some v₁ =>
      cases hq_s : q s with
      | none => simp [hp_s, hq_s] at hs
      | some v₂ =>
          rcases v₁ with ⟨a, s₁⟩
          rcases v₂ with ⟨b, s₂⟩
          simp only [hp_s, hq_s] at hs
          rcases hs with ⟨_, rfl⟩
          simp [bind, StateT.bind, pure, StateT.pure, hp_s]

private theorem rel_reject {α β : Type} (f : α → β) : Rel f reject reject := by
  intro s
  simp [reject]

private theorem rel_fixedList {α β : Type} (f : α → β) (n : Nat)
    {p : Parser α} {q : Parser β} (hpq : Rel f p q) :
    Rel (List.map f) (fixedList n p) (fixedList n q) := by
  unfold fixedList
  generalize hs : ([] : List α) = as, ht : ([] : List β) = bs
  have hmap : as.map f = bs := by rw [← hs, ← ht]; rfl
  clear hs ht
  induction n generalizing as bs with
  | zero =>
      change Rel (List.map f) (pure as.reverse) (pure bs.reverse)
      simpa only [List.map_reverse, hmap] using (rel_pure (List.map f) as.reverse)
  | succ n ih =>
      change Rel (List.map f) (p >>= fun _ => _) (q >>= fun _ => _)
      exact rel_bind hpq (fun a => ih (a :: as) (f a :: bs) (by simp [hmap]))

private theorem rel_list {α β : Type} (f : α → β)
    {p : Parser α} {q : Parser β} (hpq : Rel f p q) :
    Rel (List.map f) (list p) (list q) :=
  rel_bind (rel_same nat) (fun _ => rel_fixedList f _ hpq)

private theorem rel_array {α β : Type} (f : α → β)
    {p : Parser α} {q : Parser β} (hpq : Rel f p q) :
    Rel (Array.map f) (array p) (array q) := by
  unfold array
  refine rel_bind_same nat (fun n => ?_)
  generalize hs : (Array.mkEmpty (min n 65536) : Array α) = as,
    ht : (Array.mkEmpty (min n 65536) : Array β) = bs
  have hmap : as.map f = bs := by rw [← hs, ← ht]; simp
  clear hs ht
  induction n generalizing as bs with
  | zero =>
      change Rel (Array.map f) (pure as) (pure bs)
      rw [← hmap]
      exact rel_pure _ _
  | succ n ih =>
      change Rel (Array.map f) (p >>= fun _ => _) (q >>= fun _ => _)
      exact rel_bind hpq (fun a => ih (as.push a) (bs.push (f a)) (by simp [hmap]))

private theorem rel_fin_cast {m n : Nat} (h : m = n) :
    Rel (Fin.cast h) (fin m) (fin n) := by
  subst h
  exact rel_same (fin m)

private theorem rel_parseModel {B free rods pairs : Nat}
    (h : RationalHarmonicCertificate.Certificate B free rods pairs) :
    Rel (fun _ => ()) (parseModel h) (skipModel pairs) := by
  unfold parseModel skipModel
  refine rel_bind (rel_same _) (fun _ => ?_)
  refine rel_bind (rel_same _) (fun _ => ?_)
  refine rel_bind (rel_same _) (fun _ => ?_)
  refine rel_bind (rel_same _) (fun _ => ?_)
  exact rel_pure _ _

private theorem rel_parseNetwork (B : Nat) (sources : Nat → Option Data) :
    Rel (fun n : Network B => n.data)
      (parseNetwork B sources) (parseNetworkData B sources) := by
  unfold parseNetwork parseNetworkData
  refine rel_bind_same nat (fun x => ?_)
  refine rel_bind_same (value (sources x)) (fun d => ?_)
  refine rel_bind_same _ (fun edgesList => ?_)
  dsimp only
  split
  · refine rel_bind_same nat (fun k => ?_)
    refine rel_bind_same _ (fun pairs => ?_)
    refine rel_bind (rel_parseModel _) (fun model => ?_)
    exact rel_pure _ _
  · exact rel_reject _

private theorem rel_parseMoment {B k : Nat} (model : Model B k 2) (target : Rat) :
    Rel (fun _ => ()) (parseMoment model target) (skipMoment B) := by
  unfold parseMoment skipMoment
  refine rel_bind_same _ (fun _ => ?_)
  refine rel_bind_same _ (fun _ => ?_)
  refine rel_bind_same _ (fun _ => ?_)
  refine rel_bind_same _ (fun _ => ?_)
  exact rel_pure _ _

private theorem rel_parseEvidence {B k : Nat} (model : Model B k 2) (target : Rat) :
    Rel (fun _ => ()) (parseEvidence model target) (skipEvidence B) := by
  unfold parseEvidence skipEvidence
  refine rel_bind_same nat (fun tag => ?_)
  rcases tag with _ | tag
  · exact rel_bind_same rat (fun _ => rel_pure _ _)
  · rcases tag with _ | tag
    · refine rel_bind_same nat (fun rank => ?_)
      refine rel_bind_same rat (fun _ => ?_)
      dsimp only
      split
      · exact rel_pure _ _
      · refine rel_bind_same _ (fun _ => ?_)
        refine rel_bind_same _ (fun _ => ?_)
        exact rel_pure _ _
    · rcases tag with _ | _
      · exact rel_map_unit Evidence.moment (rel_parseMoment model target)
      · exact rel_reject _

private theorem rel_parseEntry (B : Nat) (sources : Nat → Option Data) (target : Rat) :
    Rel (fun e : Entry B => e.certificate.data)
      (parseEntry B sources target) (parseEntryData B sources) := by
  unfold parseEntry parseEntryData
  refine rel_bind (rel_parseNetwork B sources) (fun n => ?_)
  refine rel_bind (rel_parseEvidence n.model target) (fun ev => ?_)
  exact rel_pure _ _

private theorem rel_document (B : Nat) (sources : Nat → Option Data) (target : Rat) :
    Rel (List.map (fun e : Entry B => e.certificate.data))
      (document B sources target) (documentData B sources) := by
  unfold document documentData
  refine rel_bind_same nat (fun version => ?_)
  refine rel_bind_same nat (fun owners => ?_)
  split
  · exact rel_reject _
  · refine rel_bind (rel_array (fun e : Entry B => e.certificate.data)
      (rel_parseEntry B sources target)) (fun pool => ?_)
    have hsize : pool.size = (pool.map (fun e : Entry B => e.certificate.data)).size :=
      Array.size_map.symm
    refine rel_bind (rel_list (Fin.cast hsize) (rel_fin_cast hsize)) (fun indices => ?_)
    intro s
    change List.map (fun e => e.certificate.data) (List.map (fun i => pool[i.val]'i.isLt) indices) =
      List.map (fun i => (pool.map (fun e => e.certificate.data))[i.val]'i.isLt)
        (List.map (Fin.cast hsize) indices) ∧ s = s
    refine ⟨?_, rfl⟩
    simp [List.map_map]

theorem map_data_of_isSome (B : Nat) (sources : Nat → Option Data) (code : String)
    (h : (CompactGeneralOrdinary.decode B sources code).isSome = true) :
    ((CompactGeneralOrdinary.decode B sources code).getD []).map (fun e => e.certificate.data) =
      (decodeDataOnly B sources code).getD [] := by
  unfold CompactGeneralOrdinary.decode at h ⊢
  unfold decodeDataOnly
  unfold parseCompressed at h ⊢
  cases hinf : inflate code with
  | none => simp [bind, Option.bind, hinf] at h
  | some words =>
      rw [hinf] at h
      simp only [bind, Option.bind, parseWords] at h ⊢
      have hr := rel_document B sources (upperRadiusQ^2) { words := words }
      cases hp : document B sources (upperRadiusQ^2) { words := words } with
      | none => simp [hp] at h
      | some res =>
          rcases res with ⟨a, rest⟩
          rw [hp] at h hr
          cases hq : documentData B sources { words := words } with
          | none => simp [hq] at hr
          | some resD =>
              rcases resD with ⟨b, restD⟩
              rw [hq] at hr
              rcases hr with ⟨rfl, rfl⟩
              simp only at h ⊢
              split
              · rfl
              · next hc => simp [hc] at h

abbrev CheckedSourceBlock (B : Nat) (sources : Nat → Option Data) :=
  IndexedBlocks.DecodedBlock (CompactGeneralOrdinary.decode B sources)

theorem checkedBlocks_map_data (B : Nat) (sources : Nat → Option Data)
    (bs : List (CheckedSourceBlock B sources)) :
    (bs.map IndexedBlocks.DecodedBlock.rows).flatten.map (fun e => e.certificate.data) =
      (bs.map IndexedBlocks.DecodedBlock.code).flatMap (fun c => (decodeDataOnly B sources c).getD []) :=
  IndexedBlocks.decodedBlocks_map_project (map_data_of_isSome B sources) bs

end DiskCovering.N27.Residual.CompactGeneralOrdinarySourceRows
