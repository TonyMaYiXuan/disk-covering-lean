module

public import DiskCovering.N29.Lower.B16.K10.SectorSurface
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open Geometry.Basic (cross length)
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.Exact.Certificate.CompactStream Fin.NatCast
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
abbrev Face96 := Triangle 96
structure Layout where
  target : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice
  ears : List Shell
  extra : List Site13
  faces : List Face96

def readFin (n : Nat) : Reader (Fin n) := fun c=>do
  let (i,c)←readNat c
  if h:i<n then return (⟨i,h⟩,c) else none
def readFace : Reader Face96 := fun c=>do
  let (a,c)←readFin 96 c;let (b,c)←readFin 96 c;let (d,c)←readFin 96 c
  return ((a,b,d),c)
def readOne : Reader Layout := fun c=>do
  let (length,c)←readNat c
  let (b,c)←readFin blockCount c;let (i,c)←readNat c
  let (ears,c)←readList (readFin 10) c;let (extra,c)←readList (readFin 13) c
  let (faces,c)←readList readFace c
  guard (length=5+ears.length+extra.length+3*faces.length)
  return (⟨⟨0,[],0,b,i⟩,ears,extra,faces⟩,c)
def readBlock (p : Payload) := parse p (readArray readOne)

def mapSite (l : Layout) (s : Node) : Site13 := if s.val<42 then ⟨(s.val-32)%10,by omega⟩
  else l.extra.getD (s.val-42) 0
def within (l : Layout) (s : Node) : Prop := 32 ≤ s.val ∧ s.val < 42+l.extra.length
instance (l s) : Decidable (within l s) := by unfold within;infer_instance
def mentioned (l : Layout) := l.faces.map (mapTri (mapSite l))
def witness (l : Layout) (i : Fin 14) : Node := ⟨(68+l.extra.length+i.val)%96,by omega⟩
def oldLeg (l : Layout) (w : List Nat) (s : Leg) : Prop :=
  DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b ∧ coveredLeg w (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s)
instance (l w s) : Decidable (oldLeg l w s) := by unfold oldLeg;infer_instance
def freshLeg (l : Layout) (s : Leg) : Prop :=
  ∃ t : Fin 14,t.val<l.faces.length ∧ s.a=witness l t ∧ s.b∈nodes (l.faces.getD t.val (0,0,0)) ∧ s.costSq=1
instance (l s) : Decidable (freshLeg l s) := by unfold freshLeg;infer_instance
def shellLeg (l : Layout) (s : Leg) : Prop :=
  within l s.a ∧ within l s.b ∧ (s.costSq=4 ∨ s.costSq=16)
instance (l s) : Decidable (shellLeg l s) := by unfold shellLeg;infer_instance
def oldRow (l : Layout) (row : Row) : Row := {row with legs :=
  (row.legs.filter (fun s=>decide (oldLeg l row.word s))).map (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length)}
def linkNodes (w : List Nat) (j : Shell) : List Node := [shell (j-1)] ++
  ((List.range (w.getD j.val 0+1)).map (fun t=>owner (((w.take j.val).sum+t:Nat):Hand)))++[shell (j+1)]
def earLoss (w : List Nat) (j : Shell) := if w.getD j.val 0=1 then (119/100:ℚ) else if w.getD j.val 0=2 then 27/100 else 0
def linkRate (w : List Nat) (j : Shell) : ℚ := if w.getD j.val 0=1 then 4 else 249/40
def trianglesForm (k : ℚ) (xs : List Face96) := xs.flatMap (fun t=>polygonForm k [t.1,t.2.1,t.2.2])
def cutForm (w : List Nat) (k : ℚ) (fs : List Face96) := areaForm w (if k=1 then 1 else 2)++trianglesForm (-k) fs

inductive Fee where
  | annular | link (t : Shell) | owner | prefix | all | reverse
  | floor (i : Node) | interior (i : Node) (weak : Bool)
def prices (l : Layout) : List Fee :=
  [.annular,.owner,.prefix,.all,.reverse]++ l.ears.map Fee.link ++
    (List.range l.extra.length).flatMap (fun j=>let i:Node:=⟨(42+j)%96,by omega⟩;[.floor i,.interior i false,.interior i true])
def weakRate := 1/Root.cap^2
def nearRate := 9/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q*Root.cap)^2
def permitted (l : Layout) (row : Row) (G : Group) : Fee→Prop
  | .annular => isRadial G=true ∨ isAffine row.word G=true ∨ isArea row.word G=true
  | .link j => j∈l.ears ∧ (row.word.getD j.val 0=1 ∨ row.word.getD j.val 0=2) ∧
      linkRate row.word j≤G.cap ∧ same G.terms (polygonForm 1 (linkNodes row.word j))
  | .owner => 40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-(l.ears.map (earLoss row.word)).sum≤G.cap ∧ same G.terms (areaForm row.word 0)
  | .prefix => (14-(l.ears.length:ℚ))*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap≤G.cap ∧ same G.terms (cutForm row.word 1 (l.faces.take l.ears.length))
  | .all => (14-(l.faces.length:ℚ))*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap≤G.cap ∧ same G.terms (cutForm row.word 1 l.faces)
  | .reverse => l.faces.length=14 ∧ 0≤G.cap ∧ same G.terms (cutForm row.word (-1) l.faces)
  | .floor i => within l i ∧ (mapSite l i).val<10 ∧ -(1/Root.cap-3)^2≤G.cap ∧ G.terms=[(-1,.norm i)]
  | .interior i weak => within l i ∧ 10≤(mapSite l i).val ∧ (weak ∨ row.kind=8 ∨ (mapSite l i).val=11) ∧
      (if weak then weakRate else nearRate)≤G.cap ∧ G.terms=[(1,.norm i)]
instance (l row G t) : Decidable (permitted l row G t) := by cases t <;> unfold permitted <;> infer_instance

def liftable (G : Group) : Fee → Prop
  | .annular => isRadial G=true ∨ 0≤G.cap
  | .floor _ | .interior _ _ => True
  | _ => 0≤G.cap
instance (g k) : Decidable (liftable g k) := by cases k <;> unfold liftable <;> infer_instance

def support (l : Layout) (row : Row) : Prop :=
  6≤row.kind ∧ row.kind≤9 ∧ l.ears.Nodup ∧ l.ears.length≤l.faces.length ∧
  l.extra.length+l.faces.length≤28 ∧ l.faces.length≤14 ∧
  (∀ t∈l.faces,∀ i∈nodes t,within l i) ∧
  (∀ s∈row.legs,0<s.costSq ∧ (oldLeg l row.word s ∨ freshLeg l s ∨ shellLeg l s)) ∧
  ∀ t∈row.groups.tail,∃ k∈prices l,permitted l row t.1 k ∧ liftable t.1 k
instance (l row) : Decidable (support l row) := by unfold support;infer_instance
def valid (l : Layout) : Bool := match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with | none=>false | some row=>decide (support l row)

namespace Fast

@[no_expose] def atomKey : Atom 96 → Nat
  | .norm i => i.val
  | .rod i j => 96 + i.val * 96 + j.val
  | .cross i j => 9312 + i.val * 96 + j.val

@[no_expose] def addCanon (k : Nat) (v : ℚ) : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k < k' then if v == 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else if k == k' then
      let s := v + v'
      if s == 0 then rest else (k, s) :: rest
    else (k', v') :: addCanon k v rest

@[no_expose] def evalCanon (k : Nat) : List (Nat × ℚ) → ℚ
  | [] => 0
  | (k', v') :: rest => if k == k' then v' else evalCanon k rest

@[no_expose] def canonForm (xs : Form) : List (Nat × ℚ) :=
  xs.foldr (fun p acc => addCanon (atomKey (normalize p.2)) (p.1 * sign p.2) acc) []

@[no_expose] def siteOfNode (b : Node) : Option DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site :=
  if h1 : 32 ≤ b.val ∧ b.val < 42 then some ⟨b.val - 32, by omega⟩
  else if h2 : 16 ≤ b.val ∧ b.val < 32 then some ⟨b.val - 6, by omega⟩
  else none

@[no_expose] def coveredLegFast (facesWord : Array (Finset DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site)) (s : Leg) : Bool :=
  if h1 : s.a.val < 16 then
    let i : Hand := ⟨s.a.val, h1⟩
    s.costSq == 1 && (s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner i || s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner (i + 1))
  else if h2 : 32 ≤ s.a.val ∧ s.a.val < 42 then
    let j : Shell := ⟨s.a.val - 32, by omega⟩
    s.costSq == 4 && s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell (j + 1)
  else if h3 : 42 ≤ s.a.val ∧ s.a.val < 42 + min 26 facesWord.size then
    s.costSq == 1 && match siteOfNode s.b with
      | none => false
      | some v => decide (v ∈ facesWord.getD (s.a.val - 42) ∅)
  else false

@[no_expose] def freshLegFast (l : Layout) (s : Leg) : Bool :=
  s.costSq == 1 &&
  let base := 68 + l.extra.length
  decide (base ≤ s.a.val) &&
  let idx := s.a.val - base
  decide (idx < l.faces.length) &&
  let t := l.faces.getD idx (0, 0, 0)
  decide (s.b ∈ nodes t)

@[no_expose] def supportFast (l : Layout) (row : Row) : Bool :=
  if !(decide (6 ≤ row.kind) && decide (row.kind ≤ 9) && decide l.ears.Nodup &&
      decide (l.ears.length ≤ l.faces.length) &&
      decide (l.extra.length + l.faces.length ≤ 28) &&
      decide (l.faces.length ≤ 14)) then false
  else
    let faceBoundOK := l.faces.all fun t =>
      decide (within l t.1) && decide (within l t.2.1) && decide (within l t.2.2)
    if !faceBoundOK then false
    else
      let facesWord := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word
      let legsOK := row.legs.all fun s =>
        decide (0 < s.costSq) &&
        ((decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
          decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
          coveredLegFast facesWord (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s)) ||
         freshLegFast l s ||
         (decide (within l s.a) && decide (within l s.b) && (s.costSq == 4 || s.costSq == 16)))
      if !legsOK then false
      else
        let ownerC := canonForm (areaForm row.word 0)
        let prefixC := canonForm (cutForm row.word 1 (l.faces.take l.ears.length))
        let allC := canonForm (cutForm row.word 1 l.faces)
        let revC := canonForm (cutForm row.word (-1) l.faces)
        let ownerCap := 40 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - (l.ears.map (earLoss row.word)).sum
        let prefixCap := (14 - (l.ears.length : ℚ)) * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
        let allCap := (14 - (l.faces.length : ℚ)) * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
        let floorCap := -(1 / Root.cap - 3) ^ 2
        let links := l.ears.filterMap fun j =>
          let w := row.word.getD j.val 0
          if w == 1 || w == 2 then
            some (linkRate row.word j, canonForm (polygonForm 1 (linkNodes row.word j)))
          else none
        let affs := (List.finRange 16).filterMap fun j =>
          if j.val < row.word.sum then some (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.affineForm row.word j) else none
        let areas := (List.finRange 7).map fun t => (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaRate row.word t, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaForm row.word t)
        row.groups.tail.all fun grp =>
          let G := grp.1
          let checkNorm : Bool := match G.terms with
            | [(q, .norm i)] =>
              decide (42 ≤ i.val) && decide (i.val < 42 + l.extra.length) &&
              if q == -1 then
                decide ((mapSite l i).val < 10) && decide (floorCap ≤ G.cap)
              else if q == 1 then
                decide (10 ≤ (mapSite l i).val) &&
                (decide (weakRate ≤ G.cap) ||
                  ((row.kind == 8 || (mapSite l i).val == 11) && decide (nearRate ≤ G.cap)))
              else false
            | _ => false
          checkNorm ||
          (let capNonneg := decide ((0 : ℚ) ≤ G.cap)
           let annular :=
             (isRadial G ||
              (decide (59/10 ≤ G.cap) && affs.any (fun F => decide (G.terms = F))) ||
              areas.any (fun p => decide (p.1 ≤ G.cap) && decide (G.terms = p.2))) &&
             (isRadial G || capNonneg)
           annular ||
           (capNonneg &&
             let gC := canonForm G.terms
             (decide (ownerCap ≤ G.cap) && gC == ownerC) ||
             (decide (prefixCap ≤ G.cap) && gC == prefixC) ||
             (decide (allCap ≤ G.cap) && gC == allC) ||
             (l.faces.length == 14 && gC == revC) ||
             links.any (fun p => decide (p.1 ≤ G.cap) && gC == p.2)))

@[no_expose] def validFast (l : Layout) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
  | none => false
  | some row => supportFast l row

end Fast

private theorem atomKey_inj : Function.Injective Fast.atomKey := by
  rintro (i1 | ⟨i1, j1⟩ | ⟨i1, j1⟩) (i2 | ⟨i2, j2⟩ | ⟨i2, j2⟩) h <;>
    simp only [Fast.atomKey] at h
  · exact congrArg Atom.norm (Fin.ext h)
  · exact absurd h (by have := i1.isLt; have := i2.isLt; have := j2.isLt; omega)
  · exact absurd h (by have := i1.isLt; have := i2.isLt; have := j2.isLt; omega)
  · exact absurd h (by have := i1.isLt; have := j1.isLt; have := i2.isLt; omega)
  · have hi : i1.val = i2.val := by have := j1.isLt; have := j2.isLt; omega
    have hj : j1.val = j2.val := by omega
    exact congrArg₂ Atom.rod (Fin.ext hi) (Fin.ext hj)
  · exact absurd h (by have := i1.isLt; have := j1.isLt; omega)
  · exact absurd h (by have := i2.isLt; omega)
  · exact absurd h (by have := i2.isLt; have := j2.isLt; omega)
  · have hi : i1.val = i2.val := by have := j1.isLt; have := j2.isLt; omega
    have hj : j1.val = j2.val := by omega
    exact congrArg₂ Atom.cross (Fin.ext hi) (Fin.ext hj)

private def CanonOK (L : List (Nat × ℚ)) : Prop :=
  L.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ L, p.2 ≠ 0

private theorem mem_addCanon {k : Nat} {v : ℚ} {L : List (Nat × ℚ)} {p : Nat × ℚ}
    (hp : p ∈ Fast.addCanon k v L) : p.1 = k ∨ p ∈ L := by
  induction L with
  | nil =>
    by_cases hv : v = 0
    · simp [Fast.addCanon, hv] at hp
    · simp only [Fast.addCanon, beq_iff_eq, hv, ↓reduceIte, List.mem_singleton] at hp
      left; rw [hp]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold Fast.addCanon at hp
    by_cases hlt : k < k'
    · rw [ite_eq_left hlt] at hp
      by_cases hv : v = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hv)] at hp
        exact Or.inr hp
      · rw [ite_eq_right (mt beq_iff_eq.mp hv)] at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
    · rw [ite_eq_right hlt] at hp
      by_cases heq : k = k'
      · rw [ite_eq_left (beq_iff_eq.mpr heq)] at hp
        dsimp only at hp
        by_cases hs : v + v' = 0
        · rw [ite_eq_left (beq_iff_eq.mpr hs)] at hp
          exact Or.inr (List.mem_cons_of_mem _ hp)
        · rw [ite_eq_right (mt beq_iff_eq.mp hs)] at hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hrest)
      · rw [ite_eq_right (mt beq_iff_eq.mp heq)] at hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact Or.inr List.mem_cons_self
        · rcases ih hrest with hk | hmem
          · exact Or.inl hk
          · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem canonOK_addCanon (k : Nat) (v : ℚ) {L : List (Nat × ℚ)} (hL : CanonOK L) :
    CanonOK (Fast.addCanon k v L) := by
  induction L with
  | nil =>
    by_cases hv : v = 0
    · simp [Fast.addCanon, CanonOK, hv]
    · simp [Fast.addCanon, CanonOK, hv]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    obtain ⟨hpw, hnz⟩ := hL
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    have hLrest : CanonOK rest := ⟨hrest, fun p hp => hnz p (List.mem_cons_of_mem _ hp)⟩
    have hv' : v' ≠ 0 := hnz _ List.mem_cons_self
    unfold Fast.addCanon
    by_cases hlt : k < k'
    · rw [ite_eq_left hlt]
      by_cases hv : v = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hv)]
        exact ⟨List.pairwise_cons.mpr ⟨hhead, hrest⟩, hnz⟩
      · rw [ite_eq_right (mt beq_iff_eq.mp hv)]
        refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hhead, hrest⟩⟩, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hlt
          · exact lt_trans hlt (hhead q hq)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hv
          · exact hnz q hq
    · rw [ite_eq_right hlt]
      by_cases heq : k = k'
      · subst heq
        rw [ite_eq_left (beq_self_eq_true k)]
        dsimp only
        by_cases hs : v + v' = 0
        · rw [ite_eq_left (beq_iff_eq.mpr hs)]
          exact hLrest
        · rw [ite_eq_right (mt beq_iff_eq.mp hs)]
          refine ⟨List.pairwise_cons.mpr ⟨fun q hq => hhead q hq, hrest⟩, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hs
          · exact hnz q (List.mem_cons_of_mem _ hq)
      · rw [ite_eq_right (mt beq_iff_eq.mp heq)]
        have hklt : k' < k := by omega
        have ihc := ih hLrest
        refine ⟨List.pairwise_cons.mpr ⟨fun q hq => ?_, ihc.1⟩, fun q hq => ?_⟩
        · rcases mem_addCanon hq with hqk | hqr
          · rw [hqk]; exact hklt
          · exact hhead q hqr
        · rcases List.mem_cons.mp hq with rfl | hqr
          · exact hv'
          · exact ihc.2 q hqr

private theorem canonOK_canonForm (xs : Form) : CanonOK (Fast.canonForm xs) := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, fun _ hp => by cases hp⟩
  | cons p xs ih =>
    simpa only [Fast.canonForm, List.foldr_cons] using canonOK_addCanon _ _ ih

private theorem evalCanon_eq_zero_of_lt {k : Nat} {L : List (Nat × ℚ)} (hlt : ∀ p ∈ L, k < p.1) :
    Fast.evalCanon k L = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hlt' : k < k' := hlt _ List.mem_cons_self
    have hne : (k == k') = false := beq_false_of_ne (Nat.ne_of_lt hlt')
    simp only [Fast.evalCanon, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))

private theorem evalCanon_addCanon (x k : Nat) (v : ℚ) {L : List (Nat × ℚ)} (hL : CanonOK L) :
    Fast.evalCanon x (Fast.addCanon k v L) = (if x = k then v else 0) + Fast.evalCanon x L := by
  induction L with
  | nil =>
    by_cases hv : v = 0 <;> by_cases hxk : x = k <;>
      simp [Fast.addCanon, Fast.evalCanon, hv, hxk]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    obtain ⟨hpw, hnz⟩ := hL
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    have hLrest : CanonOK rest := ⟨hrest, fun p hp => hnz p (List.mem_cons_of_mem _ hp)⟩
    unfold Fast.addCanon
    by_cases hlt : k < k'
    · rw [ite_eq_left hlt]
      by_cases hv : v = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hv)]
        by_cases hxk : x = k <;> simp [hv, hxk]
      · rw [ite_eq_right (mt beq_iff_eq.mp hv)]
        by_cases hxk : x = k
        · subst x
          have htail : ∀ p ∈ (k', v') :: rest, k < p.1 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact hlt
            · exact lt_trans hlt (hhead p hmem)
          rw [Fast.evalCanon, ite_eq_left (beq_self_eq_true k), evalCanon_eq_zero_of_lt htail, add_zero]
          simp
        · simp [Fast.evalCanon, beq_false_of_ne hxk, ite_eq_right hxk]
    · rw [ite_eq_right hlt]
      by_cases heq : k = k'
      · subst heq
        rw [ite_eq_left (beq_self_eq_true k)]
        dsimp only
        by_cases hs : v + v' = 0
        · rw [ite_eq_left (beq_iff_eq.mpr hs)]
          by_cases hxk : x = k
          · subst x
            have hzero := evalCanon_eq_zero_of_lt (k := k) (L := rest) hhead
            simp only [Fast.evalCanon, beq_self_eq_true, ↓reduceIte]
            rw [hzero]
            linarith only [hs]
          · simp [Fast.evalCanon, beq_false_of_ne hxk, ite_eq_right hxk]
        · rw [ite_eq_right (mt beq_iff_eq.mp hs)]
          by_cases hxk : x = k
          · subst x; simp [Fast.evalCanon]
          · simp [Fast.evalCanon, beq_false_of_ne hxk, ite_eq_right hxk]
      · rw [ite_eq_right (mt beq_iff_eq.mp heq)]
        by_cases hxk' : x = k'
        · subst x; simp [Fast.evalCanon, Ne.symm heq]
        · simp only [Fast.evalCanon, beq_false_of_ne hxk', Bool.false_eq_true, ↓reduceIte]
          exact ih hLrest

private theorem canon_ext {L1 L2 : List (Nat × ℚ)} (h1 : CanonOK L1) (h2 : CanonOK L2)
    (heq : ∀ k, Fast.evalCanon k L1 = Fast.evalCanon k L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons p r =>
      have := heq p.1
      simp [Fast.evalCanon] at this
      exact absurd this.symm (h2.2 p List.mem_cons_self)
  | cons p1 r1 ih =>
    rcases p1 with ⟨k1, v1⟩
    obtain ⟨hhead1, hrest1⟩ := List.pairwise_cons.mp h1.1
    have hr1OK : CanonOK r1 := ⟨hrest1, fun q hq => h1.2 q (List.mem_cons_of_mem _ hq)⟩
    have hv1 : v1 ≠ 0 := h1.2 _ List.mem_cons_self
    cases L2 with
    | nil =>
      have := heq k1
      simp [Fast.evalCanon] at this
      exact absurd this hv1
    | cons p2 r2 =>
      rcases p2 with ⟨k2, v2⟩
      obtain ⟨hhead2, hrest2⟩ := List.pairwise_cons.mp h2.1
      have hr2OK : CanonOK r2 := ⟨hrest2, fun q hq => h2.2 q (List.mem_cons_of_mem _ hq)⟩
      have hv2 : v2 ≠ 0 := h2.2 _ List.mem_cons_self
      rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
      · have hk := heq k1
        have hz : Fast.evalCanon k1 r2 = 0 :=
          evalCanon_eq_zero_of_lt (fun q hq => lt_trans hlt (hhead2 q hq))
        have hne : (k1 == k2) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
        simp [Fast.evalCanon, hne, hz] at hk
        exact absurd hk hv1
      · have hv := heq k1
        simp [Fast.evalCanon] at hv
        subst v2
        congr 1
        apply ih hr1OK hr2OK
        intro x
        by_cases hxk : x = k1
        · subst x
          rw [evalCanon_eq_zero_of_lt hhead1, evalCanon_eq_zero_of_lt hhead2]
        · have hx := heq x
          have hbeq : (x == k1) = false := beq_false_of_ne hxk
          simpa [Fast.evalCanon, hbeq] using hx
      · have hk := heq k2
        have hz : Fast.evalCanon k2 r1 = 0 :=
          evalCanon_eq_zero_of_lt (fun q hq => lt_trans hgt (hhead1 q hq))
        have hne : (k2 == k1) = false := beq_false_of_ne (Nat.ne_of_lt hgt)
        simp [Fast.evalCanon, hne, hz] at hk
        exact absurd hk.symm hv2

private theorem normalize_idem (b : Atom 96) : normalize (normalize b) = normalize b := by
  cases b with
  | norm i => rfl
  | rod i j =>
    by_cases h1 : i ≤ j
    · simp [normalize, h1]
    · have h2 : j ≤ i := le_of_not_ge h1
      simp [normalize, h1, h2]
  | cross i j =>
    by_cases h1 : i ≤ j
    · simp [normalize, h1]
    · have h2 : j ≤ i := le_of_not_ge h1
      simp [normalize, h1, h2]

private theorem evalCanon_canonForm (a : Atom 96) (_ha : normalize a = a) (xs : Form) :
    Fast.evalCanon (Fast.atomKey a) (Fast.canonForm xs) = coeff a xs := by
  induction xs with
  | nil => rfl
  | cons p more ih =>
    rcases p with ⟨q, b⟩
    have hc : Fast.canonForm ((q, b) :: more) =
        Fast.addCanon (Fast.atomKey (normalize b)) (q * sign b) (Fast.canonForm more) := rfl
    rw [hc, evalCanon_addCanon _ _ _ (canonOK_canonForm more), ih]
    simp only [coeff]
    have hkey : Fast.atomKey a = Fast.atomKey (normalize b) ↔ normalize b = a := by
      rw [atomKey_inj.eq_iff, eq_comm]
    by_cases he : normalize b = a <;> simp [he, hkey]

private theorem mem_canonForm {xs : Form} {p : Nat × ℚ} (hp : p ∈ Fast.canonForm xs) :
    ∃ a ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.support xs, Fast.atomKey a = p.1 := by
  induction xs with
  | nil => simp [Fast.canonForm] at hp
  | cons q more ih =>
    have hc : Fast.canonForm (q :: more) =
        Fast.addCanon (Fast.atomKey (normalize q.2)) (q.1 * sign q.2) (Fast.canonForm more) := rfl
    rw [hc] at hp
    rcases mem_addCanon hp with hpk | hpm
    · refine ⟨normalize q.2, ?_, hpk.symm⟩
      simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.support]
    · obtain ⟨a, ha, hka⟩ := ih hpm
      refine ⟨a, ?_, hka⟩
      simp only [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.support, List.mem_toFinset, List.mem_map] at ha ⊢
      obtain ⟨t, ht, rfl⟩ := ha
      exact ⟨t, List.mem_cons_of_mem _ ht, rfl⟩

private theorem mem_support_norm {xs : Form} {a : Atom 96} (ha : a ∈ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.support xs) :
    normalize a = a := by
  simp only [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.support, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨t, _, rfl⟩ := ha
  exact normalize_idem t.2

private theorem canonForm_eq_iff_same (xs ys : Form) :
    (Fast.canonForm xs == Fast.canonForm ys) = decide (same xs ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro heq a ha
    have hn : normalize a = a := by
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact mem_support_norm h1
      · exact mem_support_norm h2
    rw [← evalCanon_canonForm a hn xs, ← evalCanon_canonForm a hn ys, heq]
  · intro hsame
    apply canon_ext (canonOK_canonForm xs) (canonOK_canonForm ys)
    intro k
    by_cases hx : ∃ p ∈ Fast.canonForm xs, p.1 = k
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨a, ha, hka⟩ := mem_canonForm hp
      have hn := mem_support_norm ha
      rw [← hka, evalCanon_canonForm a hn xs, evalCanon_canonForm a hn ys]
      exact hsame a (Finset.mem_union_left _ ha)
    · by_cases hy : ∃ p ∈ Fast.canonForm ys, p.1 = k
      · obtain ⟨p, hp, rfl⟩ := hy
        obtain ⟨a, ha, hka⟩ := mem_canonForm hp
        have hn := mem_support_norm ha
        rw [← hka, evalCanon_canonForm a hn xs, evalCanon_canonForm a hn ys]
        exact hsame a (Finset.mem_union_right _ ha)
      · have hx0 : Fast.evalCanon k (Fast.canonForm xs) = 0 := by
          clear hy
          generalize Fast.canonForm xs = L at hx ⊢
          induction L with
          | nil => rfl
          | cons q rest ih =>
            have hne : k ≠ q.1 := fun h => hx ⟨q, List.Mem.head rest, h.symm⟩
            simp [Fast.evalCanon, beq_false_of_ne hne]
            exact ih (fun ⟨p, hp, hpk⟩ => hx ⟨p, List.mem_cons_of_mem _ hp, hpk⟩)
        have hy0 : Fast.evalCanon k (Fast.canonForm ys) = 0 := by
          clear hx
          generalize Fast.canonForm ys = L at hy ⊢
          induction L with
          | nil => rfl
          | cons q rest ih =>
            have hne : k ≠ q.1 := fun h => hy ⟨q, List.Mem.head rest, h.symm⟩
            simp [Fast.evalCanon, beq_false_of_ne hne]
            exact ih (fun ⟨p, hp, hpk⟩ => hy ⟨p, List.mem_cons_of_mem _ hp, hpk⟩)
        rw [hx0, hy0]

private theorem siteOfNode_eq (b : Node) (v : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site) :
    Fast.siteOfNode b = some v ↔ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.node v = b := by
  unfold Fast.siteOfNode DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.node DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner
  constructor
  · intro h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      have hv10 : b.val - 32 < 10 := by omega
      ext; simp [hv10]; omega
    · obtain rfl := Option.some.inj h
      have hv10 : ¬(b.val - 6 < 10) := by omega
      ext; simp [hv10]; omega
  · intro h
    subst b
    by_cases hv : v.val < 10
    · simp only [hv, ↓reduceDIte]
      have h1 : 32 ≤ (32 + v.val) ∧ (32 + v.val) < 42 := ⟨by omega, by omega⟩
      change Fast.siteOfNode ⟨32 + v.val, by have := hv; omega⟩ = some v
      unfold Fast.siteOfNode
      rw [dite_eq_left h1]
      congr 1; ext; dsimp; omega
    · have hv26 := v.isLt
      simp only [hv, ↓reduceDIte]
      have h1 : ¬(32 ≤ 16 + (v.val - 10) ∧ 16 + (v.val - 10) < 42) := by omega
      have h2 : 16 ≤ 16 + (v.val - 10) ∧ 16 + (v.val - 10) < 32 := by omega
      change Fast.siteOfNode ⟨16 + (v.val - 10), by omega⟩ = some v
      unfold Fast.siteOfNode
      rw [dite_eq_right h1, dite_eq_left h2]
      congr 1; ext; dsimp; omega

private theorem coveredLegFast_eq (word : List Nat) (s : Leg) :
    Fast.coveredLegFast (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces word) s = decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.coveredLeg word s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold Fast.coveredLegFast DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.coveredLeg
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, ho⟩
      left
      refine ⟨⟨s.a.val, h1⟩, ?_⟩
      have ha : anchor ⟨s.a.val, h1⟩ = s.a := Fin.ext rfl
      rcases ho with hb | hb <;> [left; right] <;> exact ⟨ha.symm, hb, hc⟩
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, _, _⟩)
      · obtain ⟨ha, hb, hc⟩ := hi
        have hie : i = ⟨s.a.val, h1⟩ := Fin.ext (congrArg Fin.val ha).symm
        subst i; exact ⟨hc, Or.inl hb⟩
      · obtain ⟨ha, hb, hc⟩ := hi
        have hie : i = ⟨s.a.val, h1⟩ := Fin.ext (congrArg Fin.val ha).symm
        subst i; exact ⟨hc, Or.inr hb⟩
      · have := congrArg Fin.val hu.1
        change s.a.val = 42 + j.val at this
        omega
      · have := congrArg Fin.val ha
        change s.a.val = 32 + j.val at this
        omega
  · simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, hb⟩
      right; right
      exact ⟨⟨s.a.val - 32, by omega⟩, Fin.ext (by simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell]; omega), hb, hc⟩
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, hb, hc⟩)
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hu.1
        change s.a.val = 42 + j.val at this; omega
      · have hje : j = ⟨s.a.val - 32, by omega⟩ := by
          ext; have := congrArg Fin.val ha; change s.a.val = 32 + j.val at this; simp; omega
        subst j; exact ⟨hc, hb⟩
  · simp only [Bool.and_eq_true, beq_iff_eq]
    have hlt26 : s.a.val - 42 < 26 := by omega
    have hltSz : s.a.val - 42 < (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces word).size := by omega
    constructor
    · rintro ⟨hc, hm⟩
      cases hsn : Fast.siteOfNode s.b with
      | none => simp [hsn] at hm
      | some v =>
        simp only [hsn, decide_eq_true_eq] at hm
        right; left
        refine ⟨⟨s.a.val - 42, hlt26⟩, hltSz, v, ?_, Fin.ext (by simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.face]; omega),
          (siteOfNode_eq s.b v).mp hsn |>.symm, hc⟩
        simpa [Array.getD, hltSz] using hm
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, v, hv, hu⟩ | ⟨j, ha, _, _⟩)
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have hje : j = ⟨s.a.val - 42, hlt26⟩ := by
          ext; have := congrArg Fin.val hu.1; change s.a.val = 42 + j.val at this; simp; omega
        subst j
        have hsn : Fast.siteOfNode s.b = some v := (siteOfNode_eq s.b v).mpr hu.2.1.symm
        refine ⟨hu.2.2, ?_⟩
        simp only [hsn, decide_eq_true_eq]
        simpa [Array.getD, hltSz] using hv
      · have := congrArg Fin.val ha
        change s.a.val = 32 + j.val at this; omega
  · constructor
    · intro h; cases h
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, _, _⟩)
      · have := congrArg Fin.val hi.1; change s.a.val = i.val at this; exact absurd (this ▸ i.isLt) h1
      · have := congrArg Fin.val hi.1; change s.a.val = i.val at this; exact absurd (this ▸ i.isLt) h1
      · have := congrArg Fin.val hu.1; change s.a.val = 42 + j.val at this
        have hj26 := j.isLt
        exact absurd ⟨by omega, by omega⟩ h3
      · have := congrArg Fin.val ha; change s.a.val = 32 + j.val at this
        have hj10 := j.isLt
        exact absurd ⟨by omega, by omega⟩ h2

private theorem freshLegFast_eq (l : Layout) (hl : l.extra.length + l.faces.length ≤ 28)
    (hlf : l.faces.length ≤ 14) (s : Leg) :
    Fast.freshLegFast l s = decide (freshLeg l s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold Fast.freshLegFast freshLeg
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨hc, hbase, hidx, hmem⟩ := h
    refine ⟨⟨s.a.val - (68 + l.extra.length), by omega⟩, hidx, Fin.ext ?_, hmem, hc⟩
    change s.a.val = (68 + l.extra.length + (s.a.val - (68 + l.extra.length))) % 96
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    obtain ⟨t, ht, ha, hb, hc⟩ := h
    have hlt96 : 68 + l.extra.length + t.val < 96 := by omega
    have hsa : s.a.val = 68 + l.extra.length + t.val := by
      have := congrArg Fin.val ha
      simpa [witness, Nat.mod_eq_of_lt hlt96] using this
    have hte : s.a.val - (68 + l.extra.length) = t.val := by omega
    exact ⟨hc, by omega, by omega, by simpa [hte] using hb⟩

private theorem groupOK_eq (l : Layout) (row : Row) (hl28 : l.extra.length ≤ 28) (G : Group) :
    (let ownerC := Fast.canonForm (areaForm row.word 0)
     let prefixC := Fast.canonForm (cutForm row.word 1 (l.faces.take l.ears.length))
     let allC := Fast.canonForm (cutForm row.word 1 l.faces)
     let revC := Fast.canonForm (cutForm row.word (-1) l.faces)
     let ownerCap := 40 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - (l.ears.map (earLoss row.word)).sum
     let prefixCap := (14 - (l.ears.length : ℚ)) * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
     let allCap := (14 - (l.faces.length : ℚ)) * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
     let floorCap := -(1 / Root.cap - 3) ^ 2
     let links := l.ears.filterMap fun j =>
       let w := row.word.getD j.val 0
       if w == 1 || w == 2 then
         some (linkRate row.word j, Fast.canonForm (polygonForm 1 (linkNodes row.word j)))
       else none
     let affs := (List.finRange 16).filterMap fun j =>
       if j.val < row.word.sum then some (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.affineForm row.word j) else none
     let areas := (List.finRange 7).map fun t => (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaRate row.word t, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaForm row.word t)
     let checkNorm : Bool := match G.terms with
       | [(q, .norm i)] =>
         decide (42 ≤ i.val) && decide (i.val < 42 + l.extra.length) &&
         if q == -1 then
           decide ((mapSite l i).val < 10) && decide (floorCap ≤ G.cap)
         else if q == 1 then
           decide (10 ≤ (mapSite l i).val) &&
           (decide (weakRate ≤ G.cap) ||
             ((row.kind == 8 || (mapSite l i).val == 11) && decide (nearRate ≤ G.cap)))
         else false
       | _ => false
     checkNorm ||
     (let capNonneg := decide ((0 : ℚ) ≤ G.cap)
      let annular :=
        (isRadial G ||
         (decide (59/10 ≤ G.cap) && affs.any (fun F => decide (G.terms = F))) ||
         areas.any (fun p => decide (p.1 ≤ G.cap) && decide (G.terms = p.2))) &&
        (isRadial G || capNonneg)
      annular ||
      (capNonneg &&
        let gC := Fast.canonForm G.terms
        (decide (ownerCap ≤ G.cap) && gC == ownerC) ||
        (decide (prefixCap ≤ G.cap) && gC == prefixC) ||
        (decide (allCap ≤ G.cap) && gC == allC) ||
        (l.faces.length == 14 && gC == revC) ||
        links.any (fun p => decide (p.1 ≤ G.cap) && gC == p.2)))) =
    decide (∃ k ∈ prices l, permitted l row G k ∧ liftable G k) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hnorm :
      (match G.terms with
       | [(q, .norm i)] =>
         decide (42 ≤ i.val) && decide (i.val < 42 + l.extra.length) &&
         if q == -1 then
           decide ((mapSite l i).val < 10) && decide (-(1 / Root.cap - 3) ^ 2 ≤ G.cap)
         else if q == 1 then
           decide (10 ≤ (mapSite l i).val) &&
           (decide (weakRate ≤ G.cap) ||
             ((row.kind == 8 || (mapSite l i).val == 11) && decide (nearRate ≤ G.cap)))
         else false
       | _ => false) = true ↔
      ∃ k ∈ (List.range l.extra.length).flatMap (fun j =>
          let i : Node := ⟨(42 + j) % 96, by omega⟩
          [.floor i, .interior i false, .interior i true]),
        permitted l row G k ∧ liftable G k := by
    constructor
    · intro h
      cases hterms : G.terms with
      | nil => simp [hterms] at h
      | cons hd tl =>
        rcases hd with ⟨q, a⟩
        cases tl with
        | cons _ _ => simp [hterms] at h
        | nil =>
          cases a with
          | rod _ _ => simp [hterms] at h
          | cross _ _ => simp [hterms] at h
          | norm i =>
            simp only [hterms, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨h42, hlt⟩, hbranch⟩ := h
            let j : Nat := i.val - 42
            have hj : j < l.extra.length := by omega
            have hmod : (42 + j) % 96 = 42 + j := Nat.mod_eq_of_lt (by omega)
            have hi : (⟨(42 + j) % 96, by omega⟩ : Node) = i := by
              ext; simp [hmod, j]; omega
            have hwi : within l i := ⟨by omega, hlt⟩
            split_ifs at hbranch with hq1 hq2
            · have hq : q = -1 := beq_iff_eq.mp hq1
              subst hq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
              refine ⟨.floor i, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩,
                ⟨hwi, hbranch.1, hbranch.2, hterms⟩, trivial⟩
              rw [hi]; simp
            · have hq : q = 1 := beq_iff_eq.mp hq2
              subst hq
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbranch
              rcases hbranch.2 with hw | ⟨hrk, hn⟩
              · refine ⟨.interior i true, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩,
                  ⟨hwi, hbranch.1, Or.inl rfl, hw, hterms⟩, trivial⟩
                rw [hi]; simp
              · refine ⟨.interior i false, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩,
                  ⟨hwi, hbranch.1, Or.inr hrk, hn, hterms⟩, trivial⟩
                rw [hi]; simp
    · rintro ⟨k, hk, hperm, _⟩
      obtain ⟨j, hj, hkmem⟩ := List.mem_flatMap.mp hk
      have hjlt : j < l.extra.length := List.mem_range.mp hj
      have hmod : (42 + j) % 96 = 42 + j := Nat.mod_eq_of_lt (by omega)
      have h42b : decide (42 ≤ (42 + j) % 96) = true := decide_eq_true (by omega)
      have hltb : decide ((42 + j) % 96 < 42 + l.extra.length) = true := decide_eq_true (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
      rcases hkmem with rfl | rfl | rfl
      · obtain ⟨_, h10, hcap, hterms⟩ := hperm
        simp only [hterms, h42b, hltb, beq_self_eq_true, ↓reduceIte, decide_eq_true h10,
          decide_eq_true hcap]
        rfl
      · obtain ⟨_, h10, hcond, hcap, hterms⟩ := hperm
        have hne : (1 : ℚ) ≠ -1 := by norm_num
        have hcondB : row.kind = 8 ∨ (mapSite l ⟨(42 + j) % 96, by omega⟩).val = 11 := by
          rcases hcond with h | h <;> [cases h; exact h]
        have hcondBool : (row.kind == 8 || (mapSite l ⟨(42 + j) % 96, by omega⟩).val == 11) = true := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hcondB
        have hcap' : nearRate ≤ G.cap := by simpa using hcap
        simp only [hterms, h42b, hltb, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, decide_eq_true h10, hcondBool, decide_eq_true hcap']
        simp
      · obtain ⟨_, h10, _, hcap, hterms⟩ := hperm
        have hne : (1 : ℚ) ≠ -1 := by norm_num
        have hcap' : weakRate ≤ G.cap := by simpa using hcap
        simp only [hterms, h42b, hltb, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, decide_eq_true h10, decide_eq_true hcap']
        simp
  have haff : (decide (59/10 ≤ G.cap) && ((List.finRange 16).filterMap fun j =>
      if j.val < row.word.sum then some (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.affineForm row.word j) else none).any
      (fun F => decide (G.terms = F))) = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.isAffine row.word G := by
    apply Bool.eq_iff_iff.mpr
    unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.isAffine
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hcap, F, ⟨j, hjF⟩, hGF⟩
      split_ifs at hjF with hj
      · obtain rfl := Option.some.inj hjF
        exact ⟨j, hj, hGF, hcap⟩
    · rintro ⟨j, hj, hGF, hcap⟩
      exact ⟨hcap, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.affineForm row.word j, ⟨j, by simp [hj]⟩, hGF⟩
  have harea : ((List.finRange 7).map fun t => (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaRate row.word t, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaForm row.word t)).any
      (fun p => decide (p.1 ≤ G.cap) && decide (G.terms = p.2)) = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.isArea row.word G := by
    apply Bool.eq_iff_iff.mpr
    unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.isArea
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨t, rfl⟩, hcap, hterms⟩
      exact ⟨t, hterms, hcap⟩
    · rintro ⟨t, hterms, hcap⟩
      exact ⟨(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaRate row.word t, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaForm row.word t), ⟨t, rfl⟩, hcap, hterms⟩
  have hann :
      ((isRadial G ||
         (decide (59/10 ≤ G.cap) && ((List.finRange 16).filterMap fun j =>
           if j.val < row.word.sum then some (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.affineForm row.word j) else none).any
           (fun F => decide (G.terms = F))) ||
         ((List.finRange 7).map fun t => (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaRate row.word t, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.areaForm row.word t)).any
           (fun p => decide (p.1 ≤ G.cap) && decide (G.terms = p.2))) &&
        (isRadial G || decide ((0 : ℚ) ≤ G.cap))) = true ↔
      permitted l row G .annular ∧ liftable G .annular := by
    rw [haff, harea]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, permitted, liftable]
    tauto
  have hlinks :
      ((l.ears.filterMap fun j =>
        let w := row.word.getD j.val 0
        if w == 1 || w == 2 then
          some (linkRate row.word j, Fast.canonForm (polygonForm 1 (linkNodes row.word j)))
        else none).any fun p => decide (p.1 ≤ G.cap) && (Fast.canonForm G.terms == p.2)) = true ↔
      ∃ j ∈ l.ears, permitted l row G (.link j) := by
    simp only [List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨j, hj, hp⟩, hcap, hsame⟩
      split_ifs at hp with hw
      · obtain rfl := Option.some.inj hp
        rw [canonForm_eq_iff_same, decide_eq_true_eq] at hsame
        simp only [Bool.or_eq_true, beq_iff_eq] at hw
        exact ⟨j, hj, hj, hw, hcap, hsame⟩
    · rintro ⟨j, hj, _, hw, hcap, hsame⟩
      have hwb : (row.word.getD j.val 0 == 1 || row.word.getD j.val 0 == 2) = true := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hw
      refine ⟨(linkRate row.word j, Fast.canonForm (polygonForm 1 (linkNodes row.word j))),
        ⟨j, hj, ite_eq_left hwb⟩, hcap, ?_⟩
      dsimp only
      rw [canonForm_eq_iff_same, decide_eq_true_eq]
      exact hsame
  dsimp only at hlinks
  rw [Bool.or_eq_true, Bool.or_eq_true, hnorm, hann, Bool.and_eq_true, Bool.or_eq_true, hlinks]
  simp only [Bool.or_eq_true, Bool.and_eq_true, canonForm_eq_iff_same, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (hnormCase | hannCase | ⟨h0, hrest⟩)
    · obtain ⟨k, hk, hp, hl⟩ := hnormCase
      exact ⟨k, by simp [prices, hk], hp, hl⟩
    · exact ⟨.annular, by simp [prices], hannCase.1, hannCase.2⟩
    · rcases hrest with (((⟨hcap, hsame⟩ | ⟨hcap, hsame⟩) | ⟨hcap, hsame⟩) | ⟨hlen, hsame⟩) | ⟨j, hj, hperm⟩
      · exact ⟨.owner, by simp [prices], ⟨hcap, hsame⟩, h0⟩
      · exact ⟨.prefix, by simp [prices], ⟨hcap, hsame⟩, h0⟩
      · exact ⟨.all, by simp [prices], ⟨hcap, hsame⟩, h0⟩
      · exact ⟨.reverse, by simp [prices], ⟨hlen, h0, hsame⟩, h0⟩
      · exact ⟨.link j, by simp [prices, hj], hperm, h0⟩
  · rintro ⟨k, hk, hp, hl⟩
    simp only [prices, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hk
    rcases hk with ((((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩)) | hk)
    · exact Or.inr (Or.inl ⟨hp, hl⟩)
    · exact Or.inr (Or.inr ⟨hl, Or.inl (Or.inl (Or.inl (Or.inl hp)))⟩)
    · exact Or.inr (Or.inr ⟨hl, Or.inl (Or.inl (Or.inl (Or.inr hp)))⟩)
    · exact Or.inr (Or.inr ⟨hl, Or.inl (Or.inl (Or.inr hp))⟩)
    · exact Or.inr (Or.inr ⟨hl, Or.inl (Or.inr ⟨hp.1, hp.2.2⟩)⟩)
    · exact Or.inr (Or.inr ⟨hl, Or.inr ⟨j, hj, hp⟩⟩)
    · exact Or.inl ⟨k, hk, hp, hl⟩

private theorem supportFast_eq (l : Layout) (row : Row) :
    Fast.supportFast l row = decide (support l row) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold Fast.supportFast support
  dsimp only
  by_cases hhdr : 6 ≤ row.kind ∧ row.kind ≤ 9 ∧ l.ears.Nodup ∧ l.ears.length ≤ l.faces.length ∧
      l.extra.length + l.faces.length ≤ 28 ∧ l.faces.length ≤ 14
  · have hhdrBool : (decide (6 ≤ row.kind) && decide (row.kind ≤ 9) && decide l.ears.Nodup &&
        decide (l.ears.length ≤ l.faces.length) &&
        decide (l.extra.length + l.faces.length ≤ 28) &&
        decide (l.faces.length ≤ 14)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hhdr.1, hhdr.2.1⟩, hhdr.2.2.1⟩, hhdr.2.2.2.1⟩, hhdr.2.2.2.2.1⟩, hhdr.2.2.2.2.2⟩
    rw [hhdrBool]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hl28 : l.extra.length + l.faces.length ≤ 28 := hhdr.2.2.2.2.1
    by_cases hfaces : ∀ t ∈ l.faces, ∀ i ∈ nodes t, within l i
    · have hfacesBool : (l.faces.all fun t =>
          decide (within l t.1) && decide (within l t.2.1) && decide (within l t.2.2)) = true := by
        apply List.all_eq_true.mpr
        intro t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hfaces t ht t.1 (by simp [nodes]), hfaces t ht t.2.1 (by simp [nodes])⟩,
          hfaces t ht t.2.2 (by simp [nodes])⟩
      rw [hfacesBool]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hlegIff : (row.legs.all fun s =>
          decide (0 < s.costSq) &&
          ((decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
            decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
            Fast.coveredLegFast (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s)) ||
           Fast.freshLegFast l s ||
           (decide (within l s.a) && decide (within l s.b) && (s.costSq == 4 || s.costSq == 16)))) = true ↔
          ∀ s ∈ row.legs, 0 < s.costSq ∧ (oldLeg l row.word s ∨ freshLeg l s ∨ shellLeg l s) := by
        rw [List.all_eq_true]
        constructor
        · intro h s hs
          have h1 := h s hs
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            coveredLegFast_eq, freshLegFast_eq l hl28 hhdr.2.2.2.2.2 s] at h1
          refine ⟨h1.1, ?_⟩
          rcases h1.2 with (⟨⟨ha, hb⟩, hc⟩ | hf) | ⟨⟨ha, hb⟩, hs4⟩
          · exact Or.inl ⟨ha, hb, hc⟩
          · exact Or.inr (Or.inl hf)
          · exact Or.inr (Or.inr ⟨ha, hb, hs4⟩)
        · intro h s hs
          obtain ⟨hc0, hdis⟩ := h s hs
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            coveredLegFast_eq, freshLegFast_eq l hl28 hhdr.2.2.2.2.2 s]
          refine ⟨hc0, ?_⟩
          rcases hdis with ⟨ha, hb, hc⟩ | hf | ⟨ha, hb, hs4⟩
          · exact Or.inl (Or.inl ⟨⟨ha, hb⟩, hc⟩)
          · exact Or.inl (Or.inr hf)
          · exact Or.inr ⟨⟨ha, hb⟩, hs4⟩
      by_cases hlegs : ∀ s ∈ row.legs, 0 < s.costSq ∧ (oldLeg l row.word s ∨ freshLeg l s ∨ shellLeg l s)
      · have hlegsBool := hlegIff.mpr hlegs
        rw [hlegsBool]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [List.all_eq_true]
        constructor
        · intro h
          refine ⟨hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hl28, hhdr.2.2.2.2.2, hfaces, hlegs,
            fun t ht => ?_⟩
          have hg := h t ht
          rw [groupOK_eq l row (by omega) t.1, decide_eq_true_eq] at hg
          exact hg
        · intro hsup t ht
          rw [groupOK_eq l row (by omega) t.1, decide_eq_true_eq]
          exact hsup.2.2.2.2.2.2.2.2 t ht
      · have hlegsBool : (row.legs.all fun s =>
            decide (0 < s.costSq) &&
            ((decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
              decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
              Fast.coveredLegFast (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s)) ||
             Fast.freshLegFast l s ||
             (decide (within l s.a) && decide (within l s.b) && (s.costSq == 4 || s.costSq == 16)))) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact hlegs (hlegIff.mp h)
        rw [hlegsBool]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hsup
        exact hlegs hsup.2.2.2.2.2.2.2.1
    · have hfacesBool : (l.faces.all fun t =>
          decide (within l t.1) && decide (within l t.2.1) && decide (within l t.2.2)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        apply hfaces
        intro t ht i hi
        have htB := List.all_eq_true.mp h t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htB
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact htB.1.1
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact htB.1.2
          · rw [Finset.mem_singleton.mp hi]; exact htB.2
      rw [hfacesBool]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hsup
      exact hfaces hsup.2.2.2.2.2.2.1
  · have hhdrBool : (decide (6 ≤ row.kind) && decide (row.kind ≤ 9) && decide l.ears.Nodup &&
        decide (l.ears.length ≤ l.faces.length) &&
        decide (l.extra.length + l.faces.length ≤ 28) &&
        decide (l.faces.length ≤ 14)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hhdr ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    rw [hhdrBool]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hsup
    exact hhdr ⟨hsup.1, hsup.2.1, hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2.1⟩

@[csimp] theorem valid_eq_fast : valid = Fast.validFast := by
  funext l
  unfold valid Fast.validFast
  cases DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
  | none => rfl
  | some row => exact (supportFast_eq l row).symm
def blockOK (p : Payload) (n : Nat) : Bool := match readBlock p with
  | none=>false | some a=>decide (a.size=n) && a.all valid
theorem valid_at {p : Payload} {n : Nat} (ok : blockOK p n=true) {slot : Nat} {l : Layout} (get : ((readBlock p).getD #[])[slot]?=some l) :
    valid l=true := by
  cases h:readBlock p with
  | none=>simp [h] at get
  | some a=>
    simp only [blockOK,h] at ok
    have all := (Bool.and_eq_true_iff.mp ok).2
    exact Array.all_eq_true_iff_forall_mem.mp all l (Array.mem_of_getElem? (by simpa [h] using get))
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
