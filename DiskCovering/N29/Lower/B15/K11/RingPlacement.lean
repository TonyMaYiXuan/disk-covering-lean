module

public import DiskCovering.N29.Lower.B15.FullWinding
public import DiskCovering.N29.Lower.B15.K11.RingWords
public import DiskCovering.N29.Lower.B15.Bridge.WordMirror

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Site := Fin 26
def inside (j : S) : Site := ⟨j.val,by omega⟩
def outside (i : O) : Site := ⟨11+i.val,by omega⟩
def code (v : Site) : S ⊕ O :=
  if h : v.val<11 then .inl ⟨v.val,h⟩ else .inr ⟨v.val-11,by omega⟩
private theorem in_code : ∀ j,code (inside j)=.inl j := by decide
private theorem out_code : ∀ j,code (outside j)=.inr j := by decide

def centers (g : S→ℕ) : Finset (Finset Site) :=
  Finset.univ.biUnion (fun j : S => (Finset.range (g j)).image (fun k =>
    let u := ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+k:ℕ):O)
    ({inside j,outside u,outside (u+1)}:Finset Site))) ∪
  Finset.univ.image (fun j : S =>
    ({inside j,inside (j+1),outside ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+g j:ℕ):O)}:Finset Site))

def coord {r} {g : S→ℕ} (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) (s : Site) := (code s).elim B.inner B.outer

theorem face_rods {r} {g : S→ℕ} (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) {t : Finset Site} (inRing : t∈centers g) :
    ∃ w,∀ z∈t,sqDist (coord B z) w≤r^2 := by
  rcases Finset.mem_union.mp inRing with h|h
  · obtain ⟨j,_,slice⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp slice
    obtain ⟨w,pay⟩ := B.rim j k (Finset.mem_range.mp hk)
    refine ⟨w,fun z hz => (sqDist_swap _ _).trans_le (pay _ ?_)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [coord,in_code,out_code]
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨w,pay⟩ := B.shell j
    refine ⟨w,fun z hz => (sqDist_swap _ _).trans_le (pay _ ?_)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [coord,in_code,out_code]

def raw (id : Id) (f : Bool) (a j : S) := gAt id (if f then a-j else a+j)
def oldShell (f : Bool) (a j : S) := if f then a-j else j-a
def offset (id : Id) (f : Bool) (a : S) : O :=
  let j := oldShell f a 0
  ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (raw id f a) j.val+(if f then raw id f a j else 0):ℕ):O)
def oldOwner (k : O) (f : Bool) (i : O) := if f then k-i else k+i
def oldHand (k : O) (f : Bool) (i : O) := k+Bridge.Classification.FifteenBridgeTrace.RunBook.turnHand f i
def oldSite (id : Id) (f : Bool) (a : S) (s : Site) :=
  (code s).elim (fun j => inside (oldShell f a j)) (fun j => outside (oldOwner (offset id f a) f j))

private theorem endpoints : ∀ (f : Bool) (k i : O),
    oldOwner k f i=(if f then oldHand k f i+1 else oldHand k f i) ∧
    oldOwner k f (i+1)=(if f then oldHand k f i else oldHand k f i+1) := by decide
def transports (id : Id) := ∀ (f : Bool) (a : S), ∀ t ∈ centers (gAt id),
  t.image (oldSite id f a) ∈ centers (raw id f a)
-- Only the actual center triples participate in each transport.
instance (i : Id) : Decidable (transports i) :=
  let source := centers (gAt i)
  @Fintype.decidableForallFintype _ _ (fun f =>
    @Fintype.decidableForallFintype _ _ (fun a =>
      let target := centers (raw i f a)
      @Finset.decidableDforallFinset (Finset Site) source
        (fun t _ => t.image (oldSite i f a) ∈ target) (fun _ _ => inferInstance)) inferInstance)
    inferInstance

structure Placement (g : S→ℕ) (r : ℝ) where
  center : Site→Point
  anchor : O→Point
  angle : O→ℝ
  order : Bridge.Classification.FifteenBridgeTrace.RunBook.Ordered anchor angle
  seam : ∀ i,sqDist (center (outside i)) (anchor i)≤r^2 ∧
    sqDist (center (outside (i+1))) (anchor i)≤r^2
  face : ∀ t∈centers g,∃ w,∀ j∈t,sqDist (center j) w≤r^2

  tied : ∀ i, sqDist (center (outside i)) (anchor i) = sqDist (center (outside (i+1))) (anchor i)

theorem placement {r} {g : S→ℕ} (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) (id : Id) (f : Bool) (a : S)
    (transport : transports id) («matches» : ∀ j,g j=raw id f a j) :
    ∃ U : Placement (gAt id) r,
      U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite id f a j))) ∧
      U.anchor=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (B.hand (oldHand (offset id f a) f i))) := by
  let k := offset id f a
  let c := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite id f a j))
  let q := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (B.hand (oldHand k f i))
  obtain ⟨G,ord⟩ := Bridge.Classification.FifteenBridgeTrace.RunBook.ordering f _ _ (Bridge.Classification.FifteenBridgeTrace.RunBook.shift B.ordered k)
  refine ⟨⟨c,q,G,ord,?_,?_,?_⟩,rfl,rfl⟩
  · intro i
    have bounds := B.seam (oldHand k f i)
    have eq := endpoints f k i
    simp only [c,q,oldSite,out_code,Sum.elim_inr,coord,dist_orient]
    change sqDist (B.outer (oldOwner k f i)) _ ≤ _ ∧ sqDist (B.outer (oldOwner k f (i+1))) _ ≤ _
    rw [eq.1,eq.2];cases f <;> simp_all
  · intro t h
    have m := transport f a t h
    rw [←funext «matches»] at m
    obtain ⟨w,rods⟩ := face_rods B m
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun j hj => by
      dsimp only [c];rw [dist_orient];exact rods _ (Finset.mem_image_of_mem _ hj)⟩
  · intro i
    have tie := B.tied (oldHand k f i)
    have eq := endpoints f k i
    simp only [c,q,oldSite,out_code,Sum.elim_inr,coord,dist_orient]
    change sqDist (B.outer (oldOwner k f i)) _ = sqDist (B.outer (oldOwner k f (i+1))) _
    rw [eq.1,eq.2]
    cases f <;> first | exact tie | exact tie.symm
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
