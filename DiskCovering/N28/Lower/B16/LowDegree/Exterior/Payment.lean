module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Energy.Repricing
public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Winding
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
public import DiskCovering.N28.Lower.B16.LowDegree.Leaf9
public import DiskCovering.N28.Lower.B16.LowDegree.Leaf10
public import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.Energy.Repricing
meta import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Winding
meta import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
meta import DiskCovering.N28.Lower.B16.LowDegree.Leaf9
meta import DiskCovering.N28.Lower.B16.LowDegree.Leaf10
meta import DiskCovering.N28.Lower.Classification.AnnularCensus

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Forms DiskCovering.N28.Lower.Energy.Area.Annulus DiskCovering.N28.Lower.Energy.Area.Annulus.Weak
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.AnnularCensus
open DiskCovering.N28.Lower.Energy.Area.BandWords
open scoped BigOperators

inductive Shape where
  | eqPair (h x y : Site)
  | unit (h : Site)
  | face (x y z : Site)
  | area (cycle : List Arc) (capacity : ℚ)
  | wind (cycle : List Arc)
  deriving DecidableEq

def shape : Charge → Option Shape
  | .equalPair h x y _ _ _ => some (.eqPair h x y)
  | .diagonal h _ => some (.unit h)
  | .face x y z _ _ _ _ => some (.face x y z)
  | .upperArea p _ c => some (.area p c)
  | .winding p _ => some (.wind p)
  | _ => none

def Shape.Holds (z : Site → Point) : Shape → Prop
  | .eqPair h x y => sqDist (z h) (z x)=sqDist (z h) (z y) ∧ sqDist (z h) (z x)≤(U:ℝ)^2
  | .unit h => sqNorm (z h)=1
  | .face a b c => ∃ p : Point,sqDist p (z a)=sqDist p (z b) ∧
      sqDist p (z a)=sqDist p (z c) ∧ sqDist p (z a)≤(U:ℝ)^2
  | .area p c => DiskCovering.N28.Lower.Energy.Area.Network.area p z≤(c:ℝ)*(U:ℝ)^2
  | .wind p => OrderedWinding p z

theorem physical_iff {q : Charge} {f : Shape} (h : shape q=some f) (z : Site → Point) :
    q.Physical z ↔ f.Holds z := by
  cases q <;> simp only [shape,Option.some.injEq,reduceCtorEq] at h <;> subst f <;> rfl

def sourceWord (k key : Nat) := List.ofFn (fun i:Fin k=>key/256^(k-1-i.val)%256-48)
def textKey (w : List Nat) := DiskCovering.N28.Lower.Energy.Area.BandWords.ascii (String.join (w.map toString))

def cost : Charge→ℚ
  | .winding arcs w=> -(5*(w:ℚ)*windingFloor arcs.length)
  | .upperArea arcs w c=> if arcs==cycle 16 16 then (w:ℚ)*((38*triangleCap-27/100)*U^2)
      else (w:ℚ)*(c*U^2)
  | q=>q.budget

def allowed (w : List Nat) (q : Charge) := (shape q).any fun f=>
  (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.list ⟨w,#[]⟩).any (fun g=>shape g==some f) ||
    f==Shape.area (cycle 16 16) (34*triangleCap+4) ||
    f==Shape.area (cycle 32 w.length) ((20-(w.length:ℚ))*triangleCap)

def fits (k : Nat) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) :=
  let w:=sourceWord k r.key
  textKey w==r.key && decide ((r.charges.map cost).sum<0) && r.charges.all (allowed w)

def banks (k : Nat) := if k=9 then DiskCovering.N28.Lower.B16.LowDegree.Leaf9.blocks else DiskCovering.N28.Lower.B16.LowDegree.Leaf10.blocks
def known (k : Nat) := if k=9 then DiskCovering.N28.Lower.B16.LowDegree.Leaf9.keyGroups.flatten else DiskCovering.N28.Lower.B16.LowDegree.Leaf10.keyGroups.flatten

def endpoint (w : List Nat) (i : Fin w.length) : Fin 16 := Fin.ofNat 16 ((w.take (i.val+1)).sum)
def frequency (w : List Nat) (a : Fin 16) := (Finset.univ.filter (fun i => endpoint w i=a)).card
def singles (w : List Nat) := (Finset.univ.filter (fun a => frequency w a=1)).card
def multiples (w : List Nat) := (Finset.univ.filter (fun a => 2≤frequency w a)).card

theorem card_comp {α β : Type*} [Fintype α] [Fintype β] (e : α≃β)
    (P : β→Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a => P (e a))).card=(Finset.univ.filter P).card := by
  rw [Finset.card_filter,Finset.card_filter]
  exact e.sum_comp (fun b => if P b then 1 else 0)

def supported (w : List Nat) := decide ((16,w.length,singles w,multiples w)∈Classification.SupportPrice.originalRows)

private def price9 := lookupIndex id DiskCovering.N28.Lower.B16.LowDegree.Leaf9.keyGroups.flatten
private def price10 := lookupIndex id DiskCovering.N28.Lower.B16.LowDegree.Leaf10.keyGroups.flatten
private def accept (k : Nat) (w : List Nat) :=
  decide (sourceWord k (textKey w)=w) &&
  if k=9 then present (keys:=DiskCovering.N28.Lower.B16.LowDegree.Leaf9.keyGroups.flatten) id price9 (textKey w)
  else present (keys:=DiskCovering.N28.Lower.B16.LowDegree.Leaf10.keyGroups.flatten) id price10 (textKey w)

private def bucket (k d : Nat) := (words digits (k-1) (16-d)).all fun tail =>
  let w := d::tail
  let m := selectMove w
  !supported w || (decide (m.turn<k) && accept k (m.word w))

private theorem b9_0 : bucket 9 0=true := by native_decide
private theorem b9_1 : bucket 9 1=true := by native_decide
private theorem b9_2 : bucket 9 2=true := by native_decide
private theorem b9_3 : bucket 9 3=true := by native_decide
private theorem pass9 : ∀ d∈digits,bucket 9 d=true := by
  intro d hd
  simp [digits] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact b9_0
  · exact b9_1
  · exact b9_2
  · exact b9_3
private theorem b10_0 : bucket 10 0=true := by native_decide
private theorem b10_1 : bucket 10 1=true := by native_decide
private theorem b10_2 : bucket 10 2=true := by native_decide
private theorem b10_3 : bucket 10 3=true := by native_decide
private theorem pass10 : ∀ d∈digits,bucket 10 d=true := by
  intro d hd
  simp [digits] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact b10_0
  · exact b10_1
  · exact b10_2
  · exact b10_3

theorem at_word {k : Nat} (sz : k=9 ∨ k=10) (w : List Nat) (len : w.length=k)
    (mass : w.sum=16) (small : ∀ i∈w,i≤3) (sup : supported w=true) :
    ∃ m : Move,m.turn<w.length ∧ sourceWord k (textKey (m.word w))=m.word w ∧ textKey (m.word w)∈known k := by
  have pass : ∀ d∈digits,bucket k d=true := by rcases sz with rfl|rfl; exact pass9; exact pass10
  cases w with
  | nil => simp at len; omega
  | cons d w =>
    have dg {x} (h : x≤3) : x∈digits := by simp [digits]; omega
    have raw := complete digits w (fun x hx => dg (small x (List.mem_cons_of_mem d hx)))
    have tailLen : w.length=k-1 := by simp only [List.length_cons] at len; omega
    have tailSum : w.sum=16-d := by simp only [List.sum_cons] at mass; omega
    rw [tailLen,tailSum] at raw
    let m := selectMove (d::w)
    have h := List.all_eq_true.mp (pass d (dg (small d List.mem_cons_self))) w raw
    change ((!supported (d::w)) || (decide (m.turn<k) && accept k (m.word (d::w))))=true at h
    simp only [sup,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    refine ⟨m,len.symm ▸ h.1,?_⟩
    have ok := Bool.and_eq_true_iff.mp h.2
    refine ⟨of_decide_eq_true ok.1,?_⟩
    rcases sz with rfl|rfl
    · exact present_mem id price9 ok.2
    · exact present_mem id price10 ok.2

private theorem fit9_0 : Leaf9.Block000.certified.rows.all (fits 9)=true := by native_decide
private theorem fit9_1 : Leaf9.Block001.certified.rows.all (fits 9)=true := by native_decide
private theorem fit9_2 : Leaf9.Block002.certified.rows.all (fits 9)=true := by native_decide
private theorem fit9_3 : Leaf9.Block003.certified.rows.all (fits 9)=true := by native_decide
private theorem fit9_4 : Leaf9.Block004.certified.rows.all (fits 9)=true := by native_decide
private theorem fit9_5 : Leaf9.Block005.certified.rows.all (fits 9)=true := by native_decide
theorem all9 : (banks 9).Forall (fun b => b.2.rows.all (fits 9)=true) := by
  change DiskCovering.N28.Lower.B16.LowDegree.Leaf9.blocks.Forall _
  simp only [DiskCovering.N28.Lower.B16.LowDegree.Leaf9.blocks,List.forall_cons]
  exact ⟨fit9_0, fit9_1, fit9_2, fit9_3, fit9_4, fit9_5, True.intro⟩

private theorem fit10_0 : Leaf10.Block000.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_1 : Leaf10.Block001.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_2 : Leaf10.Block002.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_3 : Leaf10.Block003.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_4 : Leaf10.Block004.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_5 : Leaf10.Block005.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_6 : Leaf10.Block006.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_7 : Leaf10.Block007.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_8 : Leaf10.Block008.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_9 : Leaf10.Block009.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_10 : Leaf10.Block010.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_11 : Leaf10.Block011.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_12 : Leaf10.Block012.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_13 : Leaf10.Block013.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_14 : Leaf10.Block014.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_15 : Leaf10.Block015.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_16 : Leaf10.Block016.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_17 : Leaf10.Block017.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_18 : Leaf10.Block018.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_19 : Leaf10.Block019.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_20 : Leaf10.Block020.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_21 : Leaf10.Block021.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_22 : Leaf10.Block022.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_23 : Leaf10.Block023.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_24 : Leaf10.Block024.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_25 : Leaf10.Block025.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_26 : Leaf10.Block026.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_27 : Leaf10.Block027.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_28 : Leaf10.Block028.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_29 : Leaf10.Block029.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_30 : Leaf10.Block030.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_31 : Leaf10.Block031.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_32 : Leaf10.Block032.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_33 : Leaf10.Block033.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_34 : Leaf10.Block034.certified.rows.all (fits 10)=true := by native_decide
private theorem fit10_35 : Leaf10.Block035.certified.rows.all (fits 10)=true := by native_decide
theorem all10 : (banks 10).Forall (fun b => b.2.rows.all (fits 10)=true) := by
  change DiskCovering.N28.Lower.B16.LowDegree.Leaf10.blocks.Forall _
  simp only [DiskCovering.N28.Lower.B16.LowDegree.Leaf10.blocks,List.forall_cons]
  exact ⟨fit10_0, fit10_1, fit10_2, fit10_3, fit10_4, fit10_5, fit10_6, fit10_7, fit10_8, fit10_9, fit10_10, fit10_11, fit10_12, fit10_13, fit10_14, fit10_15, fit10_16, fit10_17, fit10_18, fit10_19, fit10_20, fit10_21, fit10_22, fit10_23, fit10_24, fit10_25, fit10_26, fit10_27, fit10_28, fit10_29, fit10_30, fit10_31, fit10_32, fit10_33, fit10_34, fit10_35, True.intro⟩

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem shell_bound (small : (originalBlock A.root).card≤11) (hu : σ≤upperRadius) :
    (∑i,cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate _ i))))/2 ≤
      (20-(A.rim.size:ℝ))*(triangleCap:ℝ)*upperRadius^2 := by
  let F:=Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)
  have cnt : (F.card:ℝ)≤20-(A.rim.size:ℝ):=by
    have n : F.card+A.rim.size≤20:=by have e:=A.faces;dsimp only [F];omega
    have n':(F.card:ℝ)+A.rim.size≤20:=by exact_mod_cast n
    linarith only [n']
  have hc := mul_le_mul_of_nonneg_right cnt (show 0≤(triangleCap:ℝ) by norm_num [triangleCap])
  have ha:=mul_le_mul_of_nonneg_left ElevenShell.StarExclusion.sharp_le_triangleCap (show 0≤(F.card:ℝ) by positivity)
  have pos:=mul_nonneg (show 0≤20-(A.rim.size:ℝ) by linarith only [cnt,show 0≤(F.card:ℝ) by positivity])
    (show 0≤(triangleCap:ℝ) by norm_num [triangleCap])
  have sq := (sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).mpr hu
  exact (Classification.AnnularRodRows.rim_area A).trans (mul_le_mul (ha.trans hc) sq (sq_nonneg _) pos)

private theorem winding_paid (arcs : List Arc) (w:Nat) (y:Site→Point) (h:OrderedWinding arcs y) :
    energy (Charge.winding arcs w).terms y≤4*(cost (.winding arcs w):ℝ) := by
  have H:=mul_le_mul_of_nonneg_left (winding arcs y h) (show (0:ℝ)≤w by positivity)
  rw [DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms,energy_append,turns_energy,chord_energy]
  simp only [cost,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  linarith only [H]

theorem charged {w : List Nat} (L : Layout A w) (k : Nat) (_len : w.length=k)
    (small : (originalBlock A.root).card≤11) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    {q : Charge} (eligible : allowed w q=true) (ok : q.lowerOK=true) :
    energy q.terms L.point≤4*(cost q:ℝ) := by
  have weak:=L.physical (s:=⟨w,#[]⟩) hn hu hx hd
  have shell : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 w.length) L.point≤((20-(w.length:ℝ))*(triangleCap:ℝ))*upperRadius^2:=by
    rw [UnmarkedRing.Layout.cycle_points L.point _ L.shellSite,area_read L.shell (fun j=>d (A.rim.vertex j))]
    have h : w.length=A.rim.size:=by simpa using Fintype.card_congr L.shell.map
    rw [h];exact shell_bound small hu
  have outer : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) L.point≤(38*(triangleCap:ℝ)-27/100)*upperRadius^2:=by
    rw [UnmarkedRing.Layout.cycle_points L.point _ L.owner,area_read L.outer (fun j=>d (C.owner j))]
    have hh:=DiskCovering.N28.Lower.B16.StarArea.owner_budget C hn L.sixteen hx hd
    simp only [←(boundary_next_eq_finRotate C)]
    exact hh.trans (mul_le_mul_of_nonneg_right (by
      have h:Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤(triangleCap:ℝ):=ElevenShell.StarExclusion.sharp_le_triangleCap;linarith) (sq_nonneg _))
  have outer_paid (price : ℕ) (capacity : ℚ) :
      energy (Charge.upperArea (cycle 16 16) price capacity).terms L.point ≤
        4 * (cost (.upperArea (cycle 16 16) price capacity) : ℝ) := by
    change energy (Charge.upperArea (cycle 16 16) price (38*triangleCap-27/100)).terms L.point ≤ _
    have hc : cost (.upperArea (cycle 16 16) price capacity) =
        (Charge.upperArea (cycle 16 16) price (38*triangleCap-27/100)).budget := by
      simp [cost, DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget]
    rw [hc]
    exact DiskCovering.N28.Lower.Energy.Area.Network.Charge.paid _ L.point (by
      change _ ≤ (((38*triangleCap - 27/100 : ℚ) : ℝ))*(U : ℝ)^2
      push_cast
      exact outer) rfl
  obtain ⟨f,hf,hit⟩:=(Option.any_eq_true _ _).mp eligible
  have finish (physical : q.Physical L.point) : energy q.terms L.point≤4*(cost q:ℝ):=by
    cases q <;> try exact DiskCovering.N28.Lower.Energy.Area.Network.Charge.paid _ _ (DiskCovering.N28.Lower.Energy.Area.Network.Charge.of_physical _ _ physical ok) ok
    case winding arcs t => exact winding_paid _ _ _ physical
    case upperArea arcs t c =>
      by_cases e:arcs=cycle 16 16
      · subst arcs
        exact outer_paid t c
      · simpa [cost,e,DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget] using DiskCovering.N28.Lower.Energy.Area.Network.Charge.paid (.upperArea arcs t c) L.point physical rfl
  rcases Bool.or_eq_true_iff.mp hit with h|eq
  · rcases Bool.or_eq_true_iff.mp h with regular|own
    · obtain ⟨g,hg,eq⟩:=List.any_eq_true.mp regular
      exact finish ((physical_iff hf _).mpr ((physical_iff (beq_iff_eq.mp eq) _).mp (weak g hg)))
    · rw [beq_iff_eq.mp own] at hf
      cases q <;> simp only [shape, Option.some.injEq, reduceCtorEq] at hf
      case upperArea arcs price capacity =>
        obtain ⟨rfl, _⟩ := Shape.area.inj hf
        exact outer_paid price capacity
  · apply finish
    apply (physical_iff hf _).mpr
    rw [beq_iff_eq.mp eq]
    change _≤_
    push_cast
    exact shell

theorem excludes {k : Nat} (sz : k=9 ∨ k=10) {w : List Nat} (len : w.length=k)
    (id : sourceWord k (textKey w)=w) (member : textKey w∈known k) (L : Layout A w)
    (small : (originalBlock A.root).card≤11) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) : False := by
  have find : ∃ b∈banks k,∃ r∈b.2.rows,r.key=textKey w:=by
    rcases sz with rfl|rfl
    · obtain ⟨b,h,r,mem,e,_⟩:=DiskCovering.N28.Lower.B16.LowDegree.Leaf9.at_key _ member;exact ⟨b,h,r,mem,e⟩
    · obtain ⟨b,h,r,mem,e,_⟩:=DiskCovering.N28.Lower.B16.LowDegree.Leaf10.at_key _ member;exact ⟨b,h,r,mem,e⟩
  obtain ⟨b,hb,r,hr,key⟩:=find
  have all : (banks k).Forall (fun b=>b.2.rows.all (fits k)=true):=by rcases sz with rfl|rfl;exact all9;exact all10
  obtain ⟨hdr,rows⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.forall_iff_forall_mem.mp all b hb) r hr)
  have negative:(r.charges.map cost).sum<0:=of_decide_eq_true (Bool.and_eq_true_iff.mp hdr).2
  rw [key,id] at rows
  obtain ⟨lower,_⟩:=Bool.and_eq_true_iff.mp (b.2.checked_rows r hr)
  have sound := DiskCovering.N28.Lower.Energy.Area.Repricing.nonnegative r (b.2.checked_rows r hr) L.point
  have payments:=fun q (hq:q∈r.charges)=>charged L k len small hn hu hx hd (List.all_eq_true.mp rows q hq)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp lower).2 q hq)
  have sum_pay (l : List Charge) (h : ∀ q∈l,energy q.terms L.point≤4*(cost q:ℝ)) :
      energy (l.flatMap DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms) L.point≤4*((l.map cost).sum:ℝ):=by
    induction l with
    | nil => simp [energy]
    | cons a l ih =>
      have u:=h a List.mem_cons_self
      have rest:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
      simp only [List.flatMap_cons,energy_append,List.map_cons,List.sum_cons,Rat.cast_add]
      linarith only [u,rest]
  have neg:((r.charges.map cost).sum:ℝ)<0:=by exact_mod_cast negative
  linarith only [sound,sum_pay _ payments,neg]

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
