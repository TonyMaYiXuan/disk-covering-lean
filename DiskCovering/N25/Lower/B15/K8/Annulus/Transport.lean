module

public import DiskCovering.N25.Lower.B15.K8.Annulus.WindowBounds
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N25.Lower.B15.K8.Annulus.WindowBounds

@[expose] public section

/-! Sparse reuse and the full balanced ring use the same genuine vertices. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open K9.Exterior.NineExterior hiding out inner
open DoubleFan.Balanced (Site Shell Anchor)
open scoped BigOperators

inductive Scope where
  | sparse
  | marked (tip : Option Anchor)
  | central (tip : Option Anchor) (cap : Shell) (length : Fin 5)
  deriving Inhabited

def Scope.fits (p : Pattern) : Scope → Prop
  | .sparse => True
  | .marked m => p.marked=m
  | .central m s l => p.marked=m ∧ p.cap=s ∧ p.length=l

def Scope.edge (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : Scope → Site → Site → Bool
  | .sparse,u,v =>
    decide (u=v) || match decode u,decode v with
    | .outside a,.outside b => decide (b=a+1 ∨ a=b+1)
    | .shell i,.outside a | .outside a,.shell i => decide (a=left w i ∨ a=right w i)
    | .shell i,.shell j => decide (j=i+1 ∨ i=j+1)
    | _,_ => false
  | .marked m,u,v =>
    decide (u=v) || match decode u,decode v with
    | .outside a,.outside b => (Layout.Pattern.mk w m 0 0).ownerEdge a b
    | .shell i,.outside a | .outside a,.shell i => (Layout.Pattern.mk w m 0 0).onFan i a
    | .shell i,.shell j => decide (j=i+1 ∨ i=j+1)
    | _,_ => false
  | .central m s l,u,v => (Layout.Pattern.mk w m s l).edge u v

theorem Scope.sound (p : Pattern) (s : Scope) (fits : s.fits p) {u v : Site}
    (ok : s.edge p.word u v=true) : p.edge u v=true := by
  cases s with
  | central m c l =>
    obtain ⟨rfl,rfl,rfl⟩ := fits
    exact ok
  | marked m =>
    change p.marked=m at fits
    subst m
    by_cases h : u=v
    · simp [Layout.Pattern.edge,h]
    cases hu : decode u <;> cases hv : decode v <;>
      simp [Scope.edge,Layout.Pattern.edge,Layout.Pattern.onFan,Layout.Pattern.ownerEdge,h,hu,hv] at ok ⊢ <;> tauto
  | sparse =>
    by_cases h : u=v
    · simp [Layout.Pattern.edge,h]
    cases hu : decode u <;> cases hv : decode v <;>
      simp [Scope.edge,Layout.Pattern.edge,Layout.Pattern.onFan,Layout.Pattern.ownerEdge,h,hu,hv] at ok ⊢ <;> tauto

def «matches» (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (s : Scope) (m : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map) : Star → Bool
  | .empty | .single _ => true
  | .edge a b => s.edge w (m.apply a) (m.apply b)
  | .triangle a b c => s.edge w (m.apply a) (m.apply b) &&
      s.edge w (m.apply b) (m.apply c) && s.edge w (m.apply c) (m.apply a)

theorem matches_sound (p : Pattern) (s : Scope) (fits : s.fits p) (m : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map) (t : Star)
    (h : «matches» p.word s m t=true) : good p m t=true := by
  cases t with
  | empty | single _ => rfl
  | edge _ _ => exact s.sound p fits h
  | triangle _ _ _ =>
    simp only [«matches»,Bool.and_eq_true_iff] at h
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨s.sound p fits h.1.1,s.sound p fits h.1.2⟩,s.sound p fits h.2⟩

def spectrum (k : Fin 536) : {e : Entry // entryCheck e=true} :=
  if h : k.val<342 then DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.catalog ⟨k.val,h⟩
  else K9.Exterior.NineExterior.catalog ⟨k.val-342,by have := k.isLt; omega⟩

structure Header where
  source : Fin 536
  stars : Array Star

def Header.check (h : Header) := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.check (spectrum h.source).val h.stars
abbrev Certified := {h : Header // h.check=true}

def certify (rows : List Header) (ok : rows.all Header.check=true) : List Certified :=
  rows.attach.map fun r => ⟨r.val,List.all_eq_true.mp ok r.val r.property⟩

def headerFits (row : Certified) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (s : Scope) (m : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map) : Bool :=
  (List.finRange row.val.stars.size).all fun i=>«matches» w s m row.val.stars[i.val]!

theorem header_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (row : Certified) (s : Scope) (fits : s.fits p)
    (m : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map) (ok : headerFits row p.word s m=true) : False := by
  apply spectrum_impossible D m (spectrum row.val.source).property row.property
  apply List.all_eq_true.mpr
  intro i hi
  exact matches_sound p s fits m _ (List.all_eq_true.mp ok i hi)

def balancedWord : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word := ![1,2,2,2,2,2,2,2]

def rotateSite (v : Site) : Site := match decode v with
  | .outside a => out (a+11)
  | .shell i => DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.shellCode (i-3)
  | .deep _ => v

private theorem rotateInj : Function.Injective rotateSite := by decide +kernel

def balancedMap : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map := ⟨⟨11,false⟩,Array.ofFn (fun i : Fin 10=>rotateSite (inner i))⟩

theorem rotate_mapping : ∀ i : Site,balancedMap.apply i=rotateSite i := by decide +kernel

def faceFits (p : Pattern) (f : Finset Site) : Bool :=
  match (List.finRange 25).filter (fun i=>decide (i∈f)) with
  | [a,b,c] => decide (f={a,b,c} ∧ a≠b ∧ b≠c ∧ c≠a) &&
      p.edge (rotateSite a) (rotateSite b) && p.edge (rotateSite b) (rotateSite c) &&
      p.edge (rotateSite c) (rotateSite a)
  | _ => false

private theorem face_form (p : Pattern) (f : Finset Site) (ok : faceFits p f=true) :
    ∃a b c,f={a,b,c} ∧ a≠b ∧ b≠c ∧ c≠a ∧
      p.edge (rotateSite a) (rotateSite b)=true ∧ p.edge (rotateSite b) (rotateSite c)=true ∧
        p.edge (rotateSite c) (rotateSite a)=true := by
  simp only [faceFits] at ok
  split at ok
  next a b c _ =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    exact ⟨a,b,c,ok.1.1.1.1,ok.1.1.1.2.1,ok.1.1.1.2.2.1,ok.1.1.1.2.2.2,
      ok.1.1.2,ok.1.2,ok.2⟩
  next => contradiction

/-- One fixed rotation identifies the balanced ring. Only the 40 distinct
placements of its core are checked here. The twelve harmonic checks are reused. -/
private theorem balanced_faces : (List.finRange 8).all (fun s=>(List.finRange 5).all
    (fun l=>(DoubleFan.Balanced.faces (s+3) l).checkAll
      (faceFits ⟨balancedWord,none,s,l⟩)))=true := by native_decide

theorem balanced_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (word : p.word=balancedWord) (mark : p.marked=none) : False := by
  classical
  let sites : Site ↪ Fin C.m := (⟨rotateSite,rotateInj⟩ : Site ↪ Site).trans D.sites
  let phase := switchFrame D.frame balancedMap.owners
  apply DoubleFan.Balanced.impossible (hB:=hB) (s:=p.cap+3) (l:=p.length)
  refine ⟨phase,sites,?_,?_⟩
  · intro a i hi
    change DoubleFan.Balanced.HasOwner C
      (originalIndex C hB (switchFrame D.frame balancedMap.owners) a) (D.sites (rotateSite i))
    rw [← rotate_mapping i]
    exact endpoint_owner D balancedMap a i hi
  · intro f hf
    have gate := List.all_eq_true.mp (List.all_eq_true.mp balanced_faces p.cap (List.mem_finRange _))
      p.length (List.mem_finRange _)
    have check := (Finset.checkAll_eq_true _ _).mp gate f hf
    have eqn : Layout.Pattern.mk balancedWord none p.cap p.length=p := by
      cases p; simp_all
    rw [eqn] at check
    obtain ⟨a,b,c,rfl,ab,bc,ca,u,v,w⟩ := face_form p f check
    have adj {a b : Site} (ne : a≠b) (h : p.edge (rotateSite a) (rotateSite b)=true) :
        VoronoiAdjacent C.center (sites a) (sites b) := (D.edges _ _ h).resolve_left
          (fun he => ne (sites.injective he))
    let triangle : VoronoiFace C.center := ⟨{sites a,sites b,sites c},
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
        (adj ab u) (adj bc v) (adj ca w)⟩
    refine ⟨triangle,?_⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [triangle]

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport
