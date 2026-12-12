module

public import DiskCovering.N30.Lower.B18.Caps.Single.Bank
public import DiskCovering.N30.Lower.B16.StarFaceGeometry
public import Mathlib.Data.Fintype.Pi
meta import DiskCovering.N30.Lower.B18.Caps.Single.Bank

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap
open DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap (core)
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Circle (mirror)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile K10.B18Actual.TenOuter
open B15.PositiveCells.ShellFan B16.StarFaceGeometry Classification.EighteenFan.OuterPairs
open scoped Classical

def back (k : Nat) := decide (k/(256*10)%2=1)
def slot (k : Nat) : Fin 10 := Fin.ofNat 10 (k/256)
def gauge (k : Nat) : K10.B18Actual.TenFaceMap.Frame := ⟨Fin.ofNat 18 (k/5120),Fin.ofNat 10 (k/(5120*18)),false⟩
def digit (k : Nat) (a : Fin 10) := if back k then 2-a else a
def layout (m : Fin 5) (a b : Fin 10) :=
  let k:=Bank.code m a b
  DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.faces m (digit k a) (digit k b) (slot k)
def put (k : Nat) (fs : List (List Nat)) := if back k then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces fs else fs

def check (m : Fin 5) (a b : Fin 10) :=
  let k:=Bank.code m a b
  decide (k%256<Bank.bank.val.size) &&
    DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.supports (Bank.get (k%256)) (layout m a b) &&
    K10.B18Actual.TenFaceMap.fits (gauge k) (put k (layout m a b)) (DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.raw m a b)

theorem pass : ∀m : Fin 5,∀a b : Fin 10, a≠1 ∨ b≠1 → check m a b=true := by native_decide

private theorem at_tip : ∀m : Fin 5,
    ((DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.raw m 1 1).filter (fun t=>K10.B18Actual.TenOuter.shell 1∈t)).card=3:=by native_decide

theorem deficits : ∀ w : Fin 10 → Fin 3, (∑ i,(w i).val)=18 →
    ∃ a b : Fin 10, ∀i,(w i).val=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.steps a b i := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

theorem shell_preimage (pair : deepSites M.diagram.center={x,y}) (j : Fin 10) (s : Site)
    (same : interpret M P hk hb x y s=K10.B18Actual.TenCuts.site M P hk j) : s=K10.B18Actual.TenOuter.shell j := by
  let z:=K10.B18Actual.TenCuts.site M P hk j
  have shellSite : z∈shellSites M.diagram.center:=K10.B18Actual.TenCuts.site_mem M P hk _
  have interior : z∈Q D:=(Finset.mem_filter.mp shellSite).1
  rcases s with i|(i|d)
  · have bd : interpret M P hk hb x y (.inl i) ∈ interiorSites M.diagram.center :=
      same ▸ interior
    exact ((mem_interiorSites.mp bd) (M.diagram.boundary.owner_boundary _)).elim
  · have eq := congrArg Fin.val (P.vertex.injective same)
    simp only [Fin.val_cast] at eq
    exact congrArg K10.B18Actual.TenOuter.shell (Fin.ext eq)
  · have dsite : interpret M P hk hb x y (.inr (.inr d))∈deepSites M.diagram.center:=by
      rw [pair];cases d <;> simp [interpret,K10.Bare.B18Actual.BareGrammar.label]
    exact ((Finset.mem_sdiff.mp dsite).2 (same.symm ▸ shellSite)).elim

include hb in
theorem small_star (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (j : Fin 10) (F : Finset (Finset Site)) (same : K10.B18Actual.TenFaceMap.source M P hk whole x y=F)
    (count : (F.filter (fun t=>K10.B18Actual.TenOuter.shell j∈t)).card≤3) : False := by
  let I:=interpret M P hk hb x y
  let z:=K10.B18Actual.TenCuts.site M P hk j
  let nearby:=F.filter (fun f=>K10.B18Actual.TenOuter.shell j∈f)
  have full:=K10.B18Actual.TenRaw.original_rows M P hk whole hb x y hm pair edge
  change (K10.B18Actual.TenFaceMap.source M P hk whole x y).image (Finset.image I)=_ at full
  rw [same] at full
  have inside : z∈Q D:=(Finset.mem_filter.mp (K10.B18Actual.TenCuts.site_mem M P hk j)).1
  have included : (B16.StarFaceGeometry.star M.diagram.center z).image Subtype.val⊆nearby.image (Finset.image I):=by
    intro f h
    obtain ⟨g,close,rfl⟩:=Finset.mem_image.mp h
    have all: g.val∈(Finset.univ : Finset M.diagram.Face).image Subtype.val:=Finset.mem_image_of_mem _ (Finset.mem_univ g)
    obtain ⟨t,on,eq⟩:=Finset.mem_image.mp (full.symm ▸ all)
    have member:= (mem_star _ _).mp close
    rw [←eq] at member
    obtain ⟨v,vt,ident⟩:=Finset.mem_image.mp member
    have fixed:=shell_preimage M P hk hb x y pair j v ident
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨on,fixed ▸ vt⟩,eq⟩
  have upper:=(Finset.card_le_card included).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Subtype.val_injective,star_card M.diagram.normalizedCover (mem_interiorSites.mp inside)] at upper
  change nearby.card≤3 at count
  have degree:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points z
    (mem_interiorSites.mp inside)
  omega

include hb in
/-- For the five possible single caps, all 55 positions of the two missing
owner steps are covered; a doubled deficit at the cap tip is excluded by the
actual full star degree. No price or geometric fit of the outer belt is assumed. -/
theorem at_deficits (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (m : Fin 5) (a b : Fin 10) (same : K10.B18Actual.TenFaceMap.source M P hk whole x y=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.raw m a b) : False := by
  by_cases bad : a=1 ∧ b=1
  · rw [bad.1,bad.2] at same
    exact small_star M P hk whole hb x y hm pair edge 1 _ same (at_tip m).le
  have accepted:=pass m a b (by tauto)
  unfold check at accepted
  obtain ⟨both,mount⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨valid,motion⟩:=Bool.and_eq_true_iff.mp both
  let k:=Bank.code m a b
  rw [←same] at mount
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge _ _ mount
  have ok:=Bank.accepted (k%256) (of_decide_eq_true valid)
  by_cases mirror : back k=true
  · have table : K9.Shell.B18Actual.NineSource.Table D hb (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces (layout m a b)):=by simpa only [put,k,mirror,ite_true] using T
    exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.measurements table) M.diagram.radius_nonneg
      (M.diagram.rho_lt.trans radius_lt_upperRadius).le _ ok motion
  · have no : back k=false:=Bool.eq_false_iff.mpr mirror
    have table : K9.Shell.B18Actual.NineSource.Table D hb (layout m a b):=by simpa only [put,k,no,Bool.false_eq_true,ite_false] using T
    exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes table _ ok motion

private theorem unmarked_word (w : Word) (a b : Fin 10) (counts : w.width=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.steps a b)
    (none : ∀i j,w.skip i j=false) : w=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.word a b := by
  obtain ⟨widths,mark⟩:=w
  change widths=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.steps a b at counts
  subst widths
  have all : mark=fun _ _=>false:=by funext i j;exact none i j
  rw [all]; rfl

include hb in
theorem original_word (zero : ears D=0) (small : ∀i,width M P whole i≤2) :
    ∃ a b : Fin 10,originalWord M P hk whole=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.word a b := by
  let W:=originalWord M P hk whole
  have few : ears D≤1:=by omega
  have empty : Planar.B18Actual.RunGeometry.marked M P whole=∅ :=
    Finset.card_eq_zero.mp ((Planar.B18Actual.RunGeometry.ear_count M P whole few).trans zero)
  have jumpOne (i : Fin P.size) (j : Fin (width M P whole i)) : jump M P whole i j=1 := by
    rcases jump_shape M P whole few i j with ⟨one,_,_⟩|⟨two,_,_⟩
    · exact one
    · have mem : (⟨i,j⟩ : Port M P whole)∈Planar.B18Actual.RunGeometry.marked M P whole:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
      rw [empty] at mem
      exact (Finset.notMem_empty _ mem).elim
  let w (j : Fin 10) : Fin 3:=⟨W.width j,by exact Nat.lt_succ_of_le (small _)⟩
  have total_original : (∑i,width M P whole i)=18 := by
    have sum:=(runs M P whole few).total
    simpa only [jumpOne,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,hb] using sum
  have total : (∑j,(w j).val)=18 :=
    ((finCongr hk.symm).sum_comp (width M P whole)).trans total_original
  obtain ⟨a,b,found⟩:=deficits w total
  have eq : W=DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.word a b:=unmarked_word W a b (funext found) (by
    intro i j
    change decide (jump M P whole _ _=2)=false
    have j1 : jump M P whole (shellIdx M P hk i) (j.cast rfl) = 1 := jumpOne _ _
    simp [show jump M P whole (shellIdx M P hk i) j = 1 from j1])
  exact ⟨a,b,eq⟩

include hb in
/-- The widths and every jump are read from the original shell. The two
deficits and their positions are consequences of the actual eighteen owners. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (m : Fin 5) (center : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=core m)
    (zero : ears D=0) (small : ∀i,width M P whole i≤2) : False := by
  obtain ⟨a,b,eq⟩:=original_word M P hk whole hb zero small
  let W:=originalWord M P hk whole
  apply at_deficits M P hk whole hb x y hm pair edge m a b
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ Finset.univ.image (rimRow W)) ∪
      Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows W i))=_
  rw [center]
  have hW : W = DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.word a b := eq
  clear eq
  generalize W = w at hW ⊢
  subst hW
  rfl

end
end DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap
