module

public import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.N29.Lower.B17.K10.Twin.Witnesses
meta import DiskCovering.N29.Lower.B17.K10.ShellCluster
meta import DiskCovering.N29.Lower.B17.K10.Twin.Witnesses

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far outside)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (owner_at_pose perm seam_at_pose)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (columns)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed Geometry.Basic.OrthogonalPhase DiskCovering.N29.Lower.Classification.OriginalArea
open B15.Classification.FifteenOuter (row)
open scoped BigOperators Classical Fin.NatCast
abbrev S:=Fin 10
abbrev V:=Fin 12
abbrev F:=Fin 22

def inverse (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : V) := ((List.finRange 12).find? (fun j=>decide (Central.Classification.SeventeenCentral.Catalog.permute p j=i))).getD 0
def center (i : V) : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex := (32+i.val:Nat)
def switch {α} (b : Bool) (u : Trio α) : Trio α:=if b then (u.1,u.2.2,u.2.1) else u
def localCore (t : Ticket) (j : V) := switch t.reflected (lift3 (fun v=>center (inverse t.pose v)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.corner t.key j))
def localSide (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (i : S) : Trio DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex:=(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell (i.val+1),DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell i.val,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner (s.groups.getD i.val 10))
def cell (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (j : F) : Trio DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex:=
  if j.val<12 then localCore t (j.val:V) else localSide s (j.val-12:S)
def triple {α} (a : Trio α) := [a.1,a.2.1,a.2.2]
def faceTerms (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (j : F) := DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.area (triple (cell t s j))
def boundaryAt (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i:S):=if p.2.1 then DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (i+1) else DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p i
theorem finite : (∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose) i,Central.Classification.SeventeenCentral.Catalog.permute p (inverse p i)=i) ∧
    (∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose) (i:S),Central.Classification.SeventeenCentral.Catalog.permute p (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p i)) ∧
    (∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose) (i:S),if p.2.1 then
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p i=boundaryAt p i+1 else DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (i+1)=boundaryAt p i+1) ∧
    ∀ (p:Central.Classification.SeventeenCentral.Catalog.Pose),Function.Injective (boundaryAt p):=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def sso (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (j:S) : Trio (Fin n):=
  (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)),DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j),Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j)
theorem base_shell (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t:Ticket) (j:S) :
    DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act t.pose j)):=by
  exact congrArg (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C) (finite.2.1 _ _)

theorem real_sso (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (j:S) : verts (sso C t j)∈D.labels.1:=by
  have h:=seam_at_pose C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j
  simpa only [verts,sso,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.at_shell,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose,Finset.insert_comm,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex] using h

theorem true_side (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t:Ticket) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hn:n=29) (full:Q=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (j:S) :
    verts (sso C t j)=verts (side C (boundaryAt t.pose j)):=by
  have yes (p : Central.Classification.SeventeenCentral.Catalog.Pose) (k:S) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C p k∈positiveOwners d:=by
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose];exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let a:=fun j:S=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)
  have inject : Function.Injective a:=(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective.comp (by decide : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)
  have no (i : S) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i) ∉ positiveOwners d := by
    have inside : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i)) ∈
        Finset.univ.image C.labels.core := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at inside
    exact Finset.disjoint_left.mp A.nonowners inside
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have num:=(columns C.toTour.toChart full A hn short).2
  let G:=Finset.univ.image (fun k:S=>verts (side C k))
  have dis:=distinct C A
  have all:G=row D 1:=Finset.eq_of_subset_of_card_le (by
    intro f h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact dis.2.2.2 i) (by
    rw [num,Finset.card_image_of_injective _ dis.2.1];decide)
  have mem : verts (sso C t j)∈row D 1:=by
    apply Finset.mem_filter.mpr
    refine ⟨real_sso _ _ _,?_⟩
    have e:verts (sso C t j)∩positiveOwners d={Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j}:=by
      ext i;simp only [verts,sso,base_shell,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,m⟩ <;> first | exact (no _ m).elim | rfl
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),yes _ _⟩
    rw [e];simp
  obtain ⟨k,_,same⟩:=Finset.mem_image.mp (all.symm ▸ mem)
  have pairEq:=congrArg (fun f:Finset (Fin n)=>f.filter (·∉positiveOwners d)) same
  change (verts (side C k)).filter _=(verts (sso C t j)).filter _ at pairEq
  have cleaned : ({k,k+1}:Finset S).image a=({DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act t.pose j,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act t.pose (j+1)}:Finset S).image a:=by
    simpa only [a, side, sso, base_shell, verts, Finset.filter_insert, Finset.filter_singleton,
      not_not.mpr (yes _ _), no, not_false_eq_true, ite_true, ite_false,
      Finset.insert_empty, Finset.image_insert, Finset.image_singleton, Finset.insert_comm] using pairEq
  have eq:=Finset.image_injective inject cleaned
  have targets : ∀ (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i:S),({DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (i+1)}:Finset S)={boundaryAt p i,boundaryAt p i+1}:=by native_decide
  rw [targets] at eq
  have id: k=boundaryAt t.pose j:=(by decide : Function.Injective (fun x:S=>({x,x+1}:Finset S))) eq
  exact id ▸ same.symm

structure Oriented (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (T : DiskCovering.N29.Lower.Classification.Orientation D.labels) (b : Bool) : Prop where
  core : ∀ (f:V), value (coord b d) (switch t.reflected (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f))=area T d (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f))
  outside : ∀ j,value (coord b d) (sso C t j)=area T d (verts (sso C t j))

def swapFront {α} (b : Bool) (u : Trio α):Trio α:=if b then (u.2.1,u.1,u.2.2) else u

theorem side_order (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hn:n=29) (full:Q=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (j:S) :
    sso C t j=swapFront t.reflected (side C (boundaryAt t.pose j)):=by
  have eq:=true_side C t A M hn full coarse cap j
  have ow : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j∈positiveOwners d:=by
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose];exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have present : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j∈verts (sso C t j):=by simp [verts,sso]
  rw [eq] at present
  have far (i:Fin 12) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C i∉positiveOwners d:=by
    have h : C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose i) ∈ Finset.univ.image C.labels.core :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at h
    exact Finset.disjoint_left.mp A.nonowners h
  have provider : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t) j=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (boundaryAt t.pose j):=by
    simp only [verts,side,Finset.mem_insert,Finset.mem_singleton] at present
    rcases present with h|h|h
    · exact (far _ (h ▸ ow)).elim
    · exact (far _ (h ▸ ow)).elim
    · exact h
  have law:=finite.2.2.1 t.pose j
  have flag : t.pose.2.1=t.reflected:=rfl
  cases dir:t.reflected
  · simp only [flag,dir,Bool.false_eq_true,ite_false] at law
    have base : boundaryAt t.pose j = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act t.pose j := by
      simp only [boundaryAt,flag,dir,Bool.false_eq_true,ite_false]
    simp only [swapFront,Bool.false_eq_true,ite_false,sso,side,provider,base_shell,law,←base]
  · simp only [flag,dir,ite_true] at law
    have base : boundaryAt t.pose j = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act t.pose (j+1) := by
      simp only [boundaryAt,flag,dir,ite_true]
    simp only [swapFront,ite_true,sso,side,provider,base_shell,law,←base]

theorem flip_values (t : Trio (Fin n)) (b a : Bool) :
    value (coord (b.xor a) d) (switch a t)=directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p d) t) ∧
    value (coord (b.xor a) d) (swapFront a t)=directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p d) t):=by
  cases a <;> cases b <;> constructor <;>
    dsimp [coord,reflected,reflect,switch,swapFront,directed,value,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled,orient,cross,vsub,vsmul,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] <;> ring

theorem orientation (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hn:n=29) (full:Q=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels) :
    ∃ b : Bool,Oriented C t T b:=by
  obtain ⟨b,H⟩:=orient_all C A T
  refine ⟨b.xor t.reflected,fun f=>(flip_values _ _ _).1.trans (H.core f),?_⟩
  intro j
  rw [true_side C t A M hn full coarse cap j,side_order C t A M hn full coarse cap j]
  exact (flip_values _ _ _).2.trans (H.outside _)

theorem area_cap (_C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (T:DiskCovering.N29.Lower.Classification.Orientation D.labels) {f : Finset (Fin n)} (h:f∈D.labels.1) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f≤(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi:ℝ):=by
  have paid:=DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering h
  have scale : area T d f=(B18.Classification.Eighteen.Chord.q:ℝ)^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f:=by
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left h,dite_eq_left h]
    have scaleEq : (B18.Classification.Eighteen.Chord.q : ℝ) = (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) := by
      norm_num [B18.Classification.Eighteen.Chord.q, DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    rw [scaleEq]
    simp only [tripleArea,DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
    change _^2*_/2=_^2*(_/2);ring
  have base:=mul_le_mul_of_nonneg_left paid (sq_nonneg (B18.Classification.Eighteen.Chord.q:ℝ))
  have strong:=pow_le_pow_left₀ M.covering.1 cap 2
  rw [scale]
  apply base.trans
  have all:=mul_le_mul_of_nonneg_left strong (by norm_num [faceCap,B18.Classification.Eighteen.Chord.q] : 0≤(B18.Classification.Eighteen.Chord.q:ℝ)^2*(faceCap:ℝ))
  simpa only [←mul_assoc] using all.trans (by norm_num [faceCap,B18.Classification.Eighteen.Chord.q,Root.cap,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceHi])

theorem angle_sum (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hn:n=29) (full:Q=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:DiskCovering.N29.Lower.Classification.Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (ec:(origins D hb).card=2) :
    (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget:ℝ)<(∑ f,area T d (verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f)))+(∑ j,area T d (verts (sso C t j))):=by
  simp_rw [true_side C t A M hn full coarse cap]
  let e:=Equiv.ofBijective (boundaryAt t.pose) ⟨finite.2.2.2 _,Finite.surjective_of_injective (finite.2.2.2 _)⟩
  have perm:=e.sum_comp (fun j=>area T d (verts (side C j)))
  change (∑ j,area T d (verts (side C (boundaryAt t.pose j))))=∑ j,area T d (verts (side C j)) at perm
  rw [perm,cover_all C M A hn coarse cap T]
  have budget : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget : ℝ) = 22 * (12990381056 / 10000000000) - 33 / 40 := by
    norm_num [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.budget, DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.faceLo, DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.loss]
  rw [budget]
  exact DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.TwinBudget.lower_area D M A C.patch hb hn coarse cap T pos ec

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
