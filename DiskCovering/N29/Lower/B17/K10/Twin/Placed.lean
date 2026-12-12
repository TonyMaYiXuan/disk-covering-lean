module

public import DiskCovering.N29.Lower.B17.K10.Twin.Owners
public import DiskCovering.N29.Lower.B17.K10.Twin.BudgetFive
meta import DiskCovering.N29.Lower.B17.K10.Twin.Owners
meta import DiskCovering.N29.Lower.B17.K10.Twin.BudgetFive

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (ratio scaled_injective testR)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (center_at_pose indexAt ordered outer owner_at_pose seam_at_pose)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high raw)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical Fin.NatCast
abbrev H:=Fin 10
def representative (r : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (i : Nat) := ((List.finRange 10).find? (fun j=>decide (r.groups.getD j.val 10=i))).getD 0
def project (i : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex) : Fin 12:=((i.val-32:Nat):Fin 12)
def projected (f : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Face) : Finset (Fin 12):=f.toFinset.image project

def facesOn (t : Ticket) : Bool:=
  let s:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row := { (default : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) with left:=t.left, right:=t.right }
  (s.center++s.ears).all fun f=>decide ((projected f).map (Central.Classification.SeventeenCentral.Catalog.embedding t.pose)∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model t.key ∧
    ∀ i∈f,32≤ i.val)
def groupsOn (r : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) : Bool:=
  decide (∀ i : H,r.groups.getD i.val 10<10 ∧
    r.groups.getD (representative r (r.groups.getD i.val 10)).val 10=r.groups.getD i.val 10)
theorem supported : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank.all facesOn=true ∧ DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank.all groupsOn=true:=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose t.pose
def point (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) (v : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex) : Fin n:=
  if v.val<32 then Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t) (representative s (v.val-22)) else sites C t (project v)

theorem at_shell (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (j : H) :
    sites C t (Fin.castAdd 2 j)=indexAt C (pose C t) (Central.Classification.SeventeenCentral.Annular.sh j):=by
  rw [Central.Classification.SeventeenCentral.Annular.sh,center_at_pose]
  exact congrArg C.labels.core (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.composition.1 _ _ _).symm

theorem owner_eq (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i j : H) :
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C p i=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C p j ↔ ownerKey C p i=ownerKey C p j:=by
  let f:Slot→Fin n:=fun a=>indexAt C p (Central.Classification.SeventeenCentral.Annular.o a)
  have inj : Function.Injective f:=(indexAt C p).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.o)
  change f (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p i)=f (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p j) ↔ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p i).val=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p j).val
  rw [inj.eq_iff,Fin.val_inj]

def coord (b : Bool) (d : Fin n→Point) (i : Fin n) := reflected b (scaled d i)

structure Chart (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (x y : Fin n) (b : Bool) (s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) : Prop where
  active : s∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank
  same_left : s.left=t.left
  same_right : s.right=t.right
  ratio : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 s.code).contains (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ratio (coord b d x) (vsub (coord b d y) (coord b d x)))
  gains : ∀ ray∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank,ray.bounds.contains (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ratio (coord b d x) (vsub (coord b d y) (coord b d x))) →
    length (vsub (coord b d y) (coord b d x))≤(ray.upper:ℝ)
  owners : ∀ i j : H,s.groups.getD i.val 10=s.groups.getD j.val 10 →
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t) i=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t) j
  copies : ∀ i : H,(((Finset.univ : Finset H).filter (fun j=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t) i=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C (pose C t) j)).image (fun t=>s.groups.getD t.val 10)).card≤s.copies

theorem select (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (t : Ticket) (used : t∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank) {x y : Fin n} (real : Drawn C t x y)
    (chord : (9/10:ℝ)<length (vsub (scaled d y) (scaled d x))) (distinct : x≠y) (flip : Bool)
    (two : ∀ w : Point,length w≤(testR:ℝ) → sqDist w (scaled d x)<1 ∨ sqDist w (scaled d y)<1) :
    ∃ s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row,Chart C t x y flip s:=by
  obtain ⟨b,mem,alignment,ownership⟩:=select_plan t used C (pose C t) M A hn full coarse cap
  let X:=coord flip d x
  let Y:=coord flip d y
  have order : length X≤length Y:=by simpa [X,Y,coord,reflected_length] using real.ordered
  have short : length X<43/50:=by simpa [X,coord,reflected_length] using real.short
  have long : (9/10:ℝ)<length (vsub Y X):=by simpa [X,Y,coord,reflected_length_sub] using chord
  have inside:=ratio_base order short long
  have costs (ray) (hit : ray∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank) (box : ray.bounds.contains (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ratio X (vsub Y X))) :
      length (vsub Y X)≤(ray.upper:ℝ):=by
    have ne : X≠Y:=by
      intro eq;have h:=(scaled_injective M).ne distinct
      cases flip <;> simp [X,Y,coord,reflected,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.injective.eq_iff] at eq <;> exact h eq
    have leg : length (vsub Y X)≤2:=by simpa [X,Y,coord,reflected_length_sub] using real.leg
    have actual (w : Point) (h : length w≤(testR:ℝ)) : sqDist w X<1 ∨ sqDist w Y<1:=by
      have given:=two (reflected flip w) (by simpa only [reflected_length] using h)
      cases flip <;> simpa [X,Y,coord,reflected,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.distance] using given
    exact DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.cap ray (List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.verified.2.1 ray hit) ne leg actual box
  have fees (ray) (hit : ray∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank) (box : ray.bounds.contains (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ratio X (vsub Y X))) : ¬ray.upper<9/10:=by
    intro cheap
    have low:(ray.upper:ℝ)<9/10:=by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr cheap
    exact not_lt_of_ge (costs ray hit box) (lt_trans low long)
  obtain ⟨s,stored,aligned,within⟩:=chosen b 9 1 DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.base _ inside fees (List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection.checked b mem)
  obtain ⟨_,left,right⟩:=of_decide_eq_true alignment
  obtain ⟨_,a,c,_,copies,groups⟩:=of_decide_eq_true aligned
  obtain ⟨same,bound⟩:=compatible ownership
  refine ⟨s,stored,a.trans left,c.trans right,within,costs,?_,?_⟩
  · intro i j sameGroup;exact (owner_eq _ _ _ _).mpr (same i j (groups ▸ sameGroup))
  · intro i;simpa only [groups,copies,owner_eq] using bound i

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model in
theorem real_faces (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Ticket) (mem : t∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank)
    {x y} (original : Drawn C t x y) {b : Bool} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row} (G : Chart C t x y b s) :
    ∀ f∈s.faces,f.toFinset.image (point C t s)∈D.labels.1:=by
  have data:=List.all_eq_true.mp supported.1 t mem
  have groups:=of_decide_eq_true (List.all_eq_true.mp supported.2 s G.active)
  let q:=pose C t
  have physical (f : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Face) (hit:f∈s.center++s.ears) : f.toFinset.image (point C t s)∈D.labels.1:=by
    let base:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row := { (default : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) with left:=t.left, right:=t.right }
    have baseMem : f∈base.center++base.ears:=by
      simpa only [Form.Row.center,Form.Row.ears,Form.Row.rim,Form.Row.leftPath,Form.Row.rightPath,base,G.same_left,G.same_right] using hit
    obtain ⟨on,high⟩:=of_decide_eq_true (List.all_eq_true.mp data f baseMem)
    rw [original.key] at on
    have seen:=Finset.mem_image_of_mem (fun f : Finset (Fin 12)=>f.map (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose)) on
    have transport : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key).image (fun f => f.map (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose)) =
        onBlock D.labels.1 Q := by
      simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model, Central.Classification.SeventeenCentral.Network.wordAt] using Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees
    rw [transport] at seen
    have eq : f.toFinset.image (point C t s)=((projected f).map (Central.Classification.SeventeenCentral.Catalog.embedding t.pose)).map (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose):=by
      simp only [projected,Finset.map_eq_image,Finset.image_image]
      apply Finset.image_congr
      intro i hi
      simp only [point,ite_eq_right (Nat.not_lt.mpr (high i (List.mem_toFinset.mp hi))),sites,Function.comp_apply,Function.Embedding.trans_apply]
    exact eq.symm ▸ (Finset.mem_filter.mp seen).1
  have sso (j : Nat) (h:j<10) : ([DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell (j+1),DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell j,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner (s.groups.getD j 0)] : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Face).toFinset.image (point C t s)∈D.labels.1:=by
    let a:H:=⟨j,h⟩
    have correct:=groups a
    have raw:s.groups.getD j 0=s.groups.getD j 10:=by
      by_cases valid:j<s.groups.size
      · simp [Array.getD,valid]
      · simp [Array.getD,valid,a] at correct
    have shellId (u : Nat) : point C t s (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell u)=indexAt C q (Central.Classification.SeventeenCentral.Annular.sh (u:H)):=by
      have vertexVal : (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell u).val=32+u%10:=by dsimp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell];have k:=Nat.mod_lt u (by decide : 0<10);omega
      change (if _ then _ else _)=_
      rw [ite_eq_right (by omega)]
      convert at_shell C t (u:H) using 2
      apply Fin.ext
      change (((DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell u).val - 32) % 12) = u % 10
      rw [vertexVal, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt ((Nat.mod_lt u (by decide : 0 < 10)).trans (by decide : 10 < 12))]
    have ownerId : point C t s (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner (s.groups.getD j 0))=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C q a:=by
      rw [raw]
      have small:s.groups.getD j 10<10:=correct.1
      have val:(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner (s.groups.getD j 10)).val=22+s.groups.getD j 10:=by dsimp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner];omega
      unfold point
      rw [ite_eq_left (by omega),val,show 22+s.groups.getD j 10-22=s.groups.getD j 10 by omega]
      exact G.owners _ _ correct.2
    have fact:=seam_at_pose C q a
    have actual : ({indexAt C q (Central.Classification.SeventeenCentral.Annular.sh a),indexAt C q (Central.Classification.SeventeenCentral.Annular.sh (a+1)),Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C q a}:Finset (Fin n))∈D.labels.1:=by
      simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,owner_at_pose] using fact
    have slot : (j : H) = a := Fin.ext (Nat.mod_eq_of_lt h)
    have next : ((j + 1 : Nat) : H) = a + 1 := Fin.ext rfl
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.image_insert, Finset.image_singleton, shellId, ownerId, slot, next]
    rw [Finset.insert_comm]
    exact actual
  intro f hit
  change f∈s.center++s.outer++s.ears at hit
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with center | outer
    · exact physical f (List.mem_append_left _ center)
    · obtain ⟨j, inRange, rfl⟩ := List.mem_map.mp outer
      exact sso j (List.mem_range.mp inRange)
  · exact physical f (List.mem_append_right _ h)

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
