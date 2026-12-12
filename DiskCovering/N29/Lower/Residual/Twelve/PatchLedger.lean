module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchForm
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchForm

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows (Directed neighbor_dir rotate_dir)
open Bridge.Receiver.BridgeLeaf (Slot rim17)
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

private theorem prefix_hit (w : Slot→ℕ) (N v : ℕ) (small : v<cursor w N) :
    ∃ k<N,∃ j<w (k:Slot)-1,cursor w k+j=v := by
  induction N with
  | zero => simp [cursor] at small
  | succ N ih =>
    by_cases h : v<cursor w N
    · obtain ⟨k,hk,j,hj,e⟩ := ih h
      exact ⟨k,by omega,j,hj,e⟩
    · have bound : v<cursor w N+(w (N:Slot)-1) := by simpa only [cursor,Finset.sum_range_succ] using small
      exact ⟨N,by omega,v-cursor w N,by omega,by omega⟩

/-- Every selected internal patch edge has the opposite traversal on its
actual SSO neighbour. Thus it inherits the orientation of the true core. -/
theorem directed_core (K : CanonicalAnnulus Y) (T : Orientation A.labels) (dis : Disjoint Q (positiveOwners d)) (s : S)
    {g : Finset (Fin n)} (core : g∈onBlock A.labels.1 Q) (left : K.s s∈g) (right : K.s (s+1)∈g) :
    Directed T g K.action.1 (K.s s) (K.s (s+1)) := by
  have hit : s.val<cursor K.w 17 := by
    change s.val < cursor (multiplicity (relabel K.action Y.frame)) 17
    rw [K.read.count]
    exact s.isLt
  obtain ⟨m,hm,h,small,e⟩ := prefix_hit K.w 17 s.val hit
  let i : Slot := ⟨m,hm⟩
  have cm : (m:Slot)=i := Fin.ext (by simp [i,Fin.val_natCast,Nat.mod_eq_of_lt hm])
  rw [cm] at small
  have name : baseShell K i h=s := by
    dsimp only [baseShell,i];rw [e];exact Fin.ext (by simp)
  have inj := labels K
  have L := shell_directed K T i h small
  have src := rotate_dir T (inj.2.2 i _).symm (inj.2.1.ne ((by decide : ∀ j : S,j≠j+1) (baseShell K i h))) (inj.2.2 _ _) L
  have path := src.2
  change Directed T (shellFace K i h) K.action.1 (K.s (baseShell K i h+1)) (K.s (baseShell K i h)) at path
  rw [name] at path
  obtain ⟨inc,sub⟩ := Finset.mem_filter.mp core
  apply neighbor_dir T path inc _ (inj.2.1.ne ((by decide : ∀ x : S,x+1≠x) s)) right left
  intro eq
  have owner : K.o i∈positiveOwners d := (rim17 A hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (own K.action i))
  exact Finset.disjoint_left.mp dis (sub (eq ▸ (show K.o i∈shellFace K i h by simp [shellFace]))) owner

def sourceFace (t : Trip) : Finset Vertex := {t.1,t.2.1,t.2.2}
private theorem distinct_rows : ∀ p : Key,Function.Injective (fun j : Fin (extraFaces p).length => sourceFace ((extraFaces p).get j)) := by native_decide

private theorem true_rows (K : CanonicalAnnulus Y) (p : Key) (x : Fin n) (real : Retained K p x) :
    Function.Injective (fun j : Fin (extraFaces p).length => labelled K x ((extraFaces p).get j)) := by
  by_cases fan : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true
  · have apart (i : S) : x≠K.s i := fun e => real.1 fan (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have inj : Function.Injective (label K x) := by
      intro i j eq;cases i with
      | none => cases j with
                | none => rfl
                | some k => exact (apart k eq).elim
      | some i => cases j with
                  | none => exact (apart i eq.symm).elim
                  | some k => exact congrArg some ((labels K).2.1 eq)
    intro i j h;apply distinct_rows p
    apply (Finset.image_injective inj)
    simpa only [sourceFace,labelled,Finset.image_insert,Finset.image_singleton] using h
  · have sz : (extraFaces p).length=1 := by simp [extraFaces,fan]
    intro i j _;apply Fin.ext;omega

private theorem oriented_face (K : CanonicalAnnulus Y) (T : Orientation A.labels) (dis : Disjoint Q (positiveOwners d))
    (x : Fin n) (p : Key) (real : Retained K p x) (j : Fin (extraFaces p).length) :
    let t := (extraFaces p).get j
    raw T d (labelled K x t)=orient (sites K (realSite K x) t.1) (sites K (realSite K x) t.2.1)
      (sites K (realSite K x) t.2.2)/2 := by
  let t := (extraFaces p).get j
  have mem := real.2 j
  have row := (extraFaces p).get_mem j
  have inj := labels K
  by_cases flag : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true
  · simp only [extraFaces,flag,ite_true,List.mem_map] at row
    obtain ⟨s,_,eq⟩ := row
    change (deep,sh s,sh (s+1))=(extraFaces p).get j at eq
    have actual : ({x,K.s s,K.s (s+1)}:Finset (Fin n))∈onBlock A.labels.1 Q := by rw [←eq] at mem;exact mem
    have g := directed_core K T dis s actual (by simp) (by simp)
    have order : ({x,K.s s,K.s (s+1)}:Finset (Fin n))={K.s s,K.s (s+1),x} := by ext a;simp;tauto
    rw [order] at g
    have sep (k : S) : x≠K.s k := fun h => real.1 flag (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have pay := area_of_dir K T (inj.2.1.ne ((by decide : ∀ k : S,k≠k+1) s)) (sep _).symm (sep _).symm g
    rw [←order] at pay
    rw [←eq]
    change raw T d {x,K.s s,K.s (s+1)}=_
    rw [pay];dsimp [sites,deep,sh,orient,cross,vsub];ring
  · simp only [extraFaces,ite_eq_right flag,List.mem_singleton] at row
    let s := start p
    change (extraFaces p).get j = (sh s,sh (s+1),sh (s+2)) at row
    have actual : ({K.s s,K.s (s+1),K.s (s+2)}:Finset (Fin n))∈onBlock A.labels.1 Q := by rw [row] at mem;exact mem
    have g := directed_core K T dis s actual (by simp) (by simp)
    have neq := (by decide : ∀ k : S,k≠k+1 ∧ k≠k+2 ∧ k+1≠k+2) s
    rw [row]
    exact area_of_dir K T (inj.2.1.ne neq.1) (inj.2.1.ne neq.2.1) (inj.2.1.ne neq.2.2) g

theorem leftover (K : CanonicalAnnulus Y) (T : Orientation A.labels) (caps : ThreeCaps K T) (dis : Disjoint Q (positiveOwners d))
    (hc : covers n d r) (p : Key) (x : Fin n) (real : Retained K p x) :
    shellPoly K-(∑ j : Fin (extraFaces p).length,
      let t := (extraFaces p).get j
      orient (sites K (realSite K x) t.1) (sites K (realSite K x) t.2.1) (sites K (realSite K x) t.2.2)/2) ≤
      ((13:ℝ)-(extraFaces p).length)*(faceCap:ℝ)*r^2 := by
  obtain ⟨F,card,core,all,area⟩ := caps.account
  let out := fun j : Fin (extraFaces p).length => labelled K x ((extraFaces p).get j)
  let U := Finset.univ.image out
  have sub : U⊆F := by intro f hf;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf;exact core (real.2 j)
  have size : U.card=(extraFaces p).length := by
    change (Finset.univ.image out).card = _
    rw [Finset.card_image_of_injective _ (show Function.Injective out from true_rows K p x real),
      Finset.card_univ,Fintype.card_fin]
  have sumU : (∑ f∈U,raw T d f)=∑ j : Fin (extraFaces p).length,raw T d (out j) := Finset.sum_image (true_rows K p x real).injOn
  have delta := Finset.sum_sdiff (f:=raw T d) sub
  have paid := Finset.sum_le_sum (s:=F \ U) (fun f hf => raw_cap T hc (all (Finset.mem_sdiff.mp hf).1))
  have sz := Finset.card_sdiff_add_card_eq_card sub
  have szR : ((F \ U).card:ℝ)+((extraFaces p).length:ℝ)=13 := by rw [size,card] at sz;exact_mod_cast sz
  rw [Finset.sum_const,nsmul_eq_mul] at paid
  rw [sumU,←area] at delta
  simp only [out,oriented_face K T dis x p real] at delta
  nlinarith only [paid,delta,congrArg (fun y : ℝ => y*(faceCap:ℝ)*r^2) szR]

theorem residual (K : CanonicalAnnulus Y) (T : Orientation A.labels) (caps : ThreeCaps K T)
    (dis : Disjoint Q (positiveOwners d)) (hc : covers n d r) (p : Key) (x : Fin n) (real : Retained K p x)
    (z : Face→Point) (w : Fin (extraFaces p).length→Point) :
    shellPoly K-value (ext p (place K z) (realSite K x) w) (addedArea p)≤
      ((13:ℝ)-(extraFaces p).length)*(faceCap:ℝ)*r^2 := by
  let v := ext p (place K z) (realSite K x) w
  have one (j : Fin (extraFaces p).length) :
      let t := (extraFaces p).get j
      value v (triN t)=orient (sites K (realSite K x) t.1) (sites K (realSite K x) t.2.1)
        (sites K (realSite K x) t.2.2)/2 := by
    let t := (extraFaces p).get j
    have a := ext_node K p z (realSite K x) w _ (face_typed p j 0)
    have b := ext_node K p z (realSite K x) w _ (face_typed p j 1)
    have c := ext_node K p z (realSite K x) w _ (face_typed p j 2)
    change v (node t.1)=sites K (realSite K x) t.1 at a
    change v (node t.2.1)=sites K (realSite K x) t.2.1 at b
    change v (node t.2.2)=sites K (realSite K x) t.2.2 at c
    change value v (triN t)=orient (sites K (realSite K x) t.1) (sites K (realSite K x) t.2.1)
      (sites K (realSite K x) t.2.2)/2
    simp only [triN,detN,value_weight,value_append,value_one,Form.Atom.value,a,b,c]
    dsimp [orient,cross,vsub];push_cast;ring
  change shellPoly K-value v (addedArea p)≤_
  simp only [addedArea,value_all,one]
  exact leftover K T caps dis hc p x real

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
