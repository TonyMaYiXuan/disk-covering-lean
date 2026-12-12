module

public import DiskCovering.N29.Lower.B16.K10.Shapes
meta import DiskCovering.N29.Lower.B16.K10.Shapes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Geometry.Circle (mirror)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel integral edgeValue cancel_sum)
open Residual.Twelve.Receiver.BridgeLeaf
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
def value {n : Nat} (p : Fin n → Point) (t : Triangle n) := Geometry.Rod.orient (p t.1) (p t.2.1) (p t.2.2)/2
def loopValue {n : Nat} (p : Fin n → Point) (xs : List (Fin n)) := integral p (edgesOf xs)

theorem chain_sum {n : Nat} {p : Fin n→Point} {ts : List (Triangle n)} {xs : List (Fin n)} (cl : balance ts xs) :
    (ts.map (value p)).sum=loopValue p xs := by
  have inside : integral p (ts.flatMap boundary) = (ts.map (value p)).sum := by
    clear cl
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons,integral,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih];simp [boundary,edgeValue,value,Geometry.Rod.orient,cross,vsub]; ring
  have rev (ds : List (Edge n)) : integral p (ds.map Prod.swap) = -integral p ds := by
    induction ds with
    | nil => simp [integral]
    | cons e ds ih =>
      change edgeValue p e.swap + integral p (ds.map Prod.swap) = -(edgeValue p e + integral p ds)
      rw [ih];dsimp [edgeValue,cross];ring
  have c := cancel_sum p (ts.flatMap boundary ++ (edgesOf xs).map Prod.swap) []
  unfold balance at cl
  rw [cl] at c
  have add (a b : List (Edge n)) : integral p (a++b)=integral p a+integral p b := by simp [integral]
  rw [add,rev,inside] at c
  change 0=(_ + -_)+0 at c
  dsimp only [loopValue]
  linarith

theorem square_bound (a b c d : Point) (r : ℝ)
    (ab : sqDist a b≤(2*r)^2) (bc : sqDist b c≤(2*r)^2)
    (cd : sqDist c d≤(2*r)^2) (da : sqDist d a≤(2*r)^2) :
    |(cross a b+cross b c+cross c d+cross d a)/2|≤4*r^2 := by
  obtain ⟨ax,ay⟩:=a;obtain ⟨bx,by'⟩:=b;obtain ⟨cx,cy⟩:=c;obtain ⟨dx,dy⟩:=d
  dsimp [sqDist,cross] at *
  rw [abs_le]
  constructor <;> nlinarith only [ab,bc,cd,da,
    sq_nonneg (ax-cx+(by'-dy)),sq_nonneg (ay-cy-(bx-dx)),
    sq_nonneg (ax-cx-(by'-dy)),sq_nonneg (ay-cy+(bx-dx)),
    sq_nonneg (ax+cx-bx-dx),sq_nonneg (ay+cy-by'-dy)]

private theorem list_rim : edgesOf ((List.finRange 10).map shell13)=rim shell13 false := by native_decide
theorem rim_value (p : Site13→Point) : loopValue p ((List.finRange 10).map shell13) = poly (p ∘ shell13) := by
  rw [loopValue,list_rim,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary_value]
  simp [B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon,poly,Finset.sum_div]

private theorem signed_spin (u : Shell→Point) (a : Shell) (rev : Bool) :
    poly (fun j=>u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a rev j))=(if rev then -poly u else poly u) := by
  cases rev with
  | false =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a false
    have step (j : Shell) : e (j+1)=e j+1 := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,add_assoc]
    change (∑ j,cross (u (e j)) (u (e (j+1)))/2)=_
    simp_rw [step]
    exact e.sum_comp (fun j=>cross (u j) (u (j+1))/2)
  | true =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (a-1) true
    have aa (j : Shell) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true j=e j+1 := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin];abel
    have bb (j : Shell) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (j+1)=e j := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin];abel
    have swap (j : Shell) : cross (u (e j+1)) (u (e j))/2 = -(cross (u (e j)) (u (e j+1))/2) := by
      dsimp [cross];ring
    change (∑ j,cross (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true j)) (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (j+1)))/2)=_
    have reverseSum :
        (∑ j, cross (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true j)) (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (j+1)))/2) =
          ∑ j, -(cross (u (e j)) (u (e j+1))/2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [bb,aa]
      exact swap j
    rw [reverseSum]
    rw [Finset.sum_neg_distrib,e.sum_comp (fun j=>cross (u j) (u (j+1))/2)]
    rfl

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} {f : Bool} {a : Shell}
structure MeshView (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl)
    (Z : Frame W.drawing row x f a) (T : Orientation D.labels) where
  code : List Nat
  spec : atShape L.index=some code ∧ shapeOK L.index code=true
  start : Shell
  backward : Bool
  actual : ∀ j : Shell, L.label (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin start backward j))=v (W.perm (pose x f a j))
  total : let p := fun j : Site13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label j))
    ((mesh code).map (fun t=>if backward then -value p t else value p t)).sum=poly (Z.z∘shell)
  signed : ∀ t∈mesh code, let p := fun j : Site13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label j))
    (if backward then -value p t else value p t)=DiskCovering.N29.Lower.Classification.OriginalArea.raw T d ((nodes t).map L.label)

private theorem align : ∀ (xf rf hf : Bool) (start a ha : Shell),∃ s b,∀ j : Shell,
    (if hf then ha-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j-ha) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell rf a (if xf then start-j else start+j) := by native_decide

theorem observed_mesh (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (Z : Frame W.drawing row x f a)
    (T : Orientation D.labels) (pos : ∀ u,0<tripleArea d (T.val u)) (identity : DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (positive : 0≤poly (Z.z∘shell)) : Nonempty (MeshView W L Z T) := by
  obtain ⟨c,read,valid⟩:=observed L.index
  have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  obtain ⟨len,setEq,card,distinct,bal⟩ := ok
  obtain ⟨s,b,whereAt⟩:=align x.flip f (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.reverse L.pose) x.start a (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.start L.pose)
  have positions (j : Shell) : L.label (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j))=v (W.perm (pose x f a j)) := by
    have h := L.shell (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)
    have eq : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellMove L.pose (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)=pose x f a j := by
      simpa [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellMove,pose,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position,Fin.val_natCast,Nat.mod_eq_of_lt j.isLt] using whereAt j
    change L.label (shell13 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)) =
      v (W.perm (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellMove L.pose (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j))) at h
    rw [eq] at h
    exact h
  let p := fun j : Site13=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L.label j))
  let src := mesh c
  let sig := fun t : Tri13=>if b then -value p t else value p t
  let amount := fun t : Tri13=>DiskCovering.N29.Lower.Classification.OriginalArea.raw T d ((nodes t).map L.label)
  have bound (t : Tri13) (m : t∈src) : sig t≤amount t := by
    have site : nodes t∈DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source L.index := setEq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,m,rfl⟩)
    have placed:=Finset.mem_image_of_mem (fun F : Finset Site13=>F.map L.label) site
    rw [L.faces] at placed
    have source : ({L.label t.1,L.label t.2.1,L.label t.2.2}:Finset (Fin n))∈D.labels.1 := by
      simpa [nodes] using (Finset.mem_filter.mp placed).1
    have mirror : |value p t| = |Geometry.Rod.orient (d (L.label t.1)) (d (L.label t.2.1)) (d (L.label t.2.2))|/2 := by
      cases hi : flip x f with
      | false => simp [value,p,hi,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,abs_div]
      | true =>
        have e : value p t = -(Geometry.Rod.orient (d (L.label t.1)) (d (L.label t.2.1)) (d (L.label t.2.2))/2) := by
          simp [value,p,hi,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub]
          ring
        rw [e,abs_neg,abs_div];norm_num
    have price : amount t=|value p t| := by
      simpa only [amount,nodes,Finset.map_insert,Finset.map_singleton,mirror] using DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos source
    rw [price];cases b <;> simp [sig,neg_le_abs,le_abs_self]
  have actual : Z.z∘shell = fun j=> (p∘shell13) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j) := by
    funext j;simp [Function.comp_apply,p,Z.shellAt,W.inner,positions]
  have signedTotal : (src.map sig).sum=poly (Z.z∘shell) := by
    have f0 := chain_sum (p:=p) bal
    rw [rim_value] at f0
    rw [actual,signed_spin]
    cases b with
    | false => simpa [sig,src] using f0
    | true =>
      have minus (l : List Tri13) : (l.map (fun t=> -value p t)).sum= -(l.map (value p)).sum := by
        induction l with
        | nil => simp
        | cons t l ih => simp [ih,add_comm]
      simpa [sig,minus,src] using congrArg Neg.neg f0
  have known : (src.map amount).sum=|poly (d∘v)| := by
    rw [physical_area T pos identity,←L.faces,←setEq,Finset.sum_image (Finset.map_injective L.label).injOn]
    change _=∑ u∈(src.map nodes).toFinset,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (u.map L.label)
    rw [List.sum_toFinset _ distinct]
    simp [amount,src,List.map_map,Function.comp_def]
  have equal : (src.map sig).sum=(src.map amount).sum := by
    rw [known,signedTotal,←frame_area W Z,abs_of_nonneg positive]
  have individual {l : List Tri13} (le : ∀ t∈l,sig t≤amount t) (eq : (l.map sig).sum=(l.map amount).sum) :
      ∀ t∈l,sig t=amount t := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have head := le t (by simp)
      have tail := fun a ha =>le a (List.mem_cons_of_mem t ha)
      have add {q : List Tri13} (h : ∀ a∈q,sig a≤amount a) :
          (q.map sig).sum≤(q.map amount).sum := by
        induction q with
        | nil => simp
        | cons a q ih' =>
          simpa only [List.map_cons,List.sum_cons] using add_le_add (h a (by simp)) (ih' (fun x hx =>h x (List.mem_cons_of_mem _ hx)))
      simp only [List.map_cons,List.sum_cons] at eq
      have eh : sig t=amount t := by linarith only [head,add tail,eq]
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact eh
      · exact ih tail (by linarith only [eq,eh]) _ m
  exact ⟨⟨c,⟨read,valid⟩,s,b,positions,signedTotal,individual bound equal⟩⟩

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
