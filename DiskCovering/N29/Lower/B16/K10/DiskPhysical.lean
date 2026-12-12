module

public import DiskCovering.N29.Lower.B16.K10.DiskSearchCuts
public import DiskCovering.N29.Lower.B16.K11.Names
public import DiskCovering.N29.Lower.B16.K10.DiskModel
public import DiskCovering.N29.Lower.B16.RingLongChord
public import DiskCovering.N29.Lower.B16.K10.AreaCharts
public import DiskCovering.N29.Lower.B16.NetFloor
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes
meta import DiskCovering.N29.Lower.B16.K10.DiskSearchCuts
meta import DiskCovering.N29.Lower.B16.K11.Names
meta import DiskCovering.N29.Lower.B16.K10.DiskModel
meta import DiskCovering.N29.Lower.B16.RingLongChord
meta import DiskCovering.N29.Lower.B16.K10.AreaCharts

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open Geometry.Basic (length)

private theorem firstBranches_count : (branches (∅ : Complex)).length = 7 := by native_decide

abbrev rootCase (i : Fin 7) : Bool := selectedBranch ∅ 13 i.val

theorem whole_of_rootCases (proved : ∀ i : Fin 7, rootCase i = true) :
    search ∅ (13+1) = true :=
  search_of_selected (s := ∅) (k := 13) fun i bound =>
    proved ⟨i, bound.trans_le firstBranches_count.le⟩

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split two)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

private theorem sub_image {m n : ℕ} (e : Fin m↪Fin n) (a b : Finset (Fin m)) : a.map e⊆b.map e ↔ a⊆b := by
  constructor
  · intro h i m;exact Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨i,m,rfl⟩)) |>.elim (fun j ⟨m,h⟩=>e.injective h ▸ m)
  · intro h j m;obtain ⟨i,a,rfl⟩:=Finset.mem_map.mp m;exact Finset.mem_map.mpr ⟨_,h a,rfl⟩
private theorem injective_map {m n : ℕ} (e : Fin m↪Fin n) : Function.Injective (fun t : Finset (Fin m)=>t.map e) := by
  intro a b h
  exact Finset.Subset.antisymm ((sub_image e a b).mp h.le) ((sub_image e b a).mp h.ge)

theorem edge_count (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (e : Face) :
    atEdge L.faces e=((onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f)).card := by
  have matching : (L.faces.filter (fun f=>e⊆f)).image (fun f=>f.map L.core)=
      (onBlock D.labels.1 Q).filter (fun f=>e.map L.core⊆f) := by
    rw [←L.real.1]
    ext f
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨inF,sub⟩,rfl⟩;exact ⟨⟨a,inF,rfl⟩,(sub_image L.core _ _).mpr sub⟩
    · rintro ⟨⟨a,inF,rfl⟩,sub⟩;exact ⟨a,⟨inF,(sub_image L.core _ _).mp sub⟩,rfl⟩
  simpa only [atEdge,Finset.card_image_of_injective _ (injective_map L.core)] using congrArg Finset.card matching

theorem rim_image (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) :
    Catalog.boundary.image (fun e=>e.map L.core)=cyclicEdges P.vertices := by
  have small (i : Fin P.size) : L.core (shellSite (finCongr sz i))=P.vertices i := L.shell_at i
  have rotate {m : ℕ} (s : m=10) (i : Fin m) : finCongr s (finRotate m i)=finRotate 10 (finCongr s i) := by subst m;rfl
  rw [Catalog.boundary,Finset.image_image]
  ext f;simp only [cyclicEdges,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩;let j:=finCongr sz.symm i;refine ⟨j,?_⟩
    have id : finCongr sz j=i := by simp [j]
    change {P.vertices j,P.vertices (finRotate P.size j)}=
      ({shellSite i,shellSite (finRotate 10 i)}:Face).map L.core
    rw [Finset.map_insert,Finset.map_singleton,←id,←rotate,small,small]
  · rintro ⟨j,rfl⟩;refine ⟨finCongr sz j,?_⟩
    change ({shellSite (finCongr sz j),shellSite (finRotate 10 (finCongr sz j))}:Face).map L.core=
      {P.vertices j,P.vertices (finRotate P.size j)}
    rw [Finset.map_insert,Finset.map_singleton,←rotate,small,small]

theorem rim_iff (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) (e : Face) :
    e.map L.core∈cyclicEdges P.vertices ↔ e∈Catalog.boundary := by
  rw [←rim_image L sz]
  constructor
  · intro m;obtain ⟨a,h,eq⟩:=Finset.mem_image.mp m
    exact (injective_map L.core eq) ▸ h
  · exact Finset.mem_image_of_mem _

theorem original_incidence (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) {e : Face} (m : e∈L.edges) :
    atEdge L.faces e=quota e := by
  have src := L.real.2 ▸ Finset.mem_image_of_mem (fun f : Face=>f.map L.core) m
  rw [edge_count,P.incidence _ src,quota]
  simp only [rim_iff L sz e]

theorem true_skeleton (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) : Catalog.skeleton L.faces=L.edges := by
  ext e
  constructor
  · intro h;obtain ⟨f,m,sub⟩:=Finset.mem_biUnion.mp h
    obtain ⟨s,two⟩:=Finset.mem_powersetCard.mp sub
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨f.map L.core,(Finset.mem_filter.mp m).2,?_⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨(sub_image L.core e f).mpr s,by simpa using two⟩
  · intro m
    have cnt:=original_incidence L sz m
    have pos : 0<atEdge L.faces e := by rw [cnt,quota];split <;> decide
    obtain ⟨f,h⟩:=Finset.card_pos.mp pos
    obtain ⟨src,sub⟩:=Finset.mem_filter.mp h
    have raw:=(Finset.mem_filter.mp m).2
    obtain ⟨z,_,b⟩:=Finset.mem_biUnion.mp raw
    have two := (Finset.mem_powersetCard.mp b).2
    exact Finset.mem_biUnion.mpr ⟨f,src,Finset.mem_powersetCard.mpr ⟨sub,by simpa using two⟩⟩

theorem rim_present (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) : Catalog.boundary⊆L.edges := by
  intro e m
  have raw:=(rim_iff L sz e).mpr m
  obtain ⟨j,_,bound⟩:=Finset.mem_image.mp raw
  have diff : P.vertices j≠P.vertices (finRotate P.size j) := by
    apply P.vertices.injective.ne
    have z {b : ℕ} (s : b=10) (i : Fin b) : i≠finRotate b i := by subst b;fin_cases i <;> decide
    exact z sz j
  have source:=adjacent_of_face (P.outside j) diff (by simp) (by simp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←bound];exact mem_neighbors.mp source⟩

theorem counts (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) (sz : P.size=10) (q : Q.card=13) :
    L.faces.card=14 ∧ L.edges.card=26 := by
  obtain ⟨f,e⟩:=L.real
  have a:=congrArg Finset.card f
  have b:=congrArg Finset.card e
  rw [Finset.card_image_of_injective _ (Finset.map_injective L.core)] at a b
  have ff:=P.face_count
  have ee:=P.edge_count
  omega

theorem actual_flag (L : K11.Classification.SixteenRingCore.Eleven.Labels D Q P) : Flag L.faces L.edges := by
  intro i j k a b c
  have link {i j : Site} (e : ({i,j}:Face)∈L.edges) : L.core j∈neighbors D.labels.1 (L.core i) :=
    mem_neighbors.mpr (by simpa using (Finset.mem_filter.mp e).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using original_three D (link a) (link b) (link c)⟩

variable {k:ℕ} [NeZero k] {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
def Observed (D:PhysicalDiagram d mark r) (Q:Finset (Fin n)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10):Prop :=
  ∃ (U:ShellPatch (positiveOwners d) Q D.labels.1) (L:K11.Classification.SixteenRingCore.Eleven.Labels D Q U),
    U.size=10 ∧ (∀ j,L.core (shellSite j)=v (W.perm ((finCongr hk).symm j))) ∧ required L.faces

theorem physical (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (q:Q.card=13)
    (A:Autonomous d mark r D.labels Q) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (R:Full D Q v o)
    (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10) (short:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.LongChord.Local D W hk)
    (maxDepth:∀ z∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 z).card≤9):Observed D Q W hk:=by
  obtain ⟨U,h,pin⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.measured_patch P ten A R W hk
  obtain ⟨L⟩:=K11.Classification.SixteenRingCore.Eleven.labels D U q
  have shell (j:Fin 10) : L.core (shellSite j)=v (W.perm ((finCongr hk).symm j)) :=
    (L.shell_at (finCongr h.symm j)).trans (pin j)
  have absence : ∀ i j : Site,i≠j→admissiblePair i j=false →
      ∃ x:Fin 10,∃ t:Fin 10,4≤t.val ∧ t.val≤6 ∧ i=shellSite x ∧ j=shellSite (slot x t.val) := by native_decide
  have pairs (i j:Site) (different:i≠j) (edge:L.core j∈neighbors D.labels.1 (L.core i)) :
      admissiblePair i j=true := by
    cases ok:admissiblePair i j with
    | true => rfl
    | false =>
      obtain ⟨x,t,lo,hi,rfl,rfl⟩:=absence i j different ok
      rw [shell,shell] at edge
      exact (short x t.val lo hi edge).elim
  have admiss : L.faces⊆admissible := by
    intro f actual
    have src:=(Finset.mem_filter.mp actual).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [all_triples]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using (D.incidences.faces (f.map L.core) src).1⟩
    · intro i mi j mj ne
      exact pairs i j ne (adjacent_of_face src (L.core.injective.ne ne)
        (Finset.mem_map.mpr ⟨i,mi,rfl⟩) (Finset.mem_map.mpr ⟨j,mj,rfl⟩))
  have degree (i:Site) (hi:10≤ i.val) : 4≤atVertex L.faces i ∧ atVertex L.faces i≤9:=by
    have deep:=L.rest_at i (by omega)
    have real:=B.star _ deep
    have eq : atVertex L.faces i=((onBlock D.labels.1 Q).filter (fun f=>L.core i∈f)).card := by
      simpa [atVertex,atEdge] using edge_count L ({i}:Face)
    rw [eq,real.2.1]
    exact ⟨real.1,maxDepth _ deep⟩
  obtain ⟨number,edges⟩:=counts L h q
  refine ⟨U,L,h,shell,?_⟩
  rw [required,true_skeleton L h]
  exact ⟨number,admiss,edges,rim_present L h,fun _ hit=>original_incidence L h hit,actual_flag L,degree⟩
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (apex_at_address)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PairLabels PhysicalDiagram Rim cycleNext onBlock positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Circle (mirror)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient dist_orient)
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
theorem abs_spin (u : Shell→Point) (a : Shell) (b : Bool) :
    |poly (fun i => u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a b i))|=|poly u| := by
  cases b with
  | false =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a false
    have f (i : Shell) : e (i+1)=e i+1 := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,add_assoc]
    have sum:=e.sum_comp (fun j => cross (u j) (u (j+1))/2)
    apply congrArg abs
    change (∑ i,cross (u (e i)) (u (e (i+1)))/2)=_
    simp_rw [f]
    exact sum
  | true =>
    let e:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (a-1) true
    have f (i : Shell) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true i=e i+1 ∧ DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (i+1)=e i := by
      simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin]; constructor <;> abel
    have rev (i : Shell) : cross (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true i)) (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a true (i+1)))/2=
        -(cross (u (e i)) (u (e i+1))/2) := by rw [(f i).1,(f i).2];dsimp [cross];ring
    unfold poly
    simp_rw [rev]
    rw [Finset.sum_neg_distrib,e.sum_comp (fun j => cross (u j) (u (j+1))/2),abs_neg]

theorem abs_reflect (u : Shell→Point) (b : Bool) : |poly (fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (u j))|=|poly u| := by
  cases b with
  | false => rfl
  | true =>
    have rev (i : Shell) : cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true (u i)) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true (u (i+1)))/2= -(cross (u i) (u (i+1))/2) := by
      dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross];ring
    unfold poly
    simp_rw [rev];rw [Finset.sum_neg_distrib,abs_neg]

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
variable {row : Row} {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {f : Bool} {a : Shell}

theorem physical_area (T : Orientation D.labels) (positive : ∀ f,0<tripleArea d (T.val f))
    (identity : DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    |poly (d ∘ v)| = ∑ f ∈ onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
  have st := identity
  have sum : poly (d ∘ v)=∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    have rot : ∀ i : Shell,finRotate 10 i=i+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold poly; simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f m
    have mem:= (Finset.mem_filter.mp m).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left mem,abs_of_pos (positive ⟨f,mem⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left mem]
  have pos : 0≤poly (d ∘ v) := by
    rw [sum];apply Finset.sum_nonneg
    intro f hf
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (Finset.mem_filter.mp hf).1]
    exact div_nonneg (positive _).le (by norm_num)
  exact (abs_of_nonneg pos).trans sum

theorem central_cap (M : CappedMinimum 29 n r d) (count : (onBlock D.labels.1 Q).card≤14)
    (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    |poly (d ∘ v)|≤14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  let C:=onBlock D.labels.1 Q
  have st:=identity T
  have sum : poly (d ∘ v)=∑ f∈C,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    have rot : ∀ i : Shell,finRotate 10 i=i+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold poly; simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f m
    have mem:= (Finset.mem_filter.mp m).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left mem,abs_of_pos (positive ⟨f,mem⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left mem]
  have pos : 0≤poly (d ∘ v) := by
    rw [sum];apply Finset.sum_nonneg
    intro f hf
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (Finset.mem_filter.mp hf).1]
    exact div_nonneg (positive _).le (by norm_num)
  have pay:=Finset.sum_le_sum (s:=C) (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (Finset.mem_filter.mp hf).1)
  have upper : (C.card:ℝ)≤14 := by exact_mod_cast count
  have price := mul_le_mul_of_nonneg_right upper (mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)) (sq_nonneg r))
  calc
    _ = poly (d ∘ v) := abs_of_nonneg pos
    _ ≤ (C.card:ℝ)*((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := by rw [sum];simpa only [Finset.sum_const,nsmul_eq_mul] using pay
    _ ≤ _ := by simpa only [mul_assoc] using price

theorem frame_area (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a) :
    |poly (Z.z ∘ shell)| = |poly (d ∘ v)| := by
  obtain ⟨s,c,hp⟩ := W.circle
  let u := fun j => d (v (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s c j))
  let b := flip x f
  let t := pose x f a 0
  have sh (j : Shell) : pose x f a j = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t b j := by
    have law : ∀ (rx rf : Bool) (start off j : Shell),
        let p := fun v : Shell => DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell rf off (if rx then start-v else start+v)
        p j = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (p 0) (Bool.xor rx rf) j := by native_decide
    simpa [pose,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position,flip,t,b,Fin.val_natCast, Nat.mod_eq_of_lt j.isLt] using
      law x.flip f x.start a j
  have sites : Z.z ∘ shell = fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t b j)) := by
    funext j
    rw [Function.comp_apply,Z.shellAt,W.inner,hp,sh]
  rw [sites,abs_reflect (fun j => u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t b j)),abs_spin]
  change |poly (fun j => (d ∘ v) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s c j))| = _
  rw [abs_spin]

theorem shell_cap (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (M : CappedMinimum 29 n r d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    poly (Z.z ∘ shell) ≤ 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  apply (le_abs_self _).trans
  rw [frame_area W Z]
  exact central_cap M count identity

def handEquiv (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) : Hand ≃ Index d :=
  let b := flip x f
  let s := shift W.g (pose x f a 0) b
  let e : Hand ≃ Hand := {
    toFun := fun j => DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s b j
    invFun := fun j => if b then s-j-1 else j-s
    left_inv := by intro j; cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand]
    right_inv := by intro j; cases b <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand] }
  (e.trans (Equiv.addLeft W.start)).trans (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb)

theorem outer_id (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a) :
    poly (Z.z ∘ owner) = ∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 := by
  let e := handEquiv W x f a
  have same (i : Hand) : cross (Z.z (owner i)) (Z.z (owner (i+1))) =
      cross (d (D.owner (e i))) (d (D.owner (cycleNext (e i)))) := by
    obtain ⟨first,last⟩ := ends_at W Z i
    rw [first,last]
    change cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (D.owner (if flip x f then cycleNext (e i) else e i))))
      (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (D.owner (if flip x f then e i else cycleNext (e i))))) = _
    cases flip x f <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross]; ring
  rw [poly,←D.listed.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ eq=>D.listed.1 (congrArg Prod.fst eq))]
  simp only [Function.comp_apply,same]
  exact e.sum_comp (fun j => cross (d (D.owner j)) (d (D.owner (cycleNext j)))/2)

theorem tri_values (p : Site → Point) (ts : List Tri) :
    areas p ts = (ts.map fun t => Geometry.Rod.orient (p t.1) (p t.2.1) (p t.2.2)/2).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [areas,List.flatMap_cons,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp [B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.edgeValue,
      Geometry.Rod.orient,cross,vsub]
    ring

theorem outer_triangles_id (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (w : List Nat) (total : w.sum = 16)
    (named : indexedApices W.g (pose x f a) (flip x f) (shift W.g (pose x f a 0) (flip x f)) w) :
    areas (Z.z∘node) (outerTriangles w) =
      ∑ i,Geometry.Rod.orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
  let e := handEquiv W x f a
  let tr (i : Hand) : Tri := (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (i+1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (sector w i))
  have reindex : outerTriangles w = (List.finRange 16).map tr := by
    rw [outerTriangles,total,← show (List.range 16).map (fun i => (i : Hand)) = List.finRange 16 from by native_decide,List.map_map]
    rfl
  have head (i : Hand) : Z.z (shell (sector w i)) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (A.third (e i))) := by
    obtain ⟨t,used,atHand⟩ := named i (by rw [total];exact i.isLt)
    have src := apex_at_address A auto W none used
    rw [atHand] at src
    rw [Z.shellAt,W.inner,←src];rfl
  have same (i : Hand) : Geometry.Rod.orient (Z.z (owner i)) (Z.z (owner (i+1))) (Z.z (shell (sector w i))) =
      Geometry.Rod.orient (d (D.owner (e i))) (d (D.owner (cycleNext (e i)))) (d (A.third (e i))) := by
    obtain ⟨first,last⟩ := ends_at W Z i
    rw [first,last,head]
    change Geometry.Rod.orient (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (D.owner (if flip x f then cycleNext (e i) else e i))))
      (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (D.owner (if flip x f then e i else cycleNext (e i)))))
      (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (A.third (e i)))) = _
    cases flip x f <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub]; ring
  rw [tri_values,reindex,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,tr,node_owner,node_shell,same]
  exact e.sum_comp (fun i => Geometry.Rod.orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2)

theorem outer_bounds (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Z : Frame W.drawing row x f a)
    (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (M : CappedMinimum 29 n r d)
    (cap : r ≤ (Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ t∈D.labels.1, ¬t⊆positiveOwners d) (w : List Nat) (total : w.sum=16)
    (named : indexedApices W.g (pose x f a) (flip x f) (shift W.g (pose x f a 0) (flip x f)) w) :
    let O := poly (Z.z∘owner)
    let N := O - areas (Z.z∘node) (outerTriangles w)
    O ≤ 40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 ∧
      (137/5)*r^2 ≤ N ∧ N ≤ 24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  obtain ⟨T,_⟩ := D.incidences.recurs.original_orientation M
  have fc := D.incidences.face_count
  have nn := M.count_le
  have faceCount : (D.labels.1.card:ℝ) ≤ 40 := by exact_mod_cast (by omega : D.labels.1.card ≤ 40)
  have diff : ((D.labels.1.card-(positiveOwners d).card:Nat):ℝ) ≤ 24 := by
    exact_mod_cast (by omega : D.labels.1.card-(positiveOwners d).card ≤ 24)
  have raw := Finset.sum_le_sum (s:=D.labels.1) (fun t ht => DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering ht)
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw_stokes] at raw
  have net := DiskCovering.N29.Lower.B16.Classification.SixteenNet.original A Y M cap hb
  have sc : (0:ℝ) ≤ (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) (sq_nonneg r)
  dsimp only
  rw [outer_id W Z,outer_triangles_id W Z A auto none w total named]
  refine ⟨?_,?_,Y.ownerNet.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right diff sc)⟩
  · calc
      _ ≤ (D.labels.1.card:ℝ) * ((DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) := by simpa only [Finset.sum_const,nsmul_eq_mul] using raw
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right faceCount sc
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) (show (0:ℝ) ≤ 137/5 by norm_num)
    exact h.trans (by simpa only [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.rawNet,DiskCovering.N29.Lower.B16.Classification.SixteenNet.target,Rat.cast_div,Rat.cast_ofNat] using net)

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
