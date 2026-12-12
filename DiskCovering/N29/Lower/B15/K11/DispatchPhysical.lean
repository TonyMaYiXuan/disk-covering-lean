module

public import DiskCovering.N29.Lower.B15.K11.DispatchKernel
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreGate
public import DiskCovering.N29.Lower.B15.K11.DispatchPortGate
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsGate
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedGate

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (read)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open Residual.Twelve.Receiver.BridgeLeaf
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes rim cancel integral edgeValue triangle_bill cancel_sum boundary_value polygon)
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {size : P.size=11} {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id}
variable {C : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size} {U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt idx) r}

def coord (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (x : Fin 14) := Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient G.flip (d (C.label (toCore G.back G.start x)))
theorem shell_coord (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) :
    coord G (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite j)=U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside j) := by
  simpa [coord,toCore,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite,j.isLt] using (G.shell j).symm
theorem real_face (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) {t : Tri} (h : t∈surface C.index G.back G.start) :
    ((nodes t).image (toCore G.back G.start)).map C.label∈D.labels.1 := by
  have ok := (of_decide_eq_true (core_ok C.index)) G.back G.start
  exact (Finset.mem_filter.mp (C.faces ▸ Finset.mem_image_of_mem (fun (v : Finset (Fin 14))=>v.map C.label) (ok.2.2.1 _ h))).1
theorem face_rods (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (M : CappedMinimum 29 n r d) {t : Tri}
    (h : t∈surface C.index G.back G.start) : ∃w,∀x∈nodes t,sqDist (coord G x) w≤r^2 := by
  obtain ⟨w,_,legs⟩:=D.face_rods M.covering (real_face G h)
  refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient G.flip w,fun x hx=>?_⟩
  rw [coord,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  exact (legs _ (Finset.mem_map.mpr ⟨_,Finset.mem_image_of_mem _ hx,rfl⟩)).1

theorem boundary_area (x : Fin 14→Point) (f : List Tri)
    (ok : cancel (f.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []=[]) :
    integral x (f.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary)=polygon (x∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite) := by
  have id:=cancel_sum x (f.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true) []
  rw [ok] at id
  have add (a b : List (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14)) : integral x (a++b)=integral x a+integral x b := by simp [integral]
  simp only [add,boundary_value,ite_true,show integral x []=0 from rfl,add_zero] at id
  linarith only [id]

theorem central (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (M : CappedMinimum 29 n r d) :
    Responses.Wallet.innerArea U≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ))*r^2 := by
  let fs:=surface C.index G.back G.start
  have ok := (of_decide_eq_true (core_ok C.index)) G.back G.start
  have pay:=triangle_bill (coord G) fs (fun t h=>face_rods G M h)
  rw [boundary_area _ _ ok.2.2.2,show fs.length=15 from ok.1] at pay
  have same : coord G∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite=U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside := funext (shell_coord G)
  rwa [same] at pay

private theorem area_list (x : Fin 14→Point) (l : List Tri) :
    integral x (l.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary)=(l.map (Responses.Wallet.areaAt x)).sum := by
  induction l with
  | nil=>rfl
  | cons t l ih=>
    simp only [List.flatMap_cons,integral,List.map_append,List.sum_append] at ih ⊢
    simp only [List.map_cons,List.sum_cons,←ih];congr 1
    simp [Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary,edgeValue,Responses.Wallet.areaAt,Geometry.Rod.orient,cross,vsub];ring
theorem cycle_nodes (t : Tri) : nodes (cycle t)=nodes t := by
  unfold cycle
  split
  · rfl
  · split <;> ext x <;> simp only [nodes,Finset.mem_insert,Finset.mem_singleton] <;> tauto
private theorem cycle_area (x : Fin 14→Point) (t : Tri) : Responses.Wallet.areaAt x (cycle t)=Responses.Wallet.areaAt x t := by
  unfold cycle
  split
  · rfl
  · split <;> simp only [Responses.Wallet.areaAt,Geometry.Rod.orient,cross,vsub] <;> ring

theorem proved_mark (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (M : CappedMinimum 29 n r d) {a : Responses.Wallet.Index} {v : Fin 3}
    {plan : Responses.Wallet.Plan} (atPlan : plan.ring=idx) (names : plan.faces=named a)
    (source : ∀ t∈selected a v,t∈surface C.index G.back G.start) (trace : traced (surface C.index G.back G.start) a v) :
    Nonempty (Responses.Wallet.Marked plan (atPlan.symm ▸ U)) := by
  subst idx
  let X:=coord G
  let deep : Fin 3→Point := fun _=>X ⟨11+v.val,by omega⟩
  let fs:=surface C.index G.back G.start
  have id (z : Fin 14) : Responses.Wallet.localCenter U deep z=X (rename v z) := by
    by_cases small : z.val<11
    · let j : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S:=⟨z.val,small⟩
      have zId : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite j=z := Fin.ext rfl
      simp only [Responses.Wallet.localCenter,dite_eq_left small,rename,ite_eq_left small]
      exact (shell_coord G j).symm.trans (congrArg X zId)
    · simp [Responses.Wallet.localCenter,small,rename,deep]
  have selected_mem (t : Tri) (m : t∈plan.faces) : cycle (act (rename v) t)∈fs := by
    apply source;apply List.mem_map.mpr;exact ⟨t,names ▸ m,rfl⟩
  have rectangle (t : Tri) : Responses.Wallet.areaAt (Responses.Wallet.localCenter U deep) t=Responses.Wallet.areaAt X (cycle (act (rename v) t)) := by
    rw [cycle_area];simp only [Responses.Wallet.areaAt,id,act]
  refine ⟨⟨deep,?_,?_⟩⟩
  · intro t m
    obtain ⟨w,legs⟩:=face_rods G M (selected_mem t m)
    refine ⟨w,fun z hz=>?_⟩
    rw [id];apply legs
    rw [cycle_nodes]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> simp [act,nodes]
  · intro _
    obtain ⟨length,chain⟩:=trace
    let rest':=rest fs a v
    have sub (t : Tri) (h : t∈rest') : t∈fs := (List.mem_filter.mp h).1
    have bound:=triangle_bill X rest' (fun t h=>face_rods G M (sub t h))
    have eq:=boundary_area X (rest'++selected a v) chain
    have add (a b : List (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14)) : integral X (a++b)=integral X a+integral X b := by simp [integral]
    rw [List.flatMap_append,add,area_list X (selected a v)] at eq
    have same : X∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite=U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside := funext (shell_coord G)
    have bill : (plan.faces.map (Responses.Wallet.areaAt (Responses.Wallet.localCenter U deep))).sum=((selected a v).map (Responses.Wallet.areaAt X)).sum := by
      simp only [names,selected,List.map_map,Function.comp_def,←rectangle]
    have counts : (rest'.length:ℝ)+plan.faces.length=15 := by rw [names];exact_mod_cast length
    rw [same] at eq
    rw [bill]
    change polygon (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)-_≤_
    nlinarith only [eq,bound,congrArg (fun t : ℝ=>t*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) counts]

attribute [local irreducible] kind bands DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.groupBand in
set_option maxHeartbeats 400000 in
theorem true_ports (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (M : CappedMinimum 29 n r d) (k : Responses.Wallet.Index)
    (atWord : word k=idx) (noPure : decide (5≤kind k)=true → bare C.index)
    (zlim : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt idx)<4) (q : qualifies C.index (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt idx))) :
    ∀ h∈bands k,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw h (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den h:ℝ)*r^2 := by
  intro h mem
  obtain ⟨c,label⟩:=all_bands k h mem
  rw [atWord] at label
  let z : Fin 4 := ⟨_,zlim⟩
  let g:=groupAt (decide (5≤kind k)) c z.val
  have ok:=(of_decide_eq_true (port_ok C.index)) z q (decide (5≤kind k)) noPure c (by rw [label];positivity)
  cases found:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g C.index with
  | none=>change (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g C.index).isSome=true at ok;simp [found] at ok
  | some key=>
    have eq:= (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.addressed found).2
    have band : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band key=h := Fin.ext (by rw [eq,label];simp)
    simpa only [band] using DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.geometric_port G M found

private theorem reject_transported {a : Responses.Wallet.Index} {plan : Responses.Wallet.Plan}
    (read : Responses.Wallet.planAt a=some plan) {ring : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} (eq : plan.ring=ring)
    (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt ring) r) (paid : Responses.Wallet.Crown U)
    (marked : Responses.Wallet.Marked plan (eq.symm ▸ U)) (positive : 0<r) (cap : r≤(Root.cap:ℝ))
    (ports : ∀ h∈plan.ports,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw h (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den h:ℝ)*r^2) : False := by
  subst ring
  exact Responses.Wallet.reject_at read U paid marked positive cap ports

attribute [local irreducible] base named bands kind word hdr surface markedOK markedWord Responses.Wallet.planAt DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.price in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem reject (G : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.RingGeometry U C) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (paid : Responses.Wallet.Crown U) (residual : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.price idx=(-1)) (q : qualifies C.index (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt idx)))
    (zlim : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt idx)<4) (ears : ¬dead idx (surface C.index G.back G.start)) : False := by
  rcases words idx residual with base|⟨j,hj⟩
  · let a:=Dispatch.base idx
    obtain ⟨p,hp⟩:=Responses.Wallet.plan_exists a
    have info := row_ok a
    unfold rowOK at info
    rw [hp] at info
    obtain ⟨k,w,fs,ps⟩:=of_decide_eq_true info
    obtain ⟨w₀,k₀,empty⟩:=base
    change word a=idx at w₀
    change kind a=0 at k₀
    change named a=[] at empty
    have wordEq : p.ring=idx := w.trans w₀
    have zeroKind : p.kind=0 := k.trans k₀
    let marked : Responses.Wallet.Marked p (wordEq.symm ▸ U) := ⟨fun _=>(0,0),by
      intro t h
      rw [fs,empty] at h
      exact (List.not_mem_nil h).elim,by
      intro h
      have bad := h.1
      rw [zeroKind] at bad
      omega⟩
    exact reject_transported hp wordEq U paid marked (cover_radius_pos M.covering) hu (by
      rw [ps]
      apply true_ports G M a w₀ _ zlim q
      intro h
      have lower : 5≤kind a := of_decide_eq_true h
      rw [k₀] at lower
      omega)
  · subst idx
    obtain e|⟨n,v,fit⟩:=from_mark (marked_ok j) G.back G.start q
    · exact ears e
    obtain ⟨w,less,plain,distinct,sub,trace⟩:=fit
    obtain ⟨p,hp⟩:=Responses.Wallet.plan_exists n
    have info:=row_ok n
    unfold rowOK at info
    rw [hp] at info
    obtain ⟨k,eq,fs,ps⟩:=of_decide_eq_true info
    have wp:=eq.trans w
    obtain ⟨marked⟩:=proved_mark G M wp fs sub trace
    have ports:=true_ports G M n w (fun h=>plain (by have:=of_decide_eq_true h;omega)) zlim q
    exact reject_transported hp wp U paid marked (cover_radius_pos M.covering) hu (ps.symm ▸ ports)
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
