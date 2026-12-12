module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Valence
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Bridge.Classification.SeventeenBridgeCorner Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord SingleChord.Physical
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

/-- Both parts of the full angle at an original interior site.  The second sum uses the actual SOO slots. -/
theorem shell_star (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (P:ShellPatch (positiveOwners d) S D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (z:Fin n) (outside:z∉positiveOwners d):
    (∑ f∈innerRows D,if z∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z else 0)+
      (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),if E.w i=z then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) z else 0)=2*Real.pi:=by
  let O:=positiveOwners d
  let F:=D.labels.1
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)
  have short:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ he=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le he
  have outer:=all_faces D hb E (enumerate D hb P A short).1 (outer_count D hb P A short)
  have splitFaces : F.filter (fun f=>z∈f)=(innerRows D).filter (fun f=>z∈f)∪(row D 2).filter (fun f=>z∈f):=by
    ext f
    constructor
    · intro mem
      obtain ⟨real,inz⟩:=Finset.mem_filter.mp mem
      have size:= (D.incidences.faces f real).1
      have sub:f∩O ⊂ f := (Finset.ssubset_iff_of_subset Finset.inter_subset_left).2 ⟨z,inz,by simp [O,outside]⟩
      have small:=Finset.card_lt_card sub
      have rank:(f∩O).card=0 ∨ (f∩O).card=1 ∨ (f∩O).card=2:=by omega
      simp only [innerRows,row,Finset.mem_union,Finset.mem_filter,inz,and_true]
      rcases rank with h|h|h
      · exact Or.inl (Or.inl ⟨real,h⟩)
      · exact Or.inl (Or.inr ⟨real,h⟩)
      · exact Or.inr ⟨real,h⟩
    · intro h
      simp only [innerRows,row,Finset.mem_union,Finset.mem_filter] at h
      rcases h with ⟨⟨hf,_⟩|⟨hf,_⟩,hz⟩|⟨⟨hf,_⟩,hz⟩ <;> exact Finset.mem_filter.mpr ⟨hf,hz⟩
  have separate:Disjoint ((innerRows D).filter (fun f=>z∈f)) ((row D 2).filter (fun f=>z∈f)):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    have rank:=(Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2
    rcases Finset.mem_union.mp (Finset.mem_filter.mp a).1 with h|h <;> have s:=(Finset.mem_filter.mp h).2 <;> omega
  have owns (i:Slot):ownerAt D hb i∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have membership (i:Slot):z∈K11.Classification.SeventeenEleven.Ear.Many.face E i ↔ E.w i=z:=by
    unfold K11.Classification.SeventeenEleven.Ear.Many.face
    simp only [Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro (eq|⟨j,_,eq⟩)
      · exact eq.symm
      · exact (outside (eq ▸ owns j)).elim
    · exact fun eq=>Or.inl eq.symm
  have angle:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z outside
  change (∑ f∈F.filter (fun f=>z∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi at angle
  rw [splitFaces,Finset.sum_union separate,Finset.sum_filter,Finset.sum_filter,←outer,Finset.sum_image (face_injective E)] at angle
  simpa only [membership] using angle

/-- The tariff is paid only when the physical vertex is one of the twelve numbered nonowners. -/
def tariff (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (a:Fin 12→ℚ) (z:Fin n):ℝ:=
  ∑ u:Fin 12,if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u=z then (a u:ℝ) else 0

def atNode (a:Fin 12→ℚ) (v:Node):ℚ:=if v.val<12 then a (v.val:Fin 12) else 9/20

private theorem tariff_site (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (A:Autonomous d m r D.labels S)
    (a:Fin 12→ℚ) (v:Node):
    (atNode a v:ℝ)=(if site C v∈positiveOwners d then (9/20:ℝ) else 0)+tariff C a (site C v):=by
  simp only [owner_site C A]
  by_cases isCore:v.val<12
  · let u:Fin 12:=⟨v.val,isCore⟩
    have same:(v.val:Fin 12)=u:=Fin.ext (Nat.mod_eq_of_lt isCore)
    have atSite:site C v=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u:=by simp [site,isCore,same]
    simp [atNode,tariff,isCore,show ¬12≤v.val by omega,atSite,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective.eq_iff,same,Finset.sum_ite_eq']
  · have belongs:site C v∈positiveOwners d:=(owner_site C A v).mpr (by omega)
    have neq (u:Fin 12):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u≠site C v:=by
      intro eq
      have mem : C.labels.core (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute C.pose u) ∈ Finset.univ.image C.labels.core :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [C.labels.core_set] at mem
      exact Finset.disjoint_left.mp A.nonowners mem (eq.symm ▸ belongs)
    simp [atNode,tariff,isCore,show 12≤v.val by omega,neq]

private theorem localized {f:Fin 3→Fin n} (inj:Function.Injective f) (g:Fin n→ℝ) (x:Fin n):
    (∑ h:Fin 3,if x=f h then g (f h) else 0)=if x∈Finset.univ.image f then g x else 0:=by
  by_cases mem:x∈Finset.univ.image f
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
    simp [inj.eq_iff,Finset.sum_ite_eq]
  · have all (h:Fin 3):x≠f h:=fun eq=>mem (eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
    simp [all,mem]

/-- With any signed shell and deep prices, the SOO debit plus the 22-face bound has one total full-turn credit. -/
theorem invoice (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d)
    (A:Autonomous d m r D.labels S) (P:ShellPatch (positiveOwners d) S D.labels.1)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) (k:FeeModel) (agree:key k=C.key)
    (free:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate k.val=0) (a:Fin 12→ℚ) (ceil:Face→ℚ)
    (fees:∀j,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (w k j) (fun h=>atNode a (vertex k j h)) (ceil j)=true):
    2*(971/100)*Real.pi+(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),
      (net E T i+tariff C a (E.w i)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)))≤
      (∑ j:Face,(ceil j:ℝ))+2*Real.pi*(∑ u:Fin 12,(a u:ℝ)):=by
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)
  let F:=imageFace C k
  let z:=fun j=>site C∘vertex k j
  let θ:=fun j h=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F j) (z j h)
  let extAngle:=fun i=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)
  let cut:=fun (u:Fin 12) f=>if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u) else 0
  have fz (j:Face):Finset.univ.image (z j)=F j:=by simp only [z,F,imageFace,vertsAt,vertices,Finset.image_image,Function.comp_def]
  have geom:=«universe» C k agree A M hn coarse cap
  have roots (u:Fin 12):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u∉positiveOwners d := by
    have mem : C.labels.core (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute C.pose u) ∈ Finset.univ.image C.labels.core :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [C.labels.core_set] at mem
    exact Finset.disjoint_left.mp A.nonowners mem
  have shell (u:Fin 12):
      (∑ f∈innerRows D,cut u f)+(∑ i∈K,if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u=E.w i then extAngle i else 0)=2*Real.pi:=by
    have raw:=shell_star M A P hn coarse cap E _ (roots u)
    have flip (i:Slot):(if E.w i=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u) else 0)=
        (if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u=E.w i then extAngle i else 0):=by by_cases h:E.w i=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u <;> simp [extAngle,h,eq_comm]
    simpa only [K,cut,flip] using raw
  have own (j:Face):(∑ h:Fin 3,if z j h∈positiveOwners d then θ j h else 0)=ownerAngle d (F j):=by
    rw [ownerAngle,←fz j]
    have eq:(Finset.univ.image (z j))∩positiveOwners d=(Finset.univ.filter (fun h=>z j h∈positiveOwners d)).image (z j):=by
      ext i
      simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
      constructor
      · rintro ⟨⟨h,rfl⟩,own⟩
        exact ⟨h,own,rfl⟩
      · rintro ⟨h,own,rfl⟩
        exact ⟨⟨h,rfl⟩,own⟩
    rw [eq,Finset.sum_image (corners C k agree j).injOn,Finset.sum_filter,fz j]
  have perFace (j:Face):(∑ h:Fin 3,(atNode a (vertex k j h):ℝ)*θ j h)=
      (9/20:ℝ)*ownerAngle d (F j)+(∑ u:Fin 12,(a u:ℝ)*cut u (F j)):=by
    have split (h:Fin 3):(atNode a (vertex k j h):ℝ)*θ j h=(9/20:ℝ)*(if z j h∈positiveOwners d then θ j h else 0)+
        (∑ u:Fin 12,(a u:ℝ)*(if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u=z j h then θ j h else 0)):=by
      rw [tariff_site C A,add_mul];simp [z,tariff,Finset.sum_mul,ite_mul,mul_ite]
    simp_rw [split,Finset.sum_add_distrib,←Finset.mul_sum,own]
    congr 1
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro u _
    rw [←Finset.mul_sum];congr 1
    have t:=localized (corners C k agree j) (DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F j)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u)
    rw [fz] at t;exact t
  let dist:=fun e:Node×Node=>sqDist (p d (site C e.1)) (p d (site C e.2))
  have one (j:Face):area T d (F j)+(∑h:Fin 3,(w k j h:ℝ)*dist (edge k j h))-(∑h:Fin 3,(atNode a (vertex k j h):ℝ)*θ j h)≤(ceil j:ℝ):=by
    have pay:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.triangle_fee M cap T pos (z j) (corners C k agree j) (by rw [fz];exact real C k agree j) (w k j) _ _ (fees j)
    rw [fz] at pay
    have order (h:Fin 3):sqDist (p d (z j (h+1))) (p d (z j (h+2)))=dist (edge k j h):=by
      unfold dist SingleChord.Physical.edge edgeAt;rcases le_total (vertex k j (h+1)) (vertex k j (h+2)) with v|v
      · simp [min_eq_left v,max_eq_right v,z]
      · simp [min_eq_right v,max_eq_left v,z,sqDist_swap]
    simp_rw [order] at pay;exact pay
  have fares:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,rod_cancel k dist,free,Rat.cast_zero,neg_zero,zero_mul,add_zero] at fares
  simp_rw [perFace] at fares
  have transport (g:Finset (Fin n)→ℝ):(∑ j:Face,g (F j))=∑ f∈innerRows D,g f:=by rw [←geom.2,Finset.sum_image geom.1.injOn]
  have allInner:(∑ j:Face,∑ u:Fin 12,(a u:ℝ)*cut u (F j))=∑ u:Fin 12,(a u:ℝ)*(∑ f∈innerRows D,cut u f):=by
    rw [Finset.sum_comm];simp only [←Finset.mul_sum,transport]
  have allOuter:(∑ i∈K,tariff C a (E.w i)*extAngle i)=∑ u:Fin 12,(a u:ℝ)*(∑ i∈K,if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u=E.w i then extAngle i else 0):=by
    unfold tariff;simp_rw [Finset.sum_mul,ite_mul,zero_mul];rw [Finset.sum_comm];simp only [Finset.mul_sum,mul_ite,mul_zero]
  have total:((∑ u:Fin 12,(a u:ℝ)*(∑ f∈innerRows D,cut u f))+(∑ i∈K,tariff C a (E.w i)*extAngle i))=2*Real.pi*(∑ u:Fin 12,(a u:ℝ)):=by
    rw [allOuter,←Finset.sum_add_distrib];simp only [←mul_add,shell];rw [←Finset.sum_mul,mul_comm]
  have base:=ledger M A P hn coarse cap E T pos
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,allInner,transport] at fares
  change 2*(971/100)*Real.pi+(∑ i∈K,(net E T i+tariff C a (E.w i)*extAngle i))≤_
  rw [Finset.sum_add_distrib];linarith only [base,fares,total]
/-- The two deep prices of an original 22-face ticket, embedded in the twelve
nonowner prices used in the full-star balance. -/
def deepVector (t:Ticket) (u:Fin 12):ℚ:=
  (if u=10 then td t false else 0)+(if u=11 then td t true else 0)

private theorem deep_tag (t:Ticket) (v:Node):
    atNode (deepVector t) v =
      (if v=10 then td t false else if v=11 then td t true else if 12≤v.val then 9/20 else 0) := by
  fin_cases v <;> norm_num [atNode,deepVector,Fin.reduceFinMk]

private theorem deep_sum (t:Ticket):
    (∑ u:Fin 12,(deepVector t u:ℝ))=(td t false:ℝ)+(td t true:ℝ):=by
  simp only [deepVector,Rat.cast_add,Finset.sum_add_distrib,apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- A selected, genuine central ticket pays every true external SOO debit and
the angle at its actual nonowner, using the same twelve stars as the inner bill. -/
def Paid (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (T:Orientation D.labels):Prop:=
  ∃ t,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find C.key=some t ∧ ∀ E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,
    2*(971/100)*Real.pi+
      (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),
        (net E T i+tariff C (deepVector t) (E.w i)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)))
      ≤(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t:ℝ)

theorem physical (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d)
    (A:Autonomous d m r D.labels S) (P:ShellPatch (positiveOwners d) S D.labels.1)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):Paid C T:=by
  have live:(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find C.key).isSome:=by
    simpa [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find,List.isSome_find?] using DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.coverage C.key lo hi
  obtain ⟨t,found⟩:=Option.isSome_iff_exists.mp live
  have mem:=List.mem_of_find?_eq_some found
  let pred : Ticket → Bool := fun t => decide (tk t=C.key ∧ rate t=0)
  have pass : pred t = true := List.find?_some (p:=pred) found
  obtain ⟨hit,free⟩ := of_decide_eq_true (show decide (tk t=C.key ∧ rate t=0)=true from pass)
  let k:FeeModel:=⟨t,List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.genuine t mem⟩
  have charges (j:Face):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (w k j)
      (fun h=>atNode (deepVector t) (vertex k j h)) (ceiling k j)=true:=by
    have h : (fun h => atNode (deepVector t) (vertex k j h)) = SingleChord.Physical.d k j := by
      funext h
      exact deep_tag t (vertex k j h)
    rw [h]
    exact SingleChord.Physical.paid k j
  refine ⟨t,found,?_⟩
  intro E
  have bill:=invoice C M A P hn coarse cap E T pos k hit free (deepVector t) (ceiling k) charges
  rw [deep_sum] at bill
  apply bill.trans
  simpa only [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof,Rat.cast_sum,Rat.cast_add] using
    add_le_add (le_refl (∑ j,(tc t j:ℝ))) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.turn_roof t)

/-- The nonowner of a kept SOO triangle is adjacent to its true exterior owner.
Consequently neither deep point can occur in this outer part of the twelve stars. -/
theorem outer_tariff_zero (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (t:Ticket) (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (i:Slot) (live:i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)):tariff C (deepVector t) (E.w i)=0:=by
  let o:=ownerAt D hb i
  have own:o∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ne:E.w i≠o:=by
    intro eq
    exact E.non i live (by simpa only [eq] using own)
  have edge:=adjacent_of_face (E.actual i live) ne
    (show E.w i∈K11.Classification.SeventeenEleven.Ear.Many.face E i by simp [K11.Classification.SeventeenEleven.Ear.Many.face])
    (show o∈K11.Classification.SeventeenEleven.Ear.Many.face E i by simp [o,K11.Classification.SeventeenEleven.Ear.Many.face,K11.Classification.SeventeenEleven.Ear.Many.ends])
  have low : ∀ p:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose,∀ u:Fin 12,u=10 ∨ u=11 → 10≤(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p u).val:=by native_decide
  have excluded (u:Fin 12) (deep:u=10 ∨ u=11):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u≠E.w i:=by
    have inRest:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C u∈S \ shell S (positiveOwners d) D.labels.1:=
      C.labels.rest_at (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding C.pose u) (C.size.symm ▸ low C.pose u deep)
    obtain ⟨real,buried⟩:=Finset.mem_sdiff.mp inRest
    intro eq
    apply buried
    refine Finset.mem_filter.mpr ⟨real,o,own,?_⟩
    simpa only [eq] using mem_neighbors.mp edge
  unfold tariff
  apply Finset.sum_eq_zero
  intro u _
  by_cases deep:u=10 ∨ u=11
  · simp only [ite_eq_right (excluded u deep)]
  · push Not at deep
    simp [deepVector,deep.1,deep.2]

theorem outer_limit (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d)
    (A:Autonomous d m r D.labels S) (P:ShellPatch (positiveOwners d) S D.labels.1)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    ∃ t,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find C.key=some t ∧ ∀ E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,
      2*(971/100)*Real.pi+(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net E T i)≤(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t:ℝ):=by
  obtain ⟨t,found,bill⟩:=physical C M A P hn coarse cap T pos lo hi
  refine ⟨t,found,?_⟩
  intro E
  have cancel:(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),
      (net E T i+tariff C (deepVector t) (E.w i)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)))=
      ∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net E T i:=by
    apply Finset.sum_congr rfl
    intro i live
    rw [outer_tariff_zero C t E i live,zero_mul,add_zero]
  simpa only [cancel] using bill E

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Valence
