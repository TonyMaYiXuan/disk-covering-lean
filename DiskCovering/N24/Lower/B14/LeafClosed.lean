module

public import DiskCovering.N24.Lower.B14.LeafGeometry
public import DiskCovering.N24.Lower.B14.LeafEarChart
public import DiskCovering.N24.Lower.B14.LeafEarSum

@[expose] public section

namespace DiskCovering.N24.B14.LeafGeometry
open UnitDiskVoronoi CentralBarrier CentralRootBlock TwoLayerBoundaryCount InteriorVoronoiDegree
open LeafLive LeafArc LeafEarFrame LeafLayouts NoAttachment PlacedStress OwnerFan
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

set_option maxHeartbeats 600000 in
/-- Read the thirteen surviving SOO steps and the original three-owner ear
in the same frame as the six-neighbor deep site and its two core faces. -/
theorem ear_impossible (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) (profile : Profile D C) (e : Fin D.B) (ear : Ear D e) : False := by
  obtain ⟨a,s,f₁,f₂,i₁,i₂,onlyLeaf,_,attached,_,_,_,_,_,_,degree,complete,_,_,sum,_,_,_,_,budget,ordinary⟩:=profile
  obtain ⟨F,attachedAt,central,prices,names⟩:=complete hk hd
  let P:=LeafChart.placementOf D C hb hk F
  let g:=F.group true
  let r:=LeafOriginalCore.rootSlot F
  let v (j : Fin 8):=P.S (j.cast hk.symm)
  have cut : v r=s := (LeafChart.shell_of D C hb hk F r).trans (Fin.ext (congrArg (fun i : Fin 8 => i.val) attachedAt))
  have rid : r.val=LeafRoutes.root g :=
    (Nat.mod_eq_of_lt (LeafChart.group_root F)).trans (LeafOriginalCore.same_core F true).2.symm
  have eg : LeafRoutes.ear g=1 := LeafOriginalCore.group_ear F true
  have ai : a∈interiorSites D.center :=
    (Finset.mem_sdiff.mp (show a∈outerNonowners C by rw [onlyLeaf];simp)).1
  have vi (j : Fin 8) : C.rim.vertex (v j)∈interiorSites D.center :=
    originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem _)).1
  let rr:=(star D C s).length-5
  let leaf:=(neighbors D.center a).card-2
  have rootShort : rr+leaf≤3 := budget.1.trans budget.2.1
  have leafDeg:=leaf_degree D hR hb ai attached
  have ls : leaf=2 ∨ leaf=3 := by dsimp [leaf];omega
  have rs : rr≤1 := by omega
  have rawLimit (t : Fin C.rim.size) : span D C t≤3 := by
    by_cases h : t=s
    · simpa only [h] using budget.2.1
    · obtain ⟨_,_,_,sz⟩:=ordinary t h;exact sz
  have guardCount:=(degree hk hd).1
  have positives:=positive_spans D hR hb C (Or.inl hk)
  rw [guardCount] at positives
  have all : Finset.univ.filter (fun t=>0<span D C t)=(Finset.univ : Finset (Fin C.rim.size)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [hk] using positives
  have positive (t : Fin C.rim.size) : 0<span D C t :=
    (Finset.mem_filter.mp (show t∈Finset.univ.filter (fun t=>0<span D C t) by rw [all];simp)).2
  let T:=LeafChart.ticket D C hb hk F
  let W:=T.word
  let mid:=(P.O.symm (D.boundary.next e)).val
  have ch:=LeafChart.read D C hR hb hk F rawLimit
  have S:=chart_spans P ch hk hb ear (sum hk) (fun t=>⟨positive t,rawLimit t⟩)
  have hi : mid<14 := S.hi
  have lo : 0<mid := S.lo
  have mark : P.O (ringLabel mid)=D.boundary.next e := by
    have id : ringLabel mid=P.O.symm (D.boundary.next e) := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [id,Equiv.apply_symm_apply]
  let start (j : Fin 8):=shrink mid (before W j.val)
  obtain ⟨A⟩:=budget.2.2.2
  let left:=if P.rev then A.after else A.before
  have pin : (if P.rev then guard D C s else guard D C (VoronoiAnnulusLink.previous C.rim s))=live P mid (start r) := by
    simpa only [beginAt,←cut] using S.begins r
  have M:=scan_root P hR hb ear mid lo hi mark ai (by simpa only [cut] using vi r) A (start r) pin
  have front : left≤rr := by have h:=A.adds;dsimp [left];split <;> omega
  have rootCount : count W mid r.val=rr+leaf := S.counts r _ rootShort
    (by
      change endAt P (v r) = live P mid (start r+(rr+leaf))
      rw [cut]
      exact M.1)
  have raw:=LeafEarFrame.read r W rr leaf left mid S.length S.bounded S.total lo hi S.guards rootCount rs ls front
  let sig:=LeafEarFrame.key r W rr leaf left mid
  let c:=cap r W rr leaf left mid
  let V:=regular r W mid
  unfold LeafEarFrame.accepted at raw
  rcases Bool.and_eq_true_iff.mp raw with ⟨choices, widths⟩
  rcases Bool.and_eq_true_iff.mp choices with ⟨arithmetic, legal⟩
  rcases Bool.and_eq_true_iff.mp arithmetic with ⟨t2, small⟩
  change decide (0 < c ∧ c ≤ 10 ∧ left ≤ fan sig r.val ∧ fan sig 9 = leaf ∧
    LeafEarBill.specialSlot r.val sig left mid + 1 = sig % 16) = true at t2
  obtain ⟨cp, cb, split, L, slot⟩ := of_decide_eq_true t2
  have caps : 0<c ∧ c≤10 := ⟨cp,cb⟩
  have rd : LeafDomain.allowed (LeafRoutes.root g) (LeafRoutes.ear g) V rr leaf c=true := by
    rw [←rid,eg];exact legal
  have regBound : ∀ x∈V,1≤x ∧ x≤3 := fun x hx=>of_decide_eq_true (List.all_eq_true.mp small x hx)
  have wordLen : V.length=7 := List.length_ofFn
  have keyMem : sig∈LeafDomain.keys (LeafRoutes.root g) (LeafRoutes.ear g) := by
    change LeafDomain.signature (LeafDomain.fanCode r.val V rr leaf) c ∈ _
    rw [rid]
    exact LeafDomain.covers (LeafRoutes.root g) (LeafRoutes.ear g) V rr leaf c wordLen regBound rs ls caps.2 rd
  have split' : left≤fan sig (LeafRoutes.root g) := by rw [←rid];exact split
  have slot' : LeafEarBill.specialSlot (LeafRoutes.root g) sig left mid+1=sig%16 := by rw [←rid];exact slot
  have matched:=LeafEarBill.matched eg keyMem split' lo hi slot'
  have per (j : Fin 8) : widthAt r.val sig j.val=count W mid j.val ∧
      prefixAt r.val sig j.val=start j ∧ prefixAt r.val sig j.val+widthAt r.val sig j.val≤13 :=
    of_decide_eq_true (List.all_eq_true.mp widths j.val (List.mem_range.mpr j.isLt))
  obtain ⟨site,named,own,lv,ins⟩:=names P
  have shell (j : Fin 8) : site (siteLabel (14+j.val))=C.rim.vertex (v j) := by
    have eq : siteLabel (14+j.val)=(⟨14+j.val,by have:=j.isLt;omega⟩ : Fin 24) :=
      Fin.ext (Nat.mod_eq_of_lt (by have:=j.isLt;omega))
    have vj : v j = (F.shell j).cast hk.symm := LeafChart.shell_of D C hb hk F j
    rw [eq,vj]
    exact named.2 j
  have leftSmall : left < 2 := Nat.lt_succ_of_le (front.trans rs)
  have sigEq : LeafDomain.signature (LeafDomain.fanCode (LeafRoutes.root g) V rr leaf) c = sig := by
    rw [←rid]
    rfl
  have splitBound : left ≤ fan (LeafDomain.signature (LeafDomain.fanCode (LeafRoutes.root g) V rr leaf) c)
      (LeafRoutes.root g) := by rw [sigEq]; exact split'
  obtain ⟨i,fanCode,capId,ok,_,_⟩ := prices true V rr leaf c left wordLen regBound rs ls caps.2 rd
    leftSmall splitBound P site named own (fun bad => Bool.noConfusion bad)
  let q:=(LeafRoutes.table g).val.get i
  have qFan : q.fanCode = LeafEarFrame.code r W rr leaf mid := by
    calc
      q.fanCode = LeafDomain.fanCode (LeafRoutes.root g) V rr leaf := fanCode
      _ = LeafDomain.fanCode r.val V rr leaf :=
        congrArg (fun k => LeafDomain.fanCode k V rr leaf) rid.symm
  have fanEQ (j : Fin 10) : (q.toLeaf (LeafRoutes.terms g)).fan j=fan sig j.val := by
    change q.fanCode/4^j.val%4=(16*LeafEarFrame.code r W rr leaf mid+c)/16/4^j.val%4
    rw [qFan,show (16*LeafEarFrame.code r W rr leaf mid+c)/16=LeafEarFrame.code r W rr leaf mid by omega]
  have hp : 0<q.capId ∧ q.capId≤10 := by rw [show q.capId=c from capId];exact caps
  let idx : Fin 10:=⟨q.capId-1,by omega⟩
  have cp' : (q.toLeaf (LeafRoutes.terms g)).cap=some idx := by simp only [PackedPrice.toLeaf,dite_eq_left hp,idx]
  have ix : idx.val+1=sig%16 := by
    change q.capId-1+1=(16*LeafEarFrame.code r W rr leaf mid+c)%16
    rw [show q.capId = c from capId]
    omega
  have strips_source (x : Fin 8) : ∀ t∈LeafEarBill.strip r.val sig left mid x.val,HasOriginalFace D site t := by
    have H:=per x
    intro t mem
    apply strip_faces P site own hk r sig mid left leaf lo hi shell lv L x H.2.2
      (by rw [H.2.1];exact S.begins x) _ _ t mem
    · by_cases same : x=r
      · subst x
        rw [H.1, rootCount, H.2.1]
        change ∀ k < rr + leaf, pairFace P
          (if r.val = r.val ∧ left ≤ k ∧ k < left+leaf then a else C.rim.vertex (v r))
          mid (start r+k)
        rw [cut]
        intro k kh
        simp only [eq_self, true_and]
        exact M.2.1 k kh
      · have distinct : v x≠s := by
          intro eq
          exact same (Fin.ext (congrArg (fun j : Fin C.rim.size => j.val) (P.S.injective (eq.trans cut.symm))))
        obtain ⟨o,labels,order,_⟩:=ordinary _ distinct
        obtain ⟨arc⟩:=ordinary_path D C (v x) o labels order
        have Q:=scan P hR hb ear mid lo hi mark (vi x) arc (start x) (S.begins x)
        have eq : count W mid x.val = (star D C (v x)).length - 3 :=
          S.counts x _ (length_bound order) Q.1
        have ne : x.val ≠ r.val := fun h => same (Fin.ext h)
        rw [H.1, eq, H.2.1]
        intro k kh
        rw [ite_eq_right (fun h => ne h.1)]
        exact Q.2 k kh
    · intro same
      subst x
      rw [H.1, rootCount, H.2.1]
      change left + leaf ≤ rr + leaf ∧
        bridgeFace P a (C.rim.vertex (v r)) mid (start r+left) ∧
        bridgeFace P a (C.rim.vertex (v r)) mid (start r+left+leaf)
      rw [cut]
      exact ⟨Nat.add_le_add_right front _, M.2.2⟩
  apply LeafEarBill.excludes D P site hb hR g sig left mid (q.toLeaf (LeafRoutes.terms g)) ok rfl fanEQ
    (LeafEarBill.cap_eq cp' ix slot') matched lo hi own ins
  intro t tm
  rcases List.mem_append.mp tm with core|outer
  · exact central site named true t core
  rcases List.mem_append.mp outer with strips|earRef
  · obtain ⟨j,jl,mem⟩:=List.mem_flatMap.mp strips
    rw [←rid] at mem
    exact strips_source ⟨j,List.mem_range.mp jl⟩ t mem
  · have eq:=List.mem_singleton.mp earRef
    simpa only [eq] using cap_face P site own ear mid lo hi mark

/-- The complete physical single-leaf layer has no strict cover. -/
theorem excludes_actual (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) (leaf : (outerNonowners C).card=1) : False := by
  have geometry:=profile D C hR hb leaf
  obtain ⟨e,ear⟩:=has_ear D geometry hk hd
  exact ear_impossible D C hR hb hk hd geometry e ear

end
end DiskCovering.N24.B14.LeafGeometry
