module

public import DiskCovering.N29.Lower.B15.ClusterFaces
public import DiskCovering.N29.Lower.B15.ClusterChecks

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster (actual_edge factor g g_pair run_sound term two_area)
open DiskCovering.N29.Lower.Classification.AnnularPrice (clusterRate clusterUnit)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

private theorem sumcheck (two : Bool) {x : ℝ} (lo : 0≤x) (hi : x≤Real.pi/2) :
    term two x clusterRate≤13/10+(if two then 2 else 1)*(clusterUnit:ℝ) := by
  have contain : Exact.Interval.Contains ⟨0,11/7⟩ x := ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩
  apply run_sound 24 contain lo hi
  cases two
  · exact cluster_1
  · exact cluster_2

structure Tariff where
  rate : ℚ
  unit : ℚ
  nonnegative : 0≤rate
  upper : ∀ (two : Bool) {x : ℝ},0≤x → x≤Real.pi/2 →
    term two x rate≤13/10+(if two then 2 else 1)*(unit:ℝ)

def charged (rate : ℚ) (a : Orientation D.labels) (f : Finset (Fin n)) :=
  area a d f-(rate:ℝ)*ownerAngle d f

private def fifteenTariff : Tariff := ⟨clusterRate,clusterUnit,by norm_num [clusterRate],sumcheck⟩

theorem one_inner (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels)
    (pa : ∀ f,0<tripleArea d (a.val f)) (cycle : Frame P.size) (i : Fin P.size) :
    area a d (P.inside i)≤g (phi P i) := by
  let v := P.vertices i
  let w := P.vertices (finRotate P.size i)
  let f := P.inside i
  have hf : f∈D.labels.1 := (Finset.mem_filter.mp (P.inside_mem i)).1
  have edges := P.inside_edge i
  have vw : v≠w := P.vertices.injective.ne (cycle.1 i).1
  have missing : ¬f⊆{v,w} := by
    intro sub
    have x := (Finset.card_le_card sub).trans Finset.card_le_two
    rw [(D.incidences.faces _ hf).1] at x
    omega
  obtain ⟨j,hj,miss⟩ := Finset.not_subset.mp missing
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  have price := actual_edge M hu hf hj edges.1 edges.2 miss.1 miss.2 vw
  have eq := pos_three hf hj edges.1 edges.2 miss.1 miss.2 vw
  change area a d f≤g (phi P i)
  rw [←eq,area_three a pa (eq.symm ▸ hf)]
  exact price.cost

theorem one_cluster_at (T : Tariff) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (i : Fin P.size) :
    area a d (P.inside i)+charged T.rate a (outerFace P i)≤13/10+(T.unit:ℝ) := by
  obtain ⟨lo,hi,outer⟩ := outer_paid_at P T.rate T.nonnegative A M hu a pa cycle i
  have inner := one_inner P M hu a pa cycle i
  have paid := T.upper false lo hi
  simp only [term,Bool.false_eq_true,ite_false,one_mul,add_zero] at paid
  unfold charged
  linarith only [inner,outer,paid]

theorem two_cluster_at (T : Tariff) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (i : Fin P.size) (both : P.inside (finRotate P.size i)=P.inside i) :
    area a d (P.inside i)+(charged T.rate a (outerFace P i)+charged T.rate a (outerFace P (finRotate P.size i)))≤
      13/10+2*(T.unit:ℝ) := by
  let j := finRotate P.size i
  let k := finRotate P.size j
  let f := P.inside i
  let x := P.vertices j
  let y := P.vertices k
  let z := P.vertices i
  let m := (phi P i+phi P j)/2
  have h : f∈D.labels.1 := (Finset.mem_filter.mp (P.inside_mem i)).1
  have xm : x∈f := (P.inside_edge i).2
  have ym : y∈f := by
    change y∈P.inside i
    rw [←both]
    exact (P.inside_edge j).2
  have zm : z∈f := (P.inside_edge i).1
  have xy : x≠y := P.vertices.injective.ne (cycle.1 j).1
  have zx : z≠x := P.vertices.injective.ne (cycle.1 i).1
  have zy : z≠y := P.vertices.injective.ne (cycle.1 i).2
  have trueFace := DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual M D.incidences.recurs hu h xm ym zm xy zx.symm zy.symm
  have first := actual_edge M hu h ym zm xm zy.symm xy.symm zx
  have second := actual_edge M hu h zm xm ym zx zy xy
  have central := two_area trueFace first second
  have eq := pos_three h xm ym zm xy zx.symm zy.symm
  have body : area a d f=Geometry.Wheel.WheelTriangleGeometry.triangleArea (p d x) (p d y) (p d z) := by
    rw [←eq];exact area_three a pa (eq.symm ▸ h)
  obtain ⟨l,h1,p1⟩ := outer_paid_at P T.rate T.nonnegative A M hu a pa cycle i
  obtain ⟨l2,h2,p2⟩ := outer_paid_at P T.rate T.nonnegative A M hu a pa cycle j
  have avg := (g_pair ⟨l,h1⟩ ⟨l2,h2⟩).1
  have paid := T.upper true (show 0≤m by dsimp [m];linarith only [l,l2])
    (show m≤Real.pi/2 by dsimp [m];linarith only [h1,h2])
  change Geometry.Wheel.WheelTriangleGeometry.triangleArea (p d x) (p d y) (p d z)≤2*(Real.sin m)^2*factor m at central
  change g (phi P i)+g (phi P j)≤2*g m at avg
  change 2*g m-2*(T.rate:ℝ)*m+2*(Real.sin m)^2*factor m≤13/10+2*(T.unit:ℝ) at paid
  change area a d f+(charged T.rate a (outerFace P i)+charged T.rate a (outerFace P j))≤_
  rw [body]
  dsimp only [charged]
  have fees : 2*(T.rate:ℝ)*m=(T.rate:ℝ)*phi P i+(T.rate:ℝ)*phi P j := by dsimp [m];ring
  linarith only [central,p1,p2,avg,paid,fees]

/-- Partition by the identity of the inner face itself. Each of its selected
outside neighbors is charged once, and the true inner area appears once. -/
theorem cluster_cost_at (T : Tariff) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (f : Finset (Fin n)) (m : f∈onBlock D.labels.1 Q) :
    charged T.rate a f+∑ i∈slots P f,charged T.rate a (outerFace P i)≤13/10+((slots P f).card:ℝ)*T.unit := by
  have h := (Finset.mem_filter.mp m).1
  have noc : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr
    (fun j hj => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp m).2 hj))
  have price : charged T.rate a f=area a d f := by simp [charged,ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp noc]
  rw [price]
  have max := slots_le_two P h cycle
  by_cases zero : (slots P f).card=0
  · rw [Finset.card_eq_zero.mp zero];simpa using DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap a pa M hu h
  by_cases one : (slots P f).card=1
  · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
    have inside := (Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self i : i∈slots P f)).2
    rw [eq,Finset.sum_singleton,Finset.card_singleton, Nat.cast_one,one_mul,←inside]
    exact one_cluster_at P T A M hu a pa cycle i
  · obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (show (slots P f).card=2 by omega)
    have im := (Finset.mem_filter.mp (eq.symm ▸ Finset.mem_insert_self i {j} : i∈slots P f)).2
    have jm := (Finset.mem_filter.mp (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j) : j∈slots P f)).2
    have dirs := adjacent P h cycle ne im jm
    rw [eq];simp only [Finset.sum_insert (by simpa using ne : i∉({j}:Finset (Fin P.size))),
      Finset.sum_singleton,Finset.card_pair ne,Nat.cast_ofNat]
    rcases dirs with ij|ji
    · subst i
      rw [←jm,add_comm (charged T.rate a _) (charged T.rate a _)]
      exact two_cluster_at P T A M hu a pa cycle j (im.trans jm.symm)
    · subst j
      rw [←im]
      exact two_cluster_at P T A M hu a pa cycle i (jm.trans im.symm)


/-- Sum over the actual inside-face assignment of a shell patch.
The radius bound, tariff and shell frame carry no fixed owner count. -/
theorem aggregate_at (T : Tariff) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) :
    (∑ f∈onBlock D.labels.1 Q,area a d f)+(∑ i,charged T.rate a (outerFace P i))≤
      ((onBlock D.labels.1 Q).card:ℝ)*(13/10)+(P.size:ℝ)*T.unit := by
  let C := onBlock D.labels.1 Q
  have payInside (f : Finset (Fin n)) (mem : f∈C) : charged T.rate a f=area a d f := by
    have noc := Finset.disjoint_left.mpr (show ∀ j∈f,j∈positiveOwners d → False from
      fun j h => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp mem).2 h))
    simp [charged,ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp noc]
  have body := Finset.sum_congr rfl payInside
  have value : (∑ f∈C,∑ i∈slots P f,charged T.rate a (outerFace P i))=∑ i,charged T.rate a (outerFace P i) :=
    Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(Finset.univ : Finset (Fin P.size))) => P.inside_mem i) _
  have tally : P.size=∑ f∈C,(slots P f).card := by
    simpa only [slots,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=C) (f:=P.inside) (fun i _ => P.inside_mem i)
  have count : (∑ f∈C,((slots P f).card:ℝ))=(P.size:ℝ) := by exact_mod_cast tally.symm
  have sum := Finset.sum_le_sum (s:=C) (fun f m => cluster_cost_at P T A M hu a pa cycle f m)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,body,value,←Finset.sum_mul,count] at sum
  simpa only [Finset.sum_const,nsmul_eq_mul] using sum

theorem one_cluster (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (i : Fin P.size) :
    area a d (P.inside i)+pay a (outerFace P i)≤13/10+(clusterUnit:ℝ) :=
  one_cluster_at P fifteenTariff A M hu a pa cycle i

theorem two_cluster (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (i : Fin P.size) (both : P.inside (finRotate P.size i)=P.inside i) :
    area a d (P.inside i)+(pay a (outerFace P i)+pay a (outerFace P (finRotate P.size i)))≤
      13/10+2*(clusterUnit:ℝ) :=
  two_cluster_at P fifteenTariff A M hu a pa cycle i both

theorem cluster_cost (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f))
    (cycle : Frame P.size) (f : Finset (Fin n)) (m : f∈onBlock D.labels.1 Q) :
    pay a f+∑ i∈slots P f,pay a (outerFace P i)≤13/10+((slots P f).card:ℝ)*clusterUnit :=
  cluster_cost_at P fifteenTariff A M hu a pa cycle f m


end
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
