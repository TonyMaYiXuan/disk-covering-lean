module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
open scoped Classical BigOperators
noncomputable section
variable {g : Fin 9→ℕ} {p : Fin 3} (S : Metric g p) (B : Booking)

def faceValue (t : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh.Tri):=S.volume t+∑v∈t.names,rate (B.w v)*S.corner t v

def edgeValue (j : Fin 18):=rate B.m*S.gap j-S.wedge j-
  (rate (B.w j.val)*S.first j+rate (B.w (after j).val)*S.last j)

private theorem one_face (s : FaceTap) (ht : s.t∈triangles g p) (ok : s.check B.w=true) :
    faceValue S B s.t+foldSum s.terms (cost S.side)≤(s.r.fare:ℝ)/1000000:=by
  obtain ⟨idx,labels,xy,xz,yz,wx,wy,wz⟩:=of_decide_eq_true ok
  have member : s.r∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.bank.val:=List.mem_of_getElem? (by simpa only [faceBank,List.getElem?_toArray] using idx)
  have body:=S.face s.t ht s.x s.y s.z (by rw [labels];simp) (by rw [labels];simp) (by rw [labels];simp) xy xz yz s.r member
  have distinct : s.x∉({s.y,s.z}:Finset ℕ):=by simp [xy,xz]
  rw [faceValue,labels,Finset.sum_insert distinct,Finset.sum_pair yz,wx,wy,wz]
  simp only [FaceTap.terms,foldSum,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [body]

private theorem one_edge (e : EdgeTap) (here : e.j∈live) (ok : e.check B.m B.w=true) :
    edgeValue S B e.j+foldSum e.terms (cost S.side)≤(e.r.bound:ℝ)/1000000:=by
  obtain ⟨idx,cut,xf,yf,m,wx,wy⟩:=of_decide_eq_true ok
  have member : e.r∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.bank.val:=List.mem_of_getElem? (by simpa only [edgeBank,List.getElem?_toArray] using idx)
  have law:=S.edge e.j here e.r member cut
  simp only [edgeValue,EdgeTap.terms,foldSum,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ←m,rate,Int.cast_neg,neg_div,neg_mul]
  cases h:e.rev with
  | false=>
    simp only [EdgeTap.x,EdgeTap.y,h,Bool.false_eq_true,ite_false] at xf yf wx wy
    have pay:=law.1 xf yf
    rw [wx,wy];dsimp only [rate] at pay;linarith only [pay]
  | true=>
    simp only [EdgeTap.x,EdgeTap.y,h,ite_true] at xf yf wx wy
    have pay:=law.2 xf yf
    rw [wx,wy];dsimp only [rate] at pay;linarith only [pay]

private theorem strict {f r : ℤ} (lt : 10000*f<2*r*(if 0≤r then 3141592 else 3141593)) :
    (f:ℝ)/1000000<2*Real.pi*rate r:=by
  by_cases sign : 0≤r
  · rw [ite_eq_left sign] at lt
    have hi : 10000*(f:ℝ)<2*(r:ℝ)*3141592:=by exact_mod_cast lt
    have s : 0≤(r:ℝ):=by exact_mod_cast sign
    have v:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le s
    dsimp only [rate];linarith only [hi,v]
  · rw [ite_eq_right sign] at lt
    have hi : 10000*(f:ℝ)<2*(r:ℝ)*3141593:=by exact_mod_cast lt
    have s : (r:ℝ)≤0:=by exact_mod_cast (le_of_lt (lt_of_not_ge sign))
    have v:=mul_le_mul_of_nonpos_right Real.pi_lt_d6.le s
    dsimp only [rate];linarith only [hi,v]

include S in
theorem impossible (h : B.priced g p=true) : False:=by
  obtain ⟨scope,step⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨pricesF,step⟩:=Bool.and_eq_true_iff.mp step
  obtain ⟨pricesE,step⟩:=Bool.and_eq_true_iff.mp step
  obtain ⟨sides,deficit⟩:=Bool.and_eq_true_iff.mp step
  obtain ⟨nf,fs,ne,es⟩:=of_decide_eq_true scope
  have F:=bounded_sum B.fs (fun s=>faceValue S B s.t+foldSum s.terms (cost S.side))
    (fun s=>(s.r.fare:ℝ)/1000000) (fun s mem=>one_face S B s
      (fs ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,mem,rfl⟩)) (List.all_eq_true.mp pricesF s mem))
  have E:=bounded_sum B.es (fun e=>edgeValue S B e.j+foldSum e.terms (cost S.side))
    (fun e=>(e.r.bound:ℝ)/1000000) (fun e mem=>one_edge S B e
      (es ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,mem,rfl⟩)) (List.all_eq_true.mp pricesE e mem))
  rw [add_sum,mapped_sum B.fs FaceTap.t ⟨nf,fs⟩,fare_sum] at F
  rw [add_sum,mapped_sum B.es EdgeTap.j ⟨ne,es⟩,fare_sum] at E
  have cancellation:=balance_sound B.sides S.side sides
  change foldSum (B.fs.flatMap FaceTap.terms++B.es.flatMap EdgeTap.terms) (cost S.side)=0 at cancellation
  have combine (a b : List Term) : foldSum (a++b) (cost S.side)=foldSum a (cost S.side)+foldSum b (cost S.side):=by
    simp only [foldSum,List.map_append,List.sum_append]
  rw [combine,flat_sum,flat_sum] at cancellation
  have exactTotal:=S.total (rate B.m) (fun i=>rate (B.w i))
  change (∑t∈triangles g p,faceValue S B t)+(∑j∈live,edgeValue S B j)=_ at exactTotal
  have vr : rate B.m+(∑i∈inner,rate (B.w i))=rate B.sumRate:=by
    dsimp only [rate,Booking.sumRate];push_cast;rw [add_div,Finset.sum_div]
  rw [vr] at exactTotal
  have no:=strict (of_decide_eq_true deficit)
  dsimp only [Booking.fare] at no
  push_cast at no
  linarith only [F,E,cancellation,exactTotal,no]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
