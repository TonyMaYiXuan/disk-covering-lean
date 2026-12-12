module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Capacity
public import DiskCovering.N30.Lower.Classification.EighteenEar.Domain
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar
open TwoFan.Prices.Radial
open scoped BigOperators Classical
noncomputable section

private theorem role0 (D : Domain 0)
    : False := by
  let e : Fin 9→Fin 9:=![0,1,2,3,4,5,6,7,8]
  apply Rows.nine_distinct (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have u:=D.tip_cap
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=0:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=2:=rfl
    have e3 : e 3=3:=rfl
    have e4 : e 4=4:=rfl
    have e5 : e 5=5:=rfl
    have e6 : e 6=6:=rfl
    have e7 : e 7=7:=rfl
    have e8 : e 8=8:=rfl
    simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8]
    linarith only [D.turn,q,u,h1,h2,h3,h4,h5,h6]

private theorem role1 (D : Domain 2)
    : False := by
  let e : Fin 6→Fin 9:=![1,3,4,5,6,7]
  apply Rows.chain_repeat_0 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 2 1 (by decide +kernel)
    have rr : D.g 1≤2*halfChord 0 1 (D.a 1):=D.repeated_gap (by decide)
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=1:=rfl
    have e1 : e 1=3:=rfl
    have e2 : e 2=4:=rfl
    have e3 : e 3=5:=rfl
    have e4 : e 4=6:=rfl
    have e5 : e 5=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h2 h3 h4 h5 h6 ⊢
    linarith only [D.turn,q,rr,h2,h3,h4,h5,h6]

private theorem role2 (D : Domain 3)
    : False := by
  let e : Fin 6→Fin 9:=![2,1,4,5,6,7]
  apply Rows.chain_repeat_1 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 3 2 (by decide +kernel)
    have rr : D.g 2≤2*halfChord 0 1 (D.a 2):=D.repeated_gap (by decide)
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=2:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=4:=rfl
    have e3 : e 3=5:=rfl
    have e4 : e 4=6:=rfl
    have e5 : e 5=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h1 h3 h4 h5 h6 ⊢
    linarith only [D.turn,q,rr,h1,h3,h4,h5,h6]

private theorem role3 (D : Domain 4)
    : False := by
  let e : Fin 6→Fin 9:=![3,1,2,5,6,7]
  apply Rows.chain_repeat_2 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 4 3 (by decide +kernel)
    have rr : D.g 3≤2*halfChord 0 1 (D.a 3):=D.repeated_gap (by decide)
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=3:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=2:=rfl
    have e3 : e 3=5:=rfl
    have e4 : e 4=6:=rfl
    have e5 : e 5=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h1 h2 h4 h5 h6 ⊢
    linarith only [D.turn,q,rr,h1,h2,h4,h5,h6]

private theorem role4 (D : Domain 5)
    : False := by
  let e : Fin 6→Fin 9:=![4,1,2,3,6,7]
  apply Rows.chain_repeat_3 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 5 4 (by decide +kernel)
    have rr : D.g 4≤2*halfChord 0 1 (D.a 4):=D.repeated_gap (by decide)
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=4:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=2:=rfl
    have e3 : e 3=3:=rfl
    have e4 : e 4=6:=rfl
    have e5 : e 5=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h1 h2 h3 h5 h6 ⊢
    linarith only [D.turn,q,rr,h1,h2,h3,h5,h6]

private theorem role5 (D : Domain 6)
    : False := by
  let e : Fin 6→Fin 9:=![5,1,2,3,4,7]
  apply Rows.chain_repeat_4 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 6 5 (by decide +kernel)
    have rr : D.g 5≤2*halfChord 0 1 (D.a 5):=D.repeated_gap (by decide)
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=5:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=2:=rfl
    have e3 : e 3=3:=rfl
    have e4 : e 4=4:=rfl
    have e5 : e 5=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h1 h2 h3 h4 h6 ⊢
    linarith only [D.turn,q,rr,h1,h2,h3,h4,h6]

private theorem role6 (D : Domain 7)
    : False := by
  let e : Fin 6→Fin 9:=![6,1,2,3,4,5]
  apply Rows.chain_repeat_5 (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have same:=D.same 7 6 (by decide +kernel)
    have rr : D.g 6≤2*halfChord 0 1 (D.a 6):=D.repeated_gap (by decide)
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have e0 : e 0=6:=rfl
    have e1 : e 1=1:=rfl
    have e2 : e 2=2:=rfl
    have e3 : e 3=3:=rfl
    have e4 : e 4=4:=rfl
    have e5 : e 5=5:=rfl
    simp only [e0,e1,e2,e3,e4,e5]
    simp only [same] at q h1 h2 h3 h4 h5 ⊢
    linarith only [D.turn,q,rr,h1,h2,h3,h4,h5]

private theorem role7 (D : Domain 1)
    (wide : D.g 1≤halfChord 0.98 1 (D.a 1)+halfChord 1 1 (D.a 2) ∧
      D.closing≤halfChord 1 2 (D.a 7)+halfChord 0.98 2 (D.a 1))
    : False := by
  let e : Fin 7→Fin 9:=![1,2,3,4,5,6,7]
  apply Rows.ear_end_radial_large (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=1:=rfl
    have e1 : e 1=2:=rfl
    have e2 : e 2=3:=rfl
    have e3 : e 3=4:=rfl
    have e4 : e 4=5:=rfl
    have e5 : e 5=6:=rfl
    have e6 : e 6=7:=rfl
    simp only [e0,e1,e2,e3,e4,e5,e6]
    linarith only [D.turn,q,wide.1,wide.2,h2,h3,h4,h5,h6]

private theorem role8 (D : Domain 8)
    (wide : D.g 6≤halfChord 0.98 1 (D.a 7)+halfChord 1 1 (D.a 6) ∧
      D.closing≤halfChord 1 2 (D.a 1)+halfChord 0.98 2 (D.a 7))
    : False := by
  let e : Fin 7→Fin 9:=![7,6,5,4,3,2,1]
  apply Rows.ear_end_radial_large (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have e0 : e 0=7:=rfl
    have e1 : e 1=6:=rfl
    have e2 : e 2=5:=rfl
    have e3 : e 3=4:=rfl
    have e4 : e 4=3:=rfl
    have e5 : e 5=2:=rfl
    have e6 : e 6=1:=rfl
    simp only [e0,e1,e2,e3,e4,e5,e6]
    linarith only [D.turn,q,wide.1,wide.2,h1,h2,h3,h4,h5]

private theorem role9 (D : Domain 1)
    (near : D.closing≤halfChord 1 1 (D.a 7)+halfChord 1 1 (D.a 8)+
      halfChord 1 1.5 (D.a 8)+halfChord 0 1.5 (D.a 1)+0.066)
    : False := by
  let e : Fin 8→Fin 9:=![1,2,3,4,5,6,7,8]
  apply Rows.ear_end_radial_small (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=1:=rfl
    have e1 : e 1=2:=rfl
    have e2 : e 2=3:=rfl
    have e3 : e 3=4:=rfl
    have e4 : e 4=5:=rfl
    have e5 : e 5=6:=rfl
    have e6 : e 6=7:=rfl
    have e7 : e 7=8:=rfl
    simp only [e0,e1,e2,e3,e4,e5,e6,e7]
    linarith only [D.turn,q,near,h1,h2,h3,h4,h5,h6]

private theorem role10 (D : Domain 8)
    (near : D.closing≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 0)+
      halfChord 1 1.5 (D.a 0)+halfChord 0 1.5 (D.a 7)+0.066)
    : False := by
  let e : Fin 8→Fin 9:=![7,6,5,4,3,2,1,0]
  apply Rows.ear_end_radial_small (fun i=>D.a (e i)) (fun i=>D.aperture _)
  · have h:=D.funds e (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have q:=D.seal
    have h1 : D.g 1≤halfChord 1 1 (D.a 1)+halfChord 1 1 (D.a 2):=D.short 1
    have h2 : D.g 2≤halfChord 1 1 (D.a 2)+halfChord 1 1 (D.a 3):=D.short 2
    have h3 : D.g 3≤halfChord 1 1 (D.a 3)+halfChord 1 1 (D.a 4):=D.short 3
    have h4 : D.g 4≤halfChord 1 1 (D.a 4)+halfChord 1 1 (D.a 5):=D.short 4
    have h5 : D.g 5≤halfChord 1 1 (D.a 5)+halfChord 1 1 (D.a 6):=D.short 5
    have h6 : D.g 6≤halfChord 1 1 (D.a 6)+halfChord 1 1 (D.a 7):=D.short 6
    have e0 : e 0=7:=rfl
    have e1 : e 1=6:=rfl
    have e2 : e 2=5:=rfl
    have e3 : e 3=4:=rfl
    have e4 : e 4=3:=rfl
    have e5 : e 5=2:=rfl
    have e6 : e 6=1:=rfl
    have e7 : e 7=0:=rfl
    simp only [e0,e1,e2,e3,e4,e5,e6,e7]
    linarith only [D.turn,q,near,h1,h2,h3,h4,h5,h6]

theorem domain_excluded {r : Fin 10} (D : Domain r) : False := by
  fin_cases r
  · exact role0 D
  · rcases D.left rfl with h|h
    · exact role7 D h
    · exact role9 D h
  · exact role1 D
  · exact role2 D
  · exact role3 D
  · exact role4 D
  · exact role5 D
  · exact role6 D
  · rcases D.right rfl with h|h
    · exact role8 D h
    · exact role10 D h
  · exact D.ear_owner rfl

end
end DiskCovering.N30.Lower.Classification.EighteenEar
