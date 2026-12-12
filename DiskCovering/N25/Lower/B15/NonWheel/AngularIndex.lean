module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.AngularTicket

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase

private def angularPayload : DiskCovering.Exact.Certificate.CompactData.Payload := ⟨49664, "!95cE0xiPqAEEBAQFBQUGBgYGBgYHBwcGBwcHBwgHCAcIBwcKAAsKCQoHCQkMCAoICwoLCAkKCgsLCQkLCgwKCAwJCgoMCQwHCgkKBwoJDAoICgkKDAoJCQsJCwoKCgwLCwwLDAALCwoAAAwACQoMAAAKCQwAAAwJDAwMAAAMDAAMDAsIAAwMDAgICAoJCQgKCQkICAgJCAsHCAgLCAoHCAgKCAkHCAgJCAoHCAgJCAgHCQcLCAgICwcKCAcICQcJCAkHCQgIBwsJDAgIBwoICQgICAwJCgcJCQoICggKCAsJCgcLCQkICAgJCAAICQgKCQsICQkKCAoJCwcKCQkICQkLCAgJCwkKAKwR8wg8cPLDdAAf5hYCEgQ2oTRDwiEMkUe6qRDGIPPDTIO4IVxgAMwg6QhfmD-0IhgwiC-O59dDLYpbML4fuWhB-f-jtCGOO7wE_wfjuh_25whbDBHMMGaaSM04B5msQaRs0eCcMQakrBYIy90Vimz_Duv6qoZwhUmyShGAPRzxDUNqFrGDSHvj4Vg0WVgboJIpvx5IzSxjBVlljjLhlryDQVAD8lsYMY94bNbBfFziq2gS1r9LSe8wdgy9db-v72_CuG_HMHytYbYsQgD_zSL-mrN2xvjBlF0ByjfhuTYJQk_cHGEAAPtxRgl_x2BljGIAhjhDaDqmmm6Zw1S0DXSsocBWArkqgAB5uoPhKzMHUHTNmMtAa1e_ZSkgDGHENVFYnqz1aAtDSzzVopdpTKRqoZ-2zVhD6H-NWOUOqMog0CqjRTTCmGtzZSgAAUtgWiN4QYIzjQ15xW62orVJgGmNibwDCZTE8JASjVzKcnBNTqXyIrH8i_B_hMGSWaV0bJNDSAK4ohdMeGz7aWegIBtNfNUkm7C1mjgoqDb780goZrY4XJSHEhaMazaarTuHAL8sE8srltKY0mYXiVS3ktpSmA3itcRmz39MrwhmICJzymIW5zm8NGnmJiCtmfPKYhLvr6CSJiC1mXzFMQV-5TmIKHPJzEEEtP4FvfFHNaYqFLM4Vx2MtqtjnvDdRq2y2oH5aKpcsk6eW1KY1Ty2v3oyUsu2xVNcJoGIpoMTmshKnbXzS0YZ7-mV-U2W1WluLw3BY7p8tqXOOvDn0ph4R0Q58rA9HDnw6CsxBdpsnDn_KxlJZQG_QYwWoSUoLa6byD47buM-lx2cOf-AY70L_8Ud6UZbyI70vCq6jvSulER3qkxIIKd2Ud60nJaA5qdOnQx3q1oiKXQRajHelDWVjvWUhWcnBNU7iO9LnLqx3rSWrmqSTQFNhHet7dXQRGNKREQ2jvdin1EtU4XiU1WqSlKSU7FLjFHe_IVRROM5r1j1FF7Wc1e1FEtJSgtpLZPOa_wPMR9CvR2fCHTavch6502vILIe7DTalWrK9HZlYK_MWm1LJO602pRkmem1n8RSarVJSEpKdil758h6poJhwU_TsqIrZCOzSKdJAdxF2VlRNLpbQGwXmrsdmkKSqra7VlIXqlIpTuOPZpCx1VezSFgLep2aTxrlXtpaSAgGqVsREk14jZWVE1iJxjZ6UVTWZ2VF4-arlJVaQYilonKTkJWaXDRmZB-zSddbr7PyYS5QFnPuvygquoS92XM2_KKEu66-zRCXKwPRwlw6DuEuWMozhLlJSRCXA_ynhL_S4j7XjDZ7tSqOGifjjL25Z7R1Z7spKnGGwfhFY4Pi3A2D8MTDHS9YoB_2Dq0k_gHCucxEsueDvzzPfUyvKNjo6ozaWyPjo2k2lLAP0TTaX4RgruJtL1jwV6wZtKWAfomm0tYvotfZl74s1fZV78pSrmXvlJK94arTzqVLVUCZySl75lEV0Bp1-02u9qFiv3aTiDL3zfgqzit1tZLTQvXv6CqWmJ4yAlG0Uq1H5a9-15yUk18pZo8KItA4r37LQVjGzEoaudS_bxlJZWycZGImElLLR30SD9g_HLt-t8A5_AUrlbou0xq-f51e_K_V8ivfhznd7uwuU-7SKdNIMxW7LP4DTPX0BrV7xahr37WGpFLJSykU9kOLty1Elc6lDho7tIUFD6vfhVL5_AZWy2apJNpPa32W-EvIWjG76laoxe7tLNRJQjP4De3TnHlKVKUhPmmz-B7yMd6FujGdOK9-tlHnF4DOM6lKCf8uO9LpH29rvyymjqV_d5VolLKtng0KAJJ_C41G8RLwN-3QWDhn7dMr-xPp7P2PjRvNf8_t_Gh4AAEk4Y08EJyGnan-Gf91XHRykqyqH7BgL7Kr9kD5x6yqHhH4VN9Q5rXxOFTBaMcKmCT8hv1bWsXvJ-PR8R_y2XN2_WVxt91vQvMEbJevX57O9zh5S93lja8D55g-1e4I3ZfPMHaXuCPEH55g7S9wRKAfnje4IlgHYvcEQl2p8-l3OvhiWMd1r4Y3ZcWIT3Xwx98eLELsjr4YlgnodfDHjn4sQv0q5GKP2DpteIXJ39kfXwx4h-ldj3VcjFHlJaMwfYg5A7zRmCzg5A-1ozBKSf9ZaMweUlVev7GjMHeZ0MmejMH2s6GRST8JGdDL6FfmxR_QivtS-oYS_iV9qQWjFfaknCX5B6-1LlnqP9LVvcZA2S-jVF11r-tL_K7iFdlj2RbTFjkWIfmjixy_Ff1pcC7iEWAfomu4hXHjd6YPEd5dePe8bX65cs-nS_UMJfn0N7nk0ANA90XUdM97_PBftACtPYG1J9H_Tb3n6wAEgwJ2D9ILwwIgP0gALljKc_fV3vFf-rcT7QJQ1J8881E0XFa_OGgKP-U-G_agABaGAItF9ZvIp34XSIOycU78gnJ3E8n4PQbgABKMAQTNv7KK627UAAIBgCSvRsdr0DgEZPz3GtTkEbc4vi-oy-E1ihXkdsSsHTHFelbulffQp4XV-eQx3EbRXqjxkJZ7nWdvbVBYDtn-ZhXujbIaZJwjGCA7Rbo2MZKWQcN4AYimM7CMcNPZRh9tlhp8xZLNc37t7zVg8DbuI8nw-YVdQIyscWgSTRXVi6wUZDNx_LzG8t3GNYPK53mO1-88agABJSAJH_58lbvJ5rHGH-PTFOdPFot2e9_7nTymMe8NDT_cw0q3gaLq_SyU4bnbIzh708HcZ_uYWsT1Z610jt9MWgRS1Z_Jb5b3AGsL7J4sE6et7xFeJfoTuEBpIqU3N1uGTnQEA1nL25QVU7T5CAmvbv9percvE-r8ZHDqN17jcfzQThpT4SjdhzZu4JrR1Wz_aY93plQ5fneN0jhlOggGCA8kmiOg6CKz7TaO8KK7c8pGxqqAIzoJJ8J3MdxjynQW25tFNyy-tGE82GGhPCeFwZ-1HCeeTIQ1AIJrR1UvMRj6WVHgI8XNbhANOcwZ-SaI6hu9VH09UnHM86ey28Y1S6gO9FwCtxmk11HXDeS58JJ0dJ4p0HWm7k_Efmo_WVZQ0WAgAtRrKH3B-FFJ11mLOhbU-aXIcWlCAfKp3dhHUynnKVsnKv7-oQavq9j7pBYK4zPcS3wSUdqnHbn3st8xEoNtLfMum5lCAXiNfbedivp7EPw3cUqd5Kd6D39Xm-RjvqOo-sjhluvEuaFvAPVuoJrN0F8x1NjSXFCU53SZb5xhPAielbfa9NlySzHxBdNsVSvGGj0jbzJfbydcCQSk_4z3HHk-bvbRG5-j0WfM-5tv3-i4-TYe8Je4bmLFaUHrSVlsF3JUgvGf5NorcDhLI4yPU5qyQRSD2OYtsKjiiio3Tbnvj3NACP_usSODugvGPdLcZD44BfI5ZeJz3xADHxPvHyXYW7wMA9TQQ3kg-o7wXkqgZ76mV-ZHXY648lDuLvFbtDBf-_G-DAuyzGOOMx9-kcxh1kviC_4w4H3eEM1ij-J8z_vcK_72SOSOI-CV6WU69NlUJ_TPdUa5EcsiaT0fVr3wAxAfAG87rsAqC7jtjbUdQ-AOYM52jx_9eN5YBSWnlgH36lA"⟩

private def angularValues : Array Int := (DiskCovering.Exact.Certificate.PackedData.decode angularPayload).getD #[]

@[no_expose] def angularTicket (w : Word) (t : Core) : Option AngularTicket := do
  let mask := (List.finRange 9).foldl (fun n i=>if w i=0 then n else n+2^(K9.Core.NineCore.Frame.turn t.frame i.val)) 0
  let code := (angularValues.getD (512*t.number.val+mask) 0).toNat
  if code=0 then none else
    let k := (code-1)/18
    let q := K9.Exterior.NineExterior.WordTest.shellFrame (code-1)
    let r := K9.Core.NineCore.Frame.inv t.frame
    let frame := joinMap ⟨r.1,r.2⟩ q
    if a : k<14 then some ⟨.support ⟨k,a⟩,frame⟩
    else if b : k<71 then some ⟨.short ⟨k-14,by omega⟩,frame⟩
    else if c : k<94 then some ⟨.endpoint ⟨k-71,by omega⟩,frame⟩ else none

/-- Test just the original pocket and owner equalities used by the selected price. -/
def angleCutFaces (w : Word) (t : Core) (fs : Finset (Finset Nat)) : Bool :=
  match angularTicket w t with
  | none=>false
  | some ticket=>angleCheckFaces w fs ticket

def angleCut (w : Word) (t : Core) : Bool := angleCutFaces w t t.faces

theorem Source.angle_allowed {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (S : Source C D P hB) :
    angleCut (FaceWindows.W C D P hB S.map S.reversed) S.core=false := by
  cases h : angularTicket (FaceWindows.W C D P hB S.map S.reversed) S.core with
  | none => simp only [angleCut,angleCutFaces,h]
  | some t =>
    simp only [angleCut,angleCutFaces,h]
    change angleCheck (FaceWindows.W C D P hB S.map S.reversed) S.core t=false
    cases bad : angleCheck (FaceWindows.W C D P hB S.map S.reversed) S.core t
    · rfl
    · exact (Source.angle_impossible C D P hB S t bad).elim

end DiskCovering.N25.Lower.B15.NonWheel
