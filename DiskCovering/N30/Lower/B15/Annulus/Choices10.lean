module

public import DiskCovering.N30.Lower.B15.Annulus.WordDomain
meta import DiskCovering.N30.Lower.B15.Annulus.WordDomain
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus.Choices10

def payload : Exact.Certificate.CompactStream.Payload := ⟨1453, r"3jtF=0RaoG0]]!i3JC_YL@,b:Vqjx5)(,$inwDsiQ5[;m7z6/2,r67z7x,y-+i%w31OWig9K_(=1VlzKQjir2lO[OF3-Zzx!b92ciy%&GDFSz?BcE7+zL#0(.a713c7q+^V~8T2P)Y$H.iaoq0FLGWa1vxt(Ews-]I~@X]@ub)RUAMJmIj;%!6pz0UvkJ!,H1tmK@)_n85rPm[R1Sv%3LF8TI?$y=#vH14FF!1Ize0=9G_3r6?Fbeb.q)[0f3ngV$ARdf*P1~#w3#l6tHQDYzBjahJUx7t4hQj.F!FMsuXBx=,~x@3/8rp8%:YD[Tpl)F._]Cr7Bbi11M9ty&t]qGbOq8j9dWlXwwu$2FCy;ARrXt$PEJyR/@8;RE6^*(iSPmu:eAY4)@,YlcyY%a!K.xz(4.ZI2[/!FF~G)*rPn?yMWs)V(bat.Xg=FfM%a5lmI)s4GWCn4M:17V2IpHARL1uh2%moi,8ZoCH:OKc[kO~V91-y.X%D^Xt+cN7^k$]66Ux,$SfiZTv#BW0H=8JN^$S5,11wN5F[dAh!EirpOUD&KW3elUmpV?Zi++lA5#X.:@mM7$:KyT20S7QfIJZJJ3)=vDUj=jP9@3mv#o*75z]Q_yF5ooI01PpL:$mZFh&$^8]mfgxd;8AtVZA/-u_F+=C_)Vj(4uoU?r]TO97=n5YrG^7jQ,3K;q%g5FEuoUe5?%w_J!$0%y?XGr/DQRfN8$P%%]q#1$_wF,]CqdOU;RjxZAl(ukxLqZ)n*e0&?-iSK_4;LKzHAcV]y!h.mrkd_refR+;6grHk2ePI%CqX&1rks37UQVY(A8b8DF0l9j;00"⟩

set_option maxRecDepth 100000 in
theorem accepted : choicesOK 10 payload=true := by native_decide

attribute [irreducible] payload
end DiskCovering.N30.Lower.B15.Annulus.Choices10
