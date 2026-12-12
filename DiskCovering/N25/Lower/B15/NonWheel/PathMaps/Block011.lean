module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block011

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2947, r"2mw./kq8%qhy-WLiv)/Tj^7bb00fW(1q1?DMG6T9KvPsi0svGp#ntpBE%g)U=i@n~5-bDvfRPPQq[*ju+UWpUVqhJ2h2_82=wKM=@dPvyhzSG%kmfpM1dC~ahzTBG0Mb@5O#_mhlz_WTFcCc_kP_#6QUXvf/cV+nPz)e!hlpPgucZhj0LzT6R!jtk.[OsQMgZUo3KHj~KuRDUSAR.K1Snt=5^[U)ThyGGeMtZu4e.JDE:IVQ;R[pC@5jO;YCt3f4=3beN)TRz:-aZw)PP6_0$sgIRa;_MMFAlI+t#R6y/ed;)]p]S50.8vn3xiZudP]+0LzW7KqLkBgl_5%M)jlsKuACcU0Vo2TSx,P0$6~4(^XjYU;d.8;Fb7talfrFw1Bqh2;7vg#6ma@NCBYUfEo;#0;?*X7p;3@dfvo.P3%Yk,qe6Q;MMLPkbp,m1d3;=#Den75E3D5YCs1TgaS,&wbN7tBnJWkS*[Z3E+IjH43+mM4CB/T@V*_PZ*o8e@ap$$azF*f,nbVJ7zN*VhL9j;Z^@lwM=Rw5Dq?4=][Jcj?uhqT0XZE#RHOny&*r/EEdmfB1R#ze!,nU,CBXpz]tC/YT8,(2Kxh~mHop_r2oDz=-+(LFL.3=1AQBLMtgppc9E1WUa$x[n@?epzF94AZME3kwCINjwMENL~kv:a-k#CaV(D^eQG(Ky9G-f-VX8NQ6Z:m5H[lJBHsz3~8qyWZm%YzvDkOi&2t]NlmKpH0d05)&B3zqyO5:LuN5;k[PCBG:E@x6whBd8YS+Qm?6m.S!-0sw%0FZ*1m7sOG@a^2=97BIeIi3R@P5CZuCi34O25LYe#7=!$u^B1,~1rZB%Bq$kK,^F%_zJXD4%uHB,d]2L/3IrBt2l)sR4gOpU,]gP[^40C?f7b%RzxBYd+Y:/APzXZ+Kd/Mo/wBcQ3)oAE7w]pFFW?HU4Q:m,m/F#SC(6Wt5E3n*5O5$8krM$S0p2kHq:2JUCEzF0,dY3kM32az8?]Un2KEH@=PJ4@y=5RjP!bRUU[~O&fiwVbGtdX21dB4TkPs6HkC;/Pd7x*:P!bRU13rOxu:m5xAYWj$wTj]i1&__,[dE$g1@h)Jg8&c*$bsL/kpsVg]/pvs5D5qYFh[-O0zv:#5ztTy!5.Fj2515x8K4L2kbnz_bPIxjXTZ1yDf_5g]R^68WI.1m$bz51jbRUfHH0((P!bRVfewN+U/a8gF9tt_b[S%Jl#@=.A.YIqKrp6&7NVK_6!i2jQ$Pf?9R3WTdIC)_J@0fh&-hlEKnB(r02?3i@%_g~Km;W;01]Yp@=9BzKn128!UE6(H5v#F&.=ro[XCw:3lP3!1_L_(RzQRh+^6(gFs%R=O-Cx+/eP!:18jvh$siIK3uU1v60nodq9hyeW,zK?9@ECf0$"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block011
