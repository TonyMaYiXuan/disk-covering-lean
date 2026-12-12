module

public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B17.K10.Shell
public import DiskCovering.N28.Lower.B17.AnnularDeficit
meta import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B17.K10.Shell
meta import DiskCovering.N28.Lower.B17.AnnularDeficit

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Census
open DiskCovering.N28.Lower.B17.K10.TenShell (at_key blocks keyGroups)
open Root (upperRadius)
open Geometry.Basic (length)

open Classification.ActualCentral Classification.AnnularReading
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

def residualPayload : Exact.Certificate.CompactData.Payload := ⟨712, String.intercalate " " [
    "jr 1121ecf9vom4d44z 1121ecf9vom4d4c2 1121ew20e2i8xq2b 1121ew4rrx7trm7n 1121ew4s5wcphlwz 11259y3smh2mx16b 11259y3smh2mx1de 11259y3smh2myfqq 11259y3smj1o135e 11259y3t0i6jr2uq 11259y6k0bs7qxbn 11259y6keax3gx0z 11259y6kecw4kysz 11259y6kecw4kz02 1125ahqj4uyrg8qb 1125ahqj4uyrhn3n 1125ahqj4uyrhnaq 1125ahqj4uyrj1o2 1125ahqj4uz1ftwz 1125ahqj4uz1h8he 1125ahqj4wxim3oz 1125ahqj4wxskaib 1125ahqj4wxslp2q 1125ahqjiu3n7msz 1125ahqjiw2ec3eb 1125ahqjiw2oaa7n 1125ahqjiw2obokz 1125ahqjiw2obos2 1125ahtaipoca4vn 1125ahtaipocbj8z 1125ahtaipocbjg2 1125ahtaipoccxte 1125ahtaipom9q2b 1125ahtaipomb4mq 1125ahtairn3fzub 1125ahtairnde6nn 1125ahtairndfl0z 1125ahtairndfl82 1125ahtawot804kz 1125ahtawot81iyb 1125ahtawot81j5e 1125ahtawot82xbn 1125ahtawot82xiq 1125ahtawothzprn 1125ahtawoti144z 1125ahtawoti14c2 1125ahtawqrz5zjn 1125ahtawqrz5zqq 1125ahtawqrz7dwz 1125ahtawqrz7e42 1125ahtawqs946cz 1125ahtawqs946k2 1125ahtawqs95kqb 1125ahtawqs95kxe 1125ahtawqs95l4h 1125ahtawqs96z3n 1125ahtawqs96zaq 1125ahtawqs96zht 1125ahtawqsj3rjn 1125ahtawqsj3rqq 1125ahtawqsj5642 1125ahtawsr0a1bn 1125ahtawsr0a1iq 1125ahtawsra88c2 1125ahtawsra9mpe 1125ahtbapx4u62b 1125ahtbapx4u69e 1125ahtbapx4vkfn 1125ahtbapx4vkmq 1125ahtbarvw010z 1125ahtbarvw0182 1125ahtbarw5y81e 1125ahtbarw5zmeq 1125ahw2ajisvf3n 1125ahw2alhjzvoz 1125ahw2alhjzvw2 1125ahw2alhk1a9e 1125ahw2alhty2ib 1125ahw2alhty2pe 1125ahw2alhtzgvn 1125ahw2alhtzh2q 1125ahw2okmpo27n 1125ahw2okmpo2eq 1125ahw2okmppgkz 1125ahw2okmppgs2 1125ahw2omlgtx6b 1125ahw2omlgtxde 1125ahw2omlqs46q 1125ahw2omlqtik2 1125b1d9n8uw290z 1125b1da19yswape 1125b1g113kgw56b 1125b1g115ji075e 1125b1g1f2pcm4vn 1125b1g1f2pcm52q 1125b1g1f2pcnjg2 1125b1g1f2pmlq9e 1125b1g1f4o3qlgz 1125b1g1f4o3qlo2 1125b1g1f4o3s01e 1125b1g1f4odosab 1125b1g1f4odoshe 1125b1g1f4odq6nn 1125b1g1f4odq6uq 1125b1g1f4odrl82 1125b1g1f4onodo2 1125b1g1f6n4ung2 1125b1g1t3t9g6k2 1125b1issxexg10z 1125b1isszdokhmb 1125b1isszdokhte 1125b1isszdolw6q 1125b1isszdyiofn 1125b1isszdyiomq 1125b1isszdyk2sz 1125b1isszdyk302 1125b1isszdylhde 1125b1issze8i9te 1125b1ist1cpojle 1125b1it6yiu8o4z 1125b1it6yiu8oc2 1125b1it6yiua2ib 1125b1it6yiua2pe 1125b1it6yiubh2q 1125b1it6yj489iq 1125b1it6yj49nw2 1125b1it70hlej3n 1125b1it70hlejaq 1125b1it70hlfxo2 1125b1it70hvcpwz 1125b1it70hvcq42 1125b1it70hve4ab 1125b1it70hve4he 11295jsbd9j5gy7n 11295jsbd9j5gyeq 11295jsbd9j5ics2 11295jsbd9jfgjle 11295jv2r48qaucz 11295jv353dm0u2b 11295jv355cd5ann 112963f1vlgix3jn 112963f1vnfa05rn 112963f1vnfa1k4z 112963f1vnfa1kc2 112963f1vnfa2yib 112963f1vnfa2ype 112963f1vnfjzqyb 112963f1vnfk15iq 112963f1vpe160qb 112963f1vpeb47jn 112963f1vpeb5lwz 112963f1vpeb5m42 112963f29mk5rjub 112963f29mk5rk1e 112963f29mkfr582 112963f29oiww0fn 112963f29oiww0mq 112963f29oiwxf02 112963f29oj6u78z 112963f29oj6u7g2 112963f29oj6vlmb 112963f29oj6vlte 112963hsvizz5gkz 112963ht9g63qzoz 112963ht9i4kx9gz 112963ht9i4uu1wz 112963ht9i4uvgab 112963ht9i4uvghe 112963ht9i4uwunn 112963ht9i4uwuuq 112963ht9i54tn3n 112963ht9i54tnaq 112963ht9i54v1gz 112963ht9i54v1o2 112963ht9k3lzwvn 112963ht9k3lzx2q 112963ht9k3m1bg2 112963ht9k3vy3oz 112963ht9k3vy3w2 112963ht9k3vzi2b 112963ht9k3vzi9e 112963htnfazgzeb 112963htnh9qk1mb 112963htnh9qlfzn 112963htnh9qlg6q 112963htnh9qmucz 112963htnh9qmuk2 112963htnha0jmsz 112963htnha0jn02 112963htnha0l16b 112963htnha0l1de 112963htnj8hoi7n 112963htnj8hpwkz 112963htnj8hpws2 112963htnj8hrayb 112963htnj8hrb5e 112963htnj8rmp0z 112963htnj8ro3eb 112963htnj8ro3le 112963htnj8rphrn 112963htnj8rphyq 112963htnj8rqw4z 112963htnj8rqwc2 112963htnj91ma7n 112963htnj91maeq 112963htnj91nokz 112963htnj91nos2 112963htnj91p2yb 112963htnj91p35e 112963htnl78ud6b 112963htnl78udde 112963htnl78vrqq 112963htnl7isjzn 112963htnl7isk6q 112963htnl7itycz 112963htnl7ityk2 112963htnl7ivcxe 112963htnl7sqqsz 112963htnl7sqr02 112963htnl7ss56b 112963htnl7ss5de 112963htnl7stjjn 112963htnl7stjqq 112963hu1gembfoz 112963hu1gembfw2 112963hu1gemcu9e 112963hu1gewb12q 112963hu1iddfwab 112963hu1iddfwhe 112963hu1iddhauq 112963hu1idne33n 112963hu1idne3aq 112963hu1idnfhgz 112963hu1idnfho2 112963hu1idngw1e 112963hu1idxdohe 112963hu1idxf2uq 112963hu1kc4kcvn 112963hu1kc4kd2q 112963hu1kc4lrg2 112963hu1kceijoz 112963hu1kceijw2 112963hu1kcejy2b 112963hu1kcejy9e 112963hu1kcelcmq 112963hu1kcogqib 112963hu1kcogqpe 112963hu1kcoi4vn 112963hu1kcoi52q 112963hu1kcojj8z 112963kkncufpcfn 112963kkncufpcmq 112963kkncufqr02 112963kkncupoxte 112963kknetgteeq 112963kl1bzbfc4z 112963kl1bzbfcc2 112963kl1bzbgqpe 112963kl1bzlexiq 112963kl1dy2jsqb 112963kl1dy2jsxe 112963kl1dy2l73n 112963kl1dy2l7aq 112963kl1dychzjn 112963kl1dychzqq 112963kl1dycjdwz 112963kl1dycje42 112963kl1dyckshe 112963kl1dymhkxe 112963kl1fx3nupe 112963kl1fxdm1iq 112963klfb475bub 112963klfb475c1e 112963klfb476qeq 112963klfb4h4x82 112963klfd2y9sfn 112963klfd2y9smq 112963klfd2yb702 112963klfd387z8z 112963klfd387zg2 112963klfd389dmb 112963klfd389dte 112963klfd38as6q 112963klfd3i7kmq 112963klff1pe90z 112963klff1pe982 112963klff1pfnle 112963klff1zcfub 112963klff1zcg1e 112963klff1zdu7n 112963klff1zdueq 112963klff29amnn 112963klff29amuq 112963klff29c10z 112963klff29c182 112963klff29dfeb 112963kltc83zdiq 112963klte6v3u42 112963klte7520xe 11296n1se1bekroz 11296n1se1bem62b 11296n1se1bem69e 11296n1se1benkfn 11296n1se1benkmq 11296n1se1bokcvn 11296n1se1bolr8z 11296n1se3a5qmnn 11296n1se3afotgz 11296n1se3afq7ub 11296n1ss0gac5rn 11296n1ss2f1gmcz 11296n4jrw0zenub 11296n4jrw0zg27n 11296n4jrw0zg2eq 11296n4jrw0zhgkz 11296n4jrw0zhgs2 11296n4jrw19e90z 11296n4jrw19e982 11296n4jrw19fneb 11296n4jrw19fnle 11296n4jrxzqkisz 11296n4jrxzqkj02 11296n4jrxzqlxde 11296n4jry00ipmb 11296n4jry00ipte 11296n4jry00k3zn 11296n4jry00k46q 11296n4jry0aib02 11296n4k5v5l7v3n 11296n4k5v5v4njn 11296n4k5v5v61wz 11296n4k5v5v6242 11296n4k5v5v7gab 11296n4k5v5v7ghe 11296n4k5v6548qb 11296n4k5v6548xe 11296n4k5v655n3n 11296n4k5v655naq 11296n4k5x4ccboz 11296n4k5x4m944z 11296n4k5x4maiib 11296n4k5x4maipe 11296n4k5x4mbwvn 11296n4k5x4mbx2q 11296n4k5x4w7ayb 11296n4k5x4w8pbn 11296n4k5x4w8piq 11296n4k5x4wa3oz 11296n4k5x4wa3w2 11296n4k5x4wbi2b 11296n4k5x566w4z 11296n4k5x566wc2 11296n4k5x568aib 11296n4k5x568ape 11296n4k5x569ovn 11296n4k5z3dez3n 11296n4k5z3dezaq 11296n4k5z3dgdo2 11296n4k5z3nd5wz 11296n4k5z3nd642 11296n4k5z3nekab 11296n4k5z3nekhe 11296n4k5z3xbcqb 11296n4k5z3xbcxe 11296n4k5z3xcr3n 11296n4k5z3xcraq 11296n4k5z3xe5gz 11296n4kjuaqw1mb 11296n4kjuaqw1te 11296n4kjuaqxg6q 11296n4kjub0vn02 11296n4kjw9i0i7n 11296n4kjw9i0ieq 11296n4kjw9i1wkz 11296n4kjw9i1ws2 11296n4kjw9ryp0z 11296n4kjw9ryp82 11296n4kjw9s03eb 11296n4kjw9s03le 11296n4kjwa1yaeq 11296n4kjy894ysz 11296n4kjy894z02 11296n4kjy896dde 11296n4kjy8j35mb 11296n4kjy8j35te 11296n4kjy8j4jzn 11296n4kjy8j4k6q 11296n4kjy8t1cfn 11296n4kjy8t1cmq 11296n4kjy8t2qsz 11296n4kjy8t456b 11296n4kk07a90s2 11296n7b5qqk9ycz 11296n7b5qqk9yk2 11296n7b5qqkbcqb 11296n7b5qqkbcxe 11296n7b5qqu856b 11296n7b5qqu9jjn 11296n7b5spbeeyb 11296n7b5splclrn 11296n7bjpvfyjoz 11296n7bjpvfzy2b 11296n7bjpvfzy9e 11296n7bjpvg1cfn 11296n7bjpvg1cmq 11296n7bjpvpy4vn 11296n7bjpvpy52q 11296n7bjpvpzj8z 11296n7bjpvpzjg2 11296n7bjru730ab 11296n7bjru74enn 11296n7bjru74euq 11296n7bjru75t0z 11296n7bjru75t82 11296n7bjruh2lgz 11296n7bjruh2lo2 11296n7bjruh3zub 11296n7bjruh401e 11296n7bjruh5e7n 11296n7bjrur0sab 11296n7bjrur0she 11296n7bjrur26nn 11296n7bjrur3l0z 11296n7bjtsy8v8z 11296n7bjtsy8vg2 11296n7bjtsya9mb 11296n7bjtsya9te 11296n7bjtt8722b 11296n7bjtt8729e 11296n7bjtt88gfn 11296n7bjtt88gmq 11296n7bjtti58vn 11296n7bjtti592q 11296n7bjtti6n8z 11296n7bjtti81mb 11296n7bxp0bpxrn 11296n7bxp0bpxyq 11296n7bxp0brc4z 11296n7bxp0lo4kz 11296n7bxqz2szzn 11296n7bxqz2uecz 11296n7bxqz2uek2 11296n7bxqz2vsqb 11296n7bxqz2vsxe 11296n7bxqzcsl6b 11296n7bxqzcslde 11296n7bxqzctzjn 11296n7bxqzctzqq 11296n7bxqzcvdwz 11296n7bxqzmqrzn 11296n7bxqzmqs6q 11296n7bxqzms6cz 11296n7bxqzmtkqb 11296n7bxsxtyuyb 11296n7bxsxtyv5e 11296n7bxsxu09bn 11296n7bxsy3x1rn 11296n7bxsy3x1yq 11296n7bxsy3yg4z 11296n7bxsy3zuib 11296n7bxsydv8kz 11296n7bxsydwmyb 11296n7bxsydy1bn 11296n7bxux513jn 11296n7cbs2zn1gz 11296n7cbs2zn1o2 11296n7cbs2zofub 11296n7cbs39mmnn 11296n7cbu20r38z 11296na3blonoaib 11296na3blonpp2q 11296na3bloxmhbn 11296na3bloxmhiq 11296na3bloxnvoz 11296na3bnnoqxwz 11296na3bnnoqy42 11296na3bnnoscab 11296na3bnnotqnn 11296na3bnnyqj3n 11296na3pmskibzn 11296na3pmsugisz 112976u223rkkjzn 112976u225qbp0kz 112976u225qbp0s2 112976u225qln7eb 112976u225qln7le 112976u225qlolrn 112976u227pct2cz 112976u2g4v7f0ab 112976u2g4v7f0he 112976u2g4vhd73n 112976u2g4vhd7aq 112976u2g4vhelgz 112976u2g4vhfzub 112976u2g6u8hnoz 112976u2g6u8j22b 112976u2g6u8kgfn 112976u2g6uih8vn 112976wttzks8wfn 112976wttzl2738z 112976wttzl28hmb 112976wtu1jtbjub 112976wtu1jtcy7n 112976wtu1jteckz 112976wtu1k3b50z 112976wu80op2xwz 112976wu80oz14qb 112976wu82nq5lbn 112d1p93s6el3prn 112d1p93s6ev1wkz 112d1p93s6ev3ayb 112d1p9465jqrwab 112d28t2iohhzz8z 112d28t2wnmdpyyb 112d28t2wnmnpk4z 112d28t2wpl4ufjn 112d28t2wplesmcz 112d28t2wpleu0qb 112d28t2wrk5yhbn 112d28t3aoqaim2b 112d28t3aoqak0fn 112d28t3aqp1oh0z 112d28vuaibyjv3n 112d28vuaic8jgab 112d28vuakapoboz 112d28vuakappq2b 112d28vuakazmiib 112d28vuakaznwvn 112d28vuam9qqz3n 112d28vuam9qsdgz 112d28vuojflebeb 112d28vuojflfprn 112d28vuojfvci7n 112d28vuojfvdwkz 112d28vuolemgysz 112d28ym2e5g6ecz 112d2siksw834h0z 112d2siksy6u8xmb 112d2siksy7474fn 112d2sil6xbpyxbn 112d2sil6xbzx44z 112d2slcks1astgz 11ttw9sce0v7ohmb 11ttw9sce0v7ohte 11ttw9sce0v7pvzn 11ttw9sce0v7pw6q 11ttw9sce0vhmofn 11ttw9sce2tysy7n 11ttw9sce2u8r50z 11ttw9scs003ehbn 11ttw9scs1yuixwz 11ttw9v3rvksgzeb 11ttw9v3rvksidrn 11ttw9v3rvksidyq 11ttw9v3rvksjs4z 11ttw9v3rvksjsc2 11ttw9v3rvl2gkkz 11ttw9v3rvl2gks2 11ttw9v3rvl2hyyb 11ttw9v3rvl2hz5e 11ttw9v3rxjjmucz 11ttw9v3rxjjmuk2 11ttw9v3rxjjo8xe 11ttw9v3rxjtl16b 11ttw9v3rxjtl1de 11ttw9v3rxjtmfjn 11ttw9v3rxjtmfqq 11ttw9v45upo6z3n 11ttw9v45upo8dgz 11ttw9v45upo8do2 11ttw9v45upo9rub 11ttw9v45upo9s1e 11ttw9v45upy6kab 11ttw9v45upy6khe 11ttw9v45upy7ynn 11ttw9v45upy7yuq 11ttw9v45wofbfoz 11ttw9v45wofcu2b 11ttw9v45wofcu9e 11ttw9v45wofe8fn 11ttw9v45wofe8mq 11ttw9v45wopb0vn 11ttw9v45wopb12q 11ttw9v45wopcf8z 11ttw9v45wopcfg2 11ttw9v45wozam2b 11ttw9v45yngfhgz 11ttw9v45yngfho2 11ttw9v45ynggvub 11ttw9v45ynqf2nn 11ttw9v4jvtb2trn 11ttw9v4jvtb2tyq 11ttw9v4jvtl10kz 11ttw9v4jvtl10s2 11ttw9v4jvtl2eyb 11ttw9v4jxsc5h6b 11ttw9v4jxsc6vjn 11ttw9v4jxsm52cz 11ttw9xvjpf929mb 11ttw9xvjre06q7n 11ttw9xvjrea4x0z 11ttw9xvjrea6beb 11ttw9xvxqivwpwz 11ttw9xvxqj5uwqb 11ttwthua9gx1lbn 11ttwthua9gx2zoz 11ttwthua9gx2zw2 11ttwthua9gx4e2b 11ttwthua9gx4e9e 11ttwthua9h716ib 11ttwthua9h716pe 11ttwthua9h72kvn 11ttwthuabfo7gab 11ttwthuabfy5n3n 11ttwthuo8lsrl0z 11ttwthuo8lsszeb 11ttwthuo8lsszle 11ttwthuo8lsudrn 11ttwthuo8lsudyq 11ttwthuo8m2r67n 11ttwthuo8m2r6eq 11ttwthuo8m2skkz 11ttwthuo8m2sks2 11ttwthuo8m2tz5e 11ttwthuoakjw1mb 11ttwthuoakjxfzn 11ttwthuoakjxg6q 11ttwthuoakjyucz 11ttwthuoakjyuk2 11ttwthuoaktvmsz 11ttwthuoaktvn02 11ttwthuoaktx16b 11ttwthuoaktx1de 11ttwthuoaktyfqq 11ttwthuoal3v7zn 11ttwthuoal3v86q 11ttwthuoal3wmk2 11ttwthuocjl03eb 11ttwthuocjl03le 11ttwthuocjl1hrn 11ttwthuocjl1hyq 11ttwthuocjl2wc2 11ttwthuocjuzokz 11ttwthuocjuzos2 11ttwthv29pfnfoz 11ttwthv29pfnfw2 11ttwthv29pfou2b 11ttwthv29pfou9e 11ttwthv29pplmib 11ttwthv29pplmpe 11ttwthv29ppn0vn 11ttwthv29ppn12q 11ttwthv29ppofg2 11ttwthv29pzl7oz 11ttwthv29pzl7w2 11ttwthv2bogq33n 11ttwthv2bogq3aq 11ttwthv2bogrhgz 11ttwthv2bogrho2 11ttwthv2boqpoab 11ttwthv2boqpohe 11ttwthv2dnhu52q 11ttwtkm23bdmvjn 11ttwtkm23bdmvqq 11ttwtkm23bdo9wz 11ttwtkm23bnl2cz 11ttwtkm25a4rc4z 11ttwtkm25a4rcc2 11ttwtkm25a4sqib 11ttwtkm25a4sqpe 11ttwtkm25aepiyb 11ttwtkm25aepj5e 11ttwtkm25aeqxbn 11ttwtkm25aeqxiq 11ttwtkm25aop44z 11ttwtkm25aop4c2 11ttwtkm2795tzjn 11ttwtkm2795tzqq 11ttwtkm2795vdwz 11ttwtkm2795ve42 11ttwtkm279ftkqb 11ttwtkmg4f0hbub 11ttwtkmg4f0hc1e 11ttwtkmg4f0iq7n 11ttwtkmg4fafinn 11ttwtkmg4fafiuq 11ttwtkmg4fagx0z 11ttwtkmg4fagx82 11ttwtkmg4fkf3ub 11ttwtkmg6e1jz8z 11ttwtkmg6e1ldmb 11ttwtkmg6ebjkfn 11ttwtndu13mf9rn 11ttxd7ckl5afzub 11ttxd7cyibf04kz 11ttxd7cyibf1iyb 11txsf94sxqnb96b 11txsf94sxqnb9de 11txsf94sxqncnjn 11txsf94sxqx9fzn 11txsf94sxqx9g6q 11txsf94sxqxaucz 11txsf94sxqxauk2 11txsf94szpofayb 11txsf956wvszfoz",
    "11txsf956wvt0u2b 11txsf956wvt0u9e 11txsf956ww2z12q 11txsf956yuk5ann 11txsf956yuk5auq 11txsyvvpcqopws2"
  ]⟩
def residual : List Nat := (Exact.Certificate.CompactData.parse residualPayload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def restIndex := lookupIndex id residual
def priceIndex := lookupIndex id keyGroups.flatten
def route (w : List Nat) : Bool :=
  present (keys := keyGroups.flatten) id priceIndex (appendDigits "" w) || present (keys := residual) id restIndex (appendDigits "" w)

theorem rest_count : residual.length = 711 := by native_decide

private theorem slice0 : slice 17 10 0 route = true := by native_decide
private theorem slice1 : slice 17 10 1 route = true := by native_decide
private theorem slice2 : slice 17 10 2 route = true := by native_decide
private theorem slice3 : slice 17 10 3 route = true := by native_decide

private theorem slices : ∀ a ∈ digits,slice 17 10 a route = true := by
  intro a ha
  simp [digits] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

abbrev cut : ℚ := 143/100

private theorem residualKeys : residual.all (present (keys := keyGroups.flatten) id priceIndex) = true := by native_decide

def originalShape {ks : List Nat} (B : Block ks) : Bool :=
  B.rows.all fun r => (present (keys := residual) id restIndex r.key ||
    Classification.AnnularCheck.rowCheck 17 10 .b15 r) && DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck 10 cut r

private theorem shape000 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block000.certified = true := by native_decide
private theorem shape001 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block001.certified = true := by native_decide
private theorem shape002 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block002.certified = true := by native_decide
private theorem shape003 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block003.certified = true := by native_decide
private theorem shape004 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block004.certified = true := by native_decide
private theorem shape005 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block005.certified = true := by native_decide
private theorem shape006 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block006.certified = true := by native_decide
private theorem shape007 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block007.certified = true := by native_decide
private theorem shape008 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block008.certified = true := by native_decide
private theorem shape009 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block009.certified = true := by native_decide
private theorem shape010 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block010.certified = true := by native_decide
private theorem shape011 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block011.certified = true := by native_decide
private theorem shape012 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block012.certified = true := by native_decide
private theorem shape013 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block013.certified = true := by native_decide
private theorem shape014 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block014.certified = true := by native_decide
private theorem shape015 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block015.certified = true := by native_decide
private theorem shape016 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block016.certified = true := by native_decide
private theorem shape017 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block017.certified = true := by native_decide
private theorem shape018 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block018.certified = true := by native_decide
private theorem shape019 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block019.certified = true := by native_decide
private theorem shape020 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block020.certified = true := by native_decide
private theorem shape021 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block021.certified = true := by native_decide
private theorem shape022 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block022.certified = true := by native_decide
private theorem shape023 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block023.certified = true := by native_decide
private theorem shape024 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block024.certified = true := by native_decide
private theorem shape025 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block025.certified = true := by native_decide
private theorem shape026 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block026.certified = true := by native_decide
private theorem shape027 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block027.certified = true := by native_decide
private theorem shape028 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block028.certified = true := by native_decide
private theorem shape029 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block029.certified = true := by native_decide
private theorem shape030 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block030.certified = true := by native_decide
private theorem shape031 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block031.certified = true := by native_decide
private theorem shape032 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block032.certified = true := by native_decide
private theorem shape033 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block033.certified = true := by native_decide
private theorem shape034 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block034.certified = true := by native_decide
private theorem shape035 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block035.certified = true := by native_decide
private theorem shape036 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block036.certified = true := by native_decide
private theorem shape037 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block037.certified = true := by native_decide
private theorem shape038 : originalShape DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Block038.certified = true := by native_decide

private theorem shapes : blocks.Forall (fun b => originalShape b.2 = true) := by
  simp only [blocks,List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007, shape008, shape009, shape010, shape011, shape012, shape013, shape014, shape015, shape016, shape017, shape018, shape019, shape020, shape021, shape022, shape023, shape024, shape025, shape026, shape027, shape028, shape029, shape030, shape031, shape032, shape033, shape034, shape035, shape036, shape037, shape038, True.intro⟩

theorem residual_price (w : Nat) (hw : w∈residual) : w∈keyGroups.flatten :=
  present_mem id priceIndex (List.all_eq_true.mp residualKeys w hw)

theorem row_shape (B) (hB : B∈blocks) (r : Row) (hr : r∈B.2.rows) :
    DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck 10 cut r=true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr)).2

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remaining (hb : C.count=17) (hk : A.rim.size=10)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3)
    : ∃ (rev : Bool) (S : Reading 10 A.rim.size rev), appendDigits "" (word A S) ∈ residual := by
  obtain ⟨rev,S,h⟩ := physical A hb (by decide) hk hQ ho hn hu span
    (by intro h; omega) route slices
  rcases Bool.or_eq_true_iff.mp h with pay | openWord
  · by_cases hit : appendDigits "" (word A S) ∈ residual
    · exact ⟨rev,S,hit⟩
    · obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ (present_mem id priceIndex pay)
      have test := List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1 with left | right
      · exact False.elim (hit (he ▸ present_mem id restIndex left))
      · exact False.elim (Classification.AnnularCheck.excluded_row A S .b15 hb (by decide) hQ ho hn hu.le B.2 r hr right he)
  · exact ⟨rev,S,present_mem id restIndex openWord⟩

/-- Uniform strict central deficit bound from all priced original words, including every residual key. -/
theorem central_deficit (hb : C.count=17) (hk : A.rim.size=10)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (span : ∀ i,A.advance i≤3) :
    DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A < (cut:ℝ)*upperRadius^2 := by
  obtain ⟨rev,S,h⟩ := remaining A hb hk hQ ho hn hu span
  have key := present_mem id priceIndex (List.all_eq_true.mp residualKeys _ h)
  obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ key
  have checked := List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr
  exact DiskCovering.N28.Lower.B17.AnnularDeficit.less_of_row A S hb (by decide) hQ ho hn hu.le span cut B.2 r hr
    (Bool.and_eq_true_iff.mp checked).2 he

end

attribute [irreducible] residualPayload
end DiskCovering.N28.Lower.B17.K10.Shell.TenShell.Census
