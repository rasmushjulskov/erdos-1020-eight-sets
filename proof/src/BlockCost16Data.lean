import ProfileSplit

namespace Erdos1020.Block.At65
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def blocks (x : Fin 65) : Fin 3 :=
  if x.val < 22 then 0 else if x.val < 43 then 1 else 2

theorem ordered : Monotone blocks := by
  intro x y le
  simp only [blocks]
  split_ifs <;> omega

def samples : Packet 65 := [
  (36756,⟨22,23,24,43,25,26,27⟩),
  (4361668,⟨0,22,23,43,44,45,46⟩),
  (1723162,⟨0,1,2,22,23,24,25⟩),
  (2648224,⟨0,1,2,22,43,44,45⟩)]

theorem ready : valid blocks samples = true := by decide +kernel

def key (p : Profile 3) : ℕ := ((p 0)*17+p 1)*17+p 2

def flow0 (v : ℕ) : ℕ :=
  if v < 416 then (if v < 144 then (if v < 112 then (if v < 96 then (if v = 80 then 2392978055342322 else 0) else (if v = 96 then 5910309952519089 else 0)) else (if v < 128 then (if v = 112 then 11370584389975432 else 0) else (if v = 128 then 13815580398397178 else 0))) else (if v < 272 then (if v < 160 then (if v = 144 then 10060773828281810 else 0) else (if v = 160 then 1151686838480562 else 0)) else (if v < 384 then (if v = 272 then 20349000000 else 0) else (if v < 400 then (if v = 384 then 131257634264532544 else 0) else (if v = 400 then 117705553850917248 else 0))))) else (if v < 1216 then (if v < 688 then (if v < 672 then (if v = 416 then 95501379203560320 else 0) else (if v = 672 then 771481781838735488 else 0)) else (if v < 976 then (if v = 688 then 216761780441749920 else 0) else (if v = 976 then 1257011227133160960 else 0))) else (if v < 1264 then (if v < 1232 then (if v = 1216 then 395565597814039104 else 0) else (if v = 1232 then 205758354002353280 else 0)) else (if v < 1520 then (if v = 1264 then 160308795322327488 else 0) else (if v < 2336 then (if v = 1520 then 129918745103687024 else 0) else (if v = 2336 then 11158593608147606 else 0)))))

def flow1 (v : ℕ) : ℕ :=
  if v < 752 then (if v < 432 then (if v < 224 then (if v < 160 then (if v < 48 then (if v < 32 then (if v = 16 then 72618466070 else 0) else (if v = 32 then 2978405853915 else 0)) else (if v < 64 then (if v = 48 then 49999877091491 else 0) else (if v = 64 then 446184073646157 else 0))) else (if v < 192 then (if v < 176 then (if v = 160 then 2309278399426350 else 0) else (if v = 176 then 1753844523672650 else 0)) else (if v < 208 then (if v = 192 then 636246275119671 else 0) else (if v = 208 then 131808128758811 else 0)))) else (if v < 336 then (if v < 304 then (if v < 240 then (if v = 224 then 15306985025118 else 0) else (if v = 240 then 758800470380 else 0)) else (if v < 320 then (if v = 304 then 2767226723739 else 0) else (if v = 320 then 94399633391116 else 0))) else (if v < 368 then (if v < 352 then (if v = 336 then 1275239800801536 else 0) else (if v = 352 then 11557531504218830 else 0)) else (if v < 416 then (if v = 368 then 48000024296336376 else 0) else (if v = 416 then 2421882287923809 else 0))))) else (if v < 608 then (if v < 496 then (if v < 464 then (if v < 448 then (if v = 432 then 37107898939937560 else 0) else (if v = 448 then 28364677924161272 else 0)) else (if v < 480 then (if v = 464 then 11520075756527014 else 0) else (if v = 480 then 2774842004467804 else 0))) else (if v < 528 then (if v < 512 then (if v = 496 then 387953056941158 else 0) else (if v = 512 then 28264475226934 else 0)) else (if v < 592 then (if v = 528 then 738563356000 else 0) else (if v = 592 then 41686244228077 else 0)))) else (if v < 688 then (if v < 640 then (if v < 624 then (if v = 608 then 1130806381615357 else 0) else (if v = 624 then 12154154065463588 else 0)) else (if v < 656 then (if v = 640 then 69294038118213088 else 0) else (if v = 656 then 368124171074084992 else 0))) else (if v < 720 then (if v < 704 then (if v = 688 then 147193059651874624 else 0) else (if v = 704 then 241205378374145152 else 0)) else (if v < 736 then (if v = 720 then 173751265618327136 else 0) else (if v = 736 then 74892350353143984 else 0)))))) else (if v < 1072 then (if v < 944 then (if v < 880 then (if v < 784 then (if v < 768 then (if v = 752 then 20155530274709396 else 0) else (if v = 768 then 3278200273645706 else 0)) else (if v < 800 then (if v = 784 then 288793394957049 else 0) else (if v = 800 then 10263856822265 else 0))) else (if v < 912 then (if v < 896 then (if v = 880 then 313348510512784 else 0) else (if v = 896 then 6691774729587261 else 0)) else (if v < 928 then (if v = 912 then 56002113877216376 else 0) else (if v = 928 then 244020648709621472 else 0)))) else (if v < 1008 then (if v < 976 then (if v < 960 then (if v = 944 then 1391503147059311360 else 0) else (if v = 960 then 1966254297567489280 else 0)) else (if v < 992 then (if v = 976 then 739825382799834240 else 0) else (if v = 992 then 469054342946050880 else 0))) else (if v < 1040 then (if v < 1024 then (if v = 1008 then 189541528296348064 else 0) else (if v = 1024 then 50226334430281736 else 0)) else (if v < 1056 then (if v = 1040 then 8770839916441019 else 0) else (if v = 1056 then 928007178829449 else 0))))) else (if v < 1488 then (if v < 1248 then (if v < 1184 then (if v < 1168 then (if v = 1072 then 43378913610455 else 0) else (if v = 1168 then 1300214048241104 else 0)) else (if v < 1200 then (if v = 1184 then 21275181886720788 else 0) else (if v = 1200 then 131525436711198000 else 0))) else (if v < 1456 then (if v < 1264 then (if v = 1248 then 1022931563511175040 else 0) else (if v = 1264 then 320775461519684416 else 0)) else (if v < 1472 then (if v = 1456 then 3063589006340473 else 0) else (if v = 1472 then 36045204369273800 else 0)))) else (if v < 1760 then (if v < 1520 then (if v < 1504 then (if v = 1488 then 537522490708143808 else 0) else (if v = 1504 then 783260236498736512 else 0)) else (if v < 1744 then (if v = 1520 then 306257418891212416 else 0) else (if v = 1744 then 3959375487279302 else 0))) else (if v < 2032 then (if v < 1776 then (if v = 1760 then 28281708344117692 else 0) else (if v = 1776 then 31830063294210976 else 0)) else (if v < 2048 then (if v = 2032 then 2445761174357413 else 0) else (if v = 2048 then 6171826698543903 else 0))))))

def routing (i : Fin 2) (p : Profile 3) : ℕ :=
  if i.val = 0 then flow0 (key p) else flow1 (key p)

theorem base_price : price samples * 47996719625093 = 420922111735336842330 := by decide +kernel

def fee := excess blocks samples routing 1000000

end Erdos1020.Block.At65
#print axioms Erdos1020.Block.At65.ready
