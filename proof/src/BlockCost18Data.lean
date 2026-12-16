import ProfileSplit

namespace Erdos1020.Block.At73
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def blocks (x : Fin 73) : Fin 3 :=
  if x.val < 24 then 0 else if x.val < 49 then 1 else 2

theorem ordered : Monotone blocks := by
  intro x y le
  simp only [blocks]
  split_ifs <;> omega

def samples : Packet 73 := [
  (127380,⟨24,25,26,49,50,51,52⟩),
  (4366450,⟨0,24,25,49,50,51,52⟩),
  (1792528,⟨0,1,2,24,25,26,27⟩),
  (2528481,⟨0,1,2,24,49,50,51⟩)]

theorem ready : valid blocks samples = true := by decide +kernel

def key (p : Profile 3) : ℕ := ((p 0)*19+p 1)*19+p 2

def flow0 (v : ℕ) : ℕ :=
  if v < 504 then (if v < 180 then (if v < 144 then (if v < 126 then (if v = 108 then 80518282040827424 else 0) else (if v = 126 then 192436191389011616 else 0)) else (if v < 162 then (if v = 144 then 387110038880319424 else 0) else (if v = 162 then 522073261251662400 else 0))) else (if v < 342 then (if v < 198 then (if v = 180 then 458405345625418624 else 0) else (if v = 198 then 190349993583479936 else 0)) else (if v < 468 then (if v = 342 then 480700000000 else 0) else (if v < 486 then (if v = 468 then 1772775443497243392 else 0) else (if v = 486 then 3087909057411150848 else 0))))) else (if v < 1188 then (if v < 540 then (if v < 522 then (if v = 504 then 4749315427405569024 else 0) else (if v = 522 then 4681104209683722240 else 0)) else (if v < 864 then (if v = 540 then 1532922080764403968 else 0) else (if v < 900 then (if v = 864 then 52556276824503951360 else 0) else (if v = 900 then 738983647935072000 else 0)))) else (if v < 1584 then (if v < 1224 then (if v = 1188 then 34195439362801229824 else 0) else (if v = 1224 then 52194806449558388736 else 0)) else (if v < 1908 then (if v = 1584 then 72076951737414467584 else 0) else (if v < 1926 then (if v = 1908 then 1359213454403967232 else 0) else (if v = 1926 then 23670584975829262336 else 0)))))

def flow1 (v : ℕ) : ℕ :=
  if v < 990 then (if v < 576 then (if v < 270 then (if v < 90 then (if v < 54 then (if v < 36 then (if v = 18 then 134596000000 else 0) else (if v = 36 then 8787196000000 else 0)) else (if v < 72 then (if v = 54 then 176479318714993 else 0) else (if v = 72 then 2161105480228205 else 0))) else (if v < 216 then (if v < 198 then (if v = 90 then 16304875586037214 else 0) else (if v = 198 then 45243994353713368 else 0)) else (if v < 234 then (if v = 216 then 81686571009185728 else 0) else (if v < 252 then (if v = 234 then 43977211589155080 else 0) else (if v = 252 then 13539201126488168 else 0))))) else (if v < 414 then (if v < 306 then (if v < 288 then (if v = 270 then 2546350041302336 else 0) else (if v = 288 then 281085607279852 else 0)) else (if v < 378 then (if v = 306 then 13094311104849 else 0) else (if v < 396 then (if v = 378 then 8306496000000 else 0) else (if v = 396 then 311748521313841 else 0)))) else (if v < 450 then (if v < 432 then (if v = 414 then 5838256060372446 else 0) else (if v = 432 then 59321078664972480 else 0)) else (if v < 540 then (if v = 450 then 448917477768167872 else 0) else (if v < 558 then (if v = 540 then 1055633972989091968 else 0) else (if v = 558 then 1375583032077472768 else 0)))))) else (if v < 792 then (if v < 648 then (if v < 612 then (if v < 594 then (if v = 576 then 775646467512321792 else 0) else (if v = 594 then 263572996458819936 else 0)) else (if v < 630 then (if v = 612 then 56153746321060112 else 0) else (if v = 630 then 7237141033655383 else 0))) else (if v < 738 then (if v < 666 then (if v = 648 then 505139586006474 else 0) else (if v = 666 then 12613611104849 else 0)) else (if v < 756 then (if v = 738 then 130218401294031 else 0) else (if v < 774 then (if v = 756 then 4944874490221492 else 0) else (if v = 774 then 75763835376606288 else 0))))) else (if v < 900 then (if v < 828 then (if v < 810 then (if v = 792 then 627264740676545280 else 0) else (if v = 810 then 4940669526937110528 else 0)) else (if v < 846 then (if v = 828 then 15312478853332971520 else 0) else (if v < 882 then (if v = 846 then 33245401991253286912 else 0) else (if v = 882 then 10060424924639643648 else 0)))) else (if v < 936 then (if v < 918 then (if v = 900 then 9329895361873215488 else 0) else (if v = 918 then 5251047069158189056 else 0)) else (if v < 954 then (if v = 936 then 1890404861907433472 else 0) else (if v < 972 then (if v = 954 then 441283265044793792 else 0) else (if v = 972 then 64198734364529824 else 0))))))) else (if v < 1512 then (if v < 1242 then (if v < 1134 then (if v < 1098 then (if v < 1008 then (if v = 990 then 5221809526978778 else 0) else (if v = 1008 then 177744694384995 else 0)) else (if v < 1116 then (if v = 1098 then 1317964385930618 else 0) else (if v = 1116 then 40524701395741728 else 0))) else (if v < 1170 then (if v < 1152 then (if v = 1134 then 501363912907904832 else 0) else (if v = 1152 then 3327617589847362048 else 0)) else (if v < 1206 then (if v = 1170 then 13311676083412506624 else 0) else (if v < 1224 then (if v = 1206 then 77257256764711419904 else 0) else (if v = 1224 then 37132572932356972544 else 0))))) else (if v < 1332 then (if v < 1278 then (if v < 1260 then (if v = 1242 then 30887844098295054336 else 0) else (if v = 1260 then 16003662523262437376 else 0)) else (if v < 1296 then (if v = 1278 then 5459855019817747456 else 0) else (if v < 1314 then (if v = 1296 then 1243528348369419264 else 0) else (if v = 1314 then 187550168278777760 else 0)))) else (if v < 1458 then (if v < 1350 then (if v = 1332 then 17303504945286468 else 0) else (if v = 1350 then 728474339521684 else 0)) else (if v < 1476 then (if v = 1458 then 7687103358101003 else 0) else (if v < 1494 then (if v = 1476 then 189572146609760000 else 0) else (if v = 1494 then 1856120661217468928 else 0)))))) else (if v < 1890 then (if v < 1602 then (if v < 1548 then (if v < 1530 then (if v = 1512 then 9525209235269586944 else 0) else (if v = 1530 then 62525361085114941440 else 0)) else (if v < 1566 then (if v = 1548 then 84718171733866512384 else 0) else (if v < 1584 then (if v = 1566 then 139221350144969293824 else 0) else (if v = 1584 then 41739540286466285568 else 0)))) else (if v < 1836 then (if v < 1818 then (if v = 1602 then 12431278947921786880 else 0) else (if v = 1818 then 27208581304675556 else 0)) else (if v < 1854 then (if v = 1836 then 526408298231516928 else 0) else (if v < 1872 then (if v = 1854 then 3905894777744448000 else 0) else (if v = 1872 then 14198853923343943680 else 0))))) else (if v < 2214 then (if v < 1926 then (if v < 1908 then (if v = 1890 then 25581273789066395648 else 0) else (if v = 1908 then 13528511075275921408 else 0)) else (if v < 2178 then (if v = 1926 then 24065336321850433536 else 0) else (if v < 2196 then (if v = 2178 then 59397659067732320 else 0) else (if v = 2196 then 862358126432743552 else 0)))) else (if v < 2538 then (if v < 2232 then (if v = 2214 then 4393359941301266944 else 0) else (if v = 2232 then 8489400526671759360 else 0)) else (if v < 2556 then (if v = 2538 then 78886446568496352 else 0) else (if v < 2574 then (if v = 2556 then 789482718875553152 else 0) else (if v = 2574 then 2175152066999660544 else 0)))))))

def routing (i : Fin 2) (p : Profile 3) : ℕ :=
  if i.val = 0 then flow0 (key p) else flow1 (key p)

theorem base_price : price samples * 4226273505147058 = 37253920517836987593662 := by decide +kernel

def fee := excess blocks samples routing 1000000

end Erdos1020.Block.At73
#print axioms Erdos1020.Block.At73.ready
