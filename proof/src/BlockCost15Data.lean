import ProfileSplit

namespace Erdos1020.Block.At61
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

def blocks (x : Fin 61) : Fin 3 :=
  if x.val < 20 then 0 else if x.val < 41 then 1 else 2

theorem ordered : Monotone blocks := by
  intro x y le
  simp only [blocks]
  split_ifs <;> omega

def samples : Packet 61 := [
  (207357,⟨20,21,22,41,23,24,25⟩),
  (4240211,⟨0,20,21,41,42,43,44⟩),
  (2055800,⟨0,1,2,20,21,22,23⟩),
  (2231318,⟨0,1,2,20,41,42,43⟩)]

theorem ready : valid blocks samples = true := by decide +kernel

def key (p : Profile 3) : ℕ := ((p 0)*16+p 1)*16+p 2

def flow0 (v : ℕ) : ℕ :=
  if v < 345 then (if v < 120 then (if v < 90 then (if v = 75 then 565701392744322 else 0) else (if v < 105 then (if v = 90 then 1403782155763925 else 0) else (if v = 105 then 2637684796272722 else 0))) else (if v < 135 then (if v = 120 then 3062836068490288 else 0) else (if v < 150 then (if v = 135 then 2088180221098000 else 0) else (if v = 150 then 330609160760126 else 0)))) else (if v < 615 then (if v < 360 then (if v = 345 then 27174732479330272 else 0) else (if v < 375 then (if v = 360 then 22217918722801176 else 0) else (if v = 375 then 15667645475083902 else 0))) else (if v < 870 then (if v < 855 then (if v = 615 then 150012671533610752 else 0) else (if v = 855 then 13347156814469154 else 0)) else (if v < 1095 then (if v = 870 then 133985637440891312 else 0) else (if v = 1095 then 46102261682122688 else 0))))

def flow1 (v : ℕ) : ℕ :=
  if v < 600 then (if v < 315 then (if v < 180 then (if v < 60 then (if v < 30 then (if v = 15 then 13092856425 else 0) else (if v < 45 then (if v = 30 then 605397963595 else 0) else (if v = 45 then 10990428555566 else 0))) else (if v < 150 then (if v = 60 then 102967092126111 else 0) else (if v < 165 then (if v = 150 then 330365388053268 else 0) else (if v = 165 then 239325264360311 else 0)))) else (if v < 225 then (if v < 195 then (if v = 180 then 75160500200921 else 0) else (if v < 210 then (if v = 195 then 12572338696501 else 0) else (if v = 210 then 1057739763833 else 0))) else (if v < 285 then (if v < 270 then (if v = 225 then 32221892805 else 0) else (if v = 270 then 496265391064 else 0)) else (if v < 300 then (if v = 285 then 18362712075613 else 0) else (if v = 300 then 260714502491714 else 0))))) else (if v < 450 then (if v < 390 then (if v < 330 then (if v = 315 then 2479494852439236 else 0) else (if v < 375 then (if v = 330 then 10219973036895638 else 0) else (if v = 375 then 690164013665703 else 0))) else (if v < 420 then (if v < 405 then (if v = 390 then 5151163840073421 else 0) else (if v = 405 then 3283878602563560 else 0)) else (if v < 435 then (if v = 420 then 1090748012272386 else 0) else (if v = 435 then 205488909304805 else 0)))) else (if v < 540 then (if v < 465 then (if v = 450 then 20428135641183 else 0) else (if v < 525 then (if v = 465 then 811480060242 else 0) else (if v = 525 then 7078154960235 else 0))) else (if v < 570 then (if v < 555 then (if v = 540 then 202824888667025 else 0) else (if v = 555 then 2227653283862998 else 0)) else (if v < 585 then (if v = 570 then 12553834277032546 else 0) else (if v = 585 then 68176902207663784 else 0)))))) else (if v < 870 then (if v < 705 then (if v < 645 then (if v < 615 then (if v = 600 then 132986935178873360 else 0) else (if v < 630 then (if v = 615 then 29031370093026564 else 0) else (if v = 630 then 29957450537749308 else 0))) else (if v < 675 then (if v < 660 then (if v = 645 then 15486483111768656 else 0) else (if v = 660 then 4696811818284185 else 0)) else (if v < 690 then (if v = 675 then 869054013868478 else 0) else (if v = 690 then 94453932543058 else 0)))) else (if v < 810 then (if v < 780 then (if v = 705 then 4633251604061 else 0) else (if v < 795 then (if v = 780 then 48368360040927 else 0) else (if v = 795 then 1062256092093907 else 0))) else (if v < 840 then (if v < 825 then (if v = 810 then 8776031997084808 else 0) else (if v = 825 then 35914927022773384 else 0)) else (if v < 855 then (if v = 840 then 80003197278541936 else 0) else (if v = 855 then 235761285772322336 else 0))))) else (if v < 1110 then (if v < 1035 then (if v < 885 then (if v = 870 then 67551715587142272 else 0) else (if v < 930 then (if v = 885 then 19744392126879632 else 0) else (if v = 930 then 1892788969048420 else 0))) else (if v < 1065 then (if v < 1050 then (if v = 1035 then 173488955204039 else 0) else (if v = 1050 then 2825397587410412 else 0)) else (if v < 1080 then (if v = 1065 then 16296805901577790 else 0) else (if v = 1080 then 40450328376433816 else 0)))) else (if v < 1320 then (if v < 1290 then (if v = 1110 then 62312093314741528 else 0) else (if v < 1305 then (if v = 1290 then 326476767237903 else 0) else (if v = 1305 then 3617997032519918 else 0))) else (if v < 1545 then (if v < 1335 then (if v = 1320 then 11378097038012974 else 0) else (if v = 1335 then 47225821912125288 else 0)) else (if v < 1560 then (if v = 1545 then 281103104887106 else 0) else (if v = 1560 then 1611525345456707 else 0))))))

def routing (i : Fin 2) (p : Profile 3) : ℕ :=
  if i.val = 0 then flow0 (key p) else flow1 (key p)

theorem base_price : price samples * 5113754155769 = 44667036831837303534 := by decide +kernel

def fee := excess blocks samples routing 1000000

end Erdos1020.Block.At61
#print axioms Erdos1020.Block.At61.ready
