import Scale
import Bridge
namespace Micic
theorem anchor1 : micicSpread 1 1 := realize (k:=1) (by decide) (by decide)
theorem anchor2 : micicSpread 4 2 := realize (k:=4) (by decide) (by decide)
theorem anchor3 : micicSpread 10 3 := realize (k:=10) (by decide) (by decide)
theorem anchor4 : micicSpread 16 4 := realize (k:=16) (by decide) (by decide)
theorem anchor5 : micicSpread 37 6 := realize (k:=37) (by decide) (by decide)
theorem anchor6 : micicSpread 58 7 := realize (k:=58) (by decide) (by decide)
theorem anchor7 : micicSpread 64 8 := realize (k:=64) (by decide) (by decide)
theorem anchor8 : micicSpread 130 9 := realize (k:=130) (by decide) (by decide)
theorem anchor9 : micicSpread 148 12 := realize (k:=148) (by decide) (by decide)
theorem anchor10 : micicSpread 232 14 := realize (k:=232) (by decide) (by decide)
theorem anchor11 : micicSpread 256 16 := realize (k:=256) (by decide) (by decide)
theorem anchor12 : micicSpread 445 17 := realize (k:=445) (by decide) (by decide)
theorem anchor13 : micicSpread 520 18 := spread4 anchor8
theorem anchor14 : micicSpread 592 24 := spread4 anchor9
theorem anchor15 : micicSpread 928 28 := spread4 anchor10
theorem anchor16 : micicSpread 1024 32 := spread4 anchor11
theorem anchor17 : micicSpread 1780 34 := spread4 anchor12
theorem anchor18 : micicSpread 2080 36 := spread4 anchor13
theorem anchor19 : micicSpread 2368 48 := spread4 anchor14
theorem anchor20 : micicSpread 3712 56 := spread4 anchor15
theorem anchor21 : micicSpread 4096 64 := spread4 anchor16
theorem anchor22 : micicSpread 7120 68 := spread4 anchor17
theorem anchor23 : micicSpread 8320 72 := spread4 anchor18
theorem anchor24 : micicSpread 9472 96 := spread4 anchor19
theorem anchor25 : micicSpread 14848 112 := spread4 anchor20
theorem anchor26 : micicSpread 16384 128 := spread4 anchor21
theorem anchor27 : micicSpread 28480 136 := spread4 anchor22
theorem anchor28 : micicSpread 33280 144 := spread4 anchor23
theorem anchor29 : micicSpread 37888 192 := spread4 anchor24
theorem anchor30 : micicSpread 59392 224 := spread4 anchor25
theorem anchor31 : micicSpread 65536 256 := spread4 anchor26
theorem anchor32 : micicSpread 113920 272 := spread4 anchor27
theorem anchor33 : micicSpread 133120 288 := spread4 anchor28
theorem anchor34 : micicSpread 151552 384 := spread4 anchor29
theorem anchor35 : micicSpread 237568 448 := spread4 anchor30
theorem anchor36 : micicSpread 262144 512 := spread4 anchor31
theorem anchor37 : micicSpread 455680 544 := spread4 anchor32
theorem anchor38 : micicSpread 532480 576 := spread4 anchor33
theorem anchor39 : micicSpread 606208 768 := spread4 anchor34
theorem anchor40 : micicSpread 950272 896 := spread4 anchor35
theorem anchor41 : micicSpread 1048576 1024 := spread4 anchor36
theorem anchor42 : micicSpread 1822720 1088 := spread4 anchor37
theorem anchor43 : micicSpread 2129920 1152 := spread4 anchor38
theorem anchor44 : micicSpread 2424832 1536 := spread4 anchor39
theorem anchor45 : micicSpread 3801088 1792 := spread4 anchor40
theorem anchor46 : micicSpread 4194304 2048 := spread4 anchor41
theorem anchor47 : micicSpread 7290880 2176 := spread4 anchor42
theorem anchor48 : micicSpread 8519680 2304 := spread4 anchor43
theorem anchor49 : micicSpread 9699328 3072 := spread4 anchor44
theorem anchor50 : micicSpread 15204352 3584 := spread4 anchor45
theorem anchor51 : micicSpread 16777216 4096 := spread4 anchor46
theorem anchor52 : micicSpread 29163520 4352 := spread4 anchor47
theorem anchor53 : micicSpread 34078720 4608 := spread4 anchor48
theorem anchor54 : micicSpread 38797312 6144 := spread4 anchor49
theorem anchor55 : micicSpread 60817408 7168 := spread4 anchor50
theorem anchor56 : micicSpread 67108864 8192 := spread4 anchor51
theorem anchor57 : micicSpread 116654080 8704 := spread4 anchor52
theorem anchor58 : micicSpread 136314880 9216 := spread4 anchor53
theorem anchor59 : micicSpread 155189248 12288 := spread4 anchor54
theorem anchor60 : micicSpread 243269632 14336 := spread4 anchor55
theorem anchor61 : micicSpread 268435456 16384 := spread4 anchor56
theorem anchor62 : micicSpread 466616320 17408 := spread4 anchor57
theorem anchor63 : micicSpread 545259520 18432 := spread4 anchor58
theorem anchor64 : micicSpread 620756992 24576 := spread4 anchor59
theorem anchor65 : micicSpread 973078528 28672 := spread4 anchor60
def rows : List (ℕ × ℕ) := [(1,1),(4,2),(10,3),(16,4),(37,6),(58,7),(64,8),(130,9),(148,12),(232,14),(256,16),(445,17),(520,18),(592,24),(928,28),(1024,32),(1780,34),(2080,36),(2368,48),(3712,56),(4096,64),(7120,68),(8320,72),(9472,96),(14848,112),(16384,128),(28480,136),(33280,144),(37888,192),(59392,224),(65536,256),(113920,272),(133120,288),(151552,384),(237568,448),(262144,512),(455680,544),(532480,576),(606208,768),(950272,896),(1048576,1024),(1822720,1088),(2129920,1152),(2424832,1536),(3801088,1792),(4194304,2048),(7290880,2176),(8519680,2304),(9699328,3072),(15204352,3584),(16777216,4096),(29163520,4352),(34078720,4608),(38797312,6144),(60817408,7168),(67108864,8192),(116654080,8704),(136314880,9216),(155189248,12288),(243269632,14336),(268435456,16384),(466616320,17408),(545259520,18432),(620756992,24576),(973078528,28672)]
theorem allRows : rows.map Prod.fst = micicValues ∧ ∀ p ∈ rows, micicSpread p.1 p.2 := by
  refine ⟨rfl,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor1,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor2,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor3,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor4,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor5,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor6,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor7,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor8,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor9,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor10,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor11,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor12,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor13,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor14,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor15,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor16,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor17,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor18,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor19,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor20,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor21,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor22,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor23,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor24,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor25,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor26,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor27,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor28,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor29,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor30,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor31,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor32,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor33,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor34,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor35,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor36,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor37,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor38,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor39,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor40,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor41,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor42,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor43,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor44,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor45,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor46,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor47,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor48,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor49,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor50,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor51,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor52,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor53,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor54,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor55,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor56,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor57,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor58,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor59,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor60,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor61,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor62,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor63,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor64,?_⟩
  refine List.forall_mem_cons.mpr ⟨anchor65,?_⟩
  simp
end Micic
