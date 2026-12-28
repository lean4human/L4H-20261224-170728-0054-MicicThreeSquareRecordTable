import Patches
namespace Micic.Center
theorem ok536852992p0 : doneAt 536852992 17408 5 3192576 := by
  have h : cert 536852992 480 860 17408 40022 174 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok536852992p1 : doneAt 536852993 17408 8 3192576 := by
  have h : cert 536852993 480 860 17408 40023 174 8 3192576 [2428345] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14505,13387,12333,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win536852992 : region 536852992 543238144 :=
  patched (base:=466616320) (k:=536852992) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok536852992p0 ok536852992p1
end Micic.Center
