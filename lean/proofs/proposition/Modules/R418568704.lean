import Patches
namespace Micic.Center
theorem ok418568704p0 : doneAt 418568704 16384 5 2421504 := by
  have h : cert 418568704 480 860 16384 35312 165 5 2421504 [1550577] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨12904,11331,11259,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok418568704p1 : doneAt 418568705 16384 8 2421504 := by
  have h : cert 418568705 480 860 16384 35313 164 8 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win418568704 : region 418568704 423411712 :=
  patched (base:=268435456) (k:=418568704) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok418568704p0 ok418568704p1
end Micic.Center
