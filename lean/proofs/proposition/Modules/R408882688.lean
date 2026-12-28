import Patches
namespace Micic.Center
theorem ok408882688p0 : doneAt 408882688 16384 5 2421504 := by
  have h : cert 408882688 480 860 16384 34898 167 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok408882688p1 : doneAt 408882689 16384 8 2421504 := by
  have h : cert 408882689 480 860 16384 34899 166 8 2421504 [1125517] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨12865,11127,11037,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win408882688 : region 408882688 413725696 :=
  patched (base:=268435456) (k:=408882688) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok408882688p0 ok408882688p1
end Micic.Center
