import Patches
namespace Micic.Center
theorem ok492156928p0 : doneAt 492156928 17408 5 3192576 := by
  have h : cert 492156928 480 860 17408 38310 182 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok492156928p1 : doneAt 492156929 17408 8 3192576 := by
  have h : cert 492156929 480 860 17408 38311 182 8 3192576 [1141789] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨13779,12885,11771,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win492156928 : region 492156928 498542080 :=
  patched (base:=466616320) (k:=492156928) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok492156928p0 ok492156928p1
end Micic.Center
