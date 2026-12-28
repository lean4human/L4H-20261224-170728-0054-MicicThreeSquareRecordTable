import Patches
namespace Micic.Center
theorem ok360452608p0 : doneAt 360452608 16384 5 2421504 := by
  have h : cert 360452608 480 860 16384 32752 177 5 2421504 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok360452608p1 : doneAt 360452609 16384 8 2421504 := by
  have h : cert 360452609 480 860 16384 32751 177 8 2421504 [792937] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨11967,11025,9863,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win360452608 : region 360452608 365295616 :=
  patched (base:=268435456) (k:=360452608) (len:=2421504)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok360452608p0 ok360452608p1
end Micic.Center
