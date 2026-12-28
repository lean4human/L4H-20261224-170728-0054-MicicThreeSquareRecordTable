import Patches
namespace Micic.Center
theorem ok701767680p0 : doneAt 701767680 24576 5 3682304 := by
  have h : cert 701767680 480 860 24576 45788 168 5 3682304 [264689, 1304501] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15937,15633,14280,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16308,15093,14513,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok701767680p1 : doneAt 701767681 24576 8 3682304 := by
  have h : cert 701767681 480 860 24576 45787 169 8 3682304 [397017, 863766, 2097778] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16311,15475,14037,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16371,14936,14574,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15980,15634,14359,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win701767680 : region 701767680 709132288 :=
  patched (base:=620756992) (k:=701767680) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok701767680p0 ok701767680p1
end Micic.Center
