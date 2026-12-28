import Patches
namespace Micic.Center
theorem ok723861504p0 : doneAt 723861504 24576 5 3682304 := by
  have h : cert 723861504 480 860 24576 46506 166 5 3682304 [164549, 752609, 1332089, 2637557, 3080469] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16497,15468,14587,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16504,15741,14325,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16383,15732,14513,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16803,14953,14940,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16588,15493,14657,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok723861504p1 : doneAt 723861505 24576 8 3682304 := by
  have h : cert 723861505 480 860 24576 46505 166 8 3682304 [30981, 1016361, 1211401, 1245261, 2559684] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16587,15633,14297,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16767,15027,14797,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16687,15467,14443,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16653,15567,14377,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16374,15894,14431,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win723861504 : region 723861504 731226112 :=
  patched (base:=620756992) (k:=723861504) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok723861504p0 ok723861504p1
end Micic.Center
