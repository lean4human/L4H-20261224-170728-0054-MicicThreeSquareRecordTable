import Patches
namespace Micic.Center
theorem ok826966016p0 : doneAt 826966016 24576 5 3682304 := by
  have h : cert 826966016 480 860 24576 49720 155 5 3682304 [374761, 451223, 1555981, 3539263, 3617693] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17433,16740,15607,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17771,16214,15785,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17507,16695,15648,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17694,16591,15675,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17453,16912,15607,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok826966016p1 : doneAt 826966017 24576 8 3682304 := by
  have h : cert 826966017 480 860 24576 49721 155 8 3682304 [76325, 724073, 819485, 1411850, 1461018, 1718333, 1738113, 1768853, 1961000, 2653178, 2660738, 2710493, 2900465, 2931980, 3160553, 3351260, 3403298, 3622325] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17697,16713,15317,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17427,17045,15303,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17779,16011,16005,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17640,16329,15874,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17591,16246,16016,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17311,17151,15381,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17381,17101,15359,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17919,16089,15829,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17790,16061,16014,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17596,16479,15846,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17218,17088,15615,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17799,16519,15579,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17685,16881,15331,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17884,16020,16011,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17961,16311,15641,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17628,16787,15528,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17647,16170,16152,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17769,16595,15591,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win826966016 : region 826966016 834330624 :=
  patched (base:=620756992) (k:=826966016) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok826966016p0 ok826966016p1
end Micic.Center
