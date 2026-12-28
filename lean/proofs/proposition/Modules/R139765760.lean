import FastRange
namespace Micic.Center
theorem ok139765760p0 : check 139765760 400 800 9216 20310 209 5 1725440 = true := by decide +kernel
theorem ok139765760p1 : check 139765761 400 800 9216 20309 210 8 1725440 = true := by decide +kernel
theorem win139765760 : region 139765760 143216640 :=
  spanOK (base:=136314880) (k:=139765760) (len:=1725440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok139765760p0 ok139765760p1
end Micic.Center
