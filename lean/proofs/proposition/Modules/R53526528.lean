import FastRange
namespace Micic.Center
theorem ok53526528p0 : check 53526528 320 640 6144 12498 196 5 920576 = true := by decide +kernel
theorem ok53526528p1 : check 53526529 320 640 6144 12499 195 8 920576 = true := by decide +kernel
theorem win53526528 : region 53526528 55367680 :=
  spanOK (base:=38797312) (k:=53526528) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok53526528p0 ok53526528p1
end Micic.Center
