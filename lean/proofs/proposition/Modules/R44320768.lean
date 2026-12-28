import FastRange
namespace Micic.Center
theorem ok44320768p0 : check 44320768 320 640 6144 11340 214 5 920576 = true := by decide +kernel
theorem ok44320768p1 : check 44320769 320 640 6144 11341 214 8 920576 = true := by decide +kernel
theorem win44320768 : region 44320768 46161920 :=
  spanOK (base:=38797312) (k:=44320768) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok44320768p0 ok44320768p1
end Micic.Center
