import FastRange
namespace Micic.Center
theorem ok46161920p0 : check 46161920 320 640 6144 11582 210 5 920576 = true := by decide +kernel
theorem ok46161920p1 : check 46161921 320 640 6144 11581 210 8 920576 = true := by decide +kernel
theorem win46161920 : region 46161920 48003072 :=
  spanOK (base:=38797312) (k:=46161920) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok46161920p0 ok46161920p1
end Micic.Center
