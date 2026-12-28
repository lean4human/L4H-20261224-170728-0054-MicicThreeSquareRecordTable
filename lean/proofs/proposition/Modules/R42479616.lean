import FastRange
namespace Micic.Center
theorem ok42479616p0 : check 42479616 320 640 6144 11094 219 5 920576 = true := by decide +kernel
theorem ok42479616p1 : check 42479617 320 640 6144 11095 218 8 920576 = true := by decide +kernel
theorem win42479616 : region 42479616 44320768 :=
  spanOK (base:=38797312) (k:=42479616) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok42479616p0 ok42479616p1
end Micic.Center
