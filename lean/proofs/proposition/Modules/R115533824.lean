import FastRange
namespace Micic.Center
theorem ok115533824p0 : check 115533824 384 768 8192 18448 130 5 560128 = true := by decide +kernel
theorem ok115533824p1 : check 115533825 384 768 8192 18449 130 8 560128 = true := by decide +kernel
theorem win115533824 : region 115533824 116654080 :=
  spanOK (base:=67108864) (k:=115533824) (len:=560128)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok115533824p0 ok115533824p1
end Micic.Center
