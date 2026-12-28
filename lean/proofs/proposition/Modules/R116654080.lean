import FastRange
namespace Micic.Center
theorem ok116654080p0 : check 116654080 400 800 8704 18524 219 5 1596160 = true := by decide +kernel
theorem ok116654080p1 : check 116654081 400 800 8704 18525 219 8 1596160 = true := by decide +kernel
theorem win116654080 : region 116654080 119846400 :=
  spanOK (base:=116654080) (k:=116654080) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok116654080p0 ok116654080p1
end Micic.Center
