import FastRange
namespace Micic.Center
theorem ok113112576p0 : check 113112576 384 768 8192 18250 184 5 1210624 = true := by decide +kernel
theorem ok113112576p1 : check 113112577 384 768 8192 18251 184 8 1210624 = true := by decide +kernel
theorem win113112576 : region 113112576 115533824 :=
  spanOK (base:=67108864) (k:=113112576) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok113112576p0 ok113112576p1
end Micic.Center
