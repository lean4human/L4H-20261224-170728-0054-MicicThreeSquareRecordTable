import FastRange
namespace Micic.Center
theorem ok76793856p0 : check 76793856 384 768 8192 14970 223 5 1210624 = true := by decide +kernel
theorem ok76793856p1 : check 76793857 384 768 8192 14971 223 8 1210624 = true := by decide +kernel
theorem win76793856 : region 76793856 79215104 :=
  spanOK (base:=67108864) (k:=76793856) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok76793856p0 ok76793856p1
end Micic.Center
