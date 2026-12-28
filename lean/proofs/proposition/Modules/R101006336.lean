import FastRange
namespace Micic.Center
theorem ok101006336p0 : check 101006336 384 768 8192 17226 195 5 1210624 = true := by decide +kernel
theorem ok101006336p1 : check 101006337 384 768 8192 17227 194 8 1210624 = true := by decide +kernel
theorem win101006336 : region 101006336 103427584 :=
  spanOK (base:=67108864) (k:=101006336) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok101006336p0 ok101006336p1
end Micic.Center
