import FastRange
namespace Micic.Center
theorem ok98585088p0 : check 98585088 384 768 8192 17014 197 5 1210624 = true := by decide +kernel
theorem ok98585088p1 : check 98585089 384 768 8192 17015 197 8 1210624 = true := by decide +kernel
theorem win98585088 : region 98585088 101006336 :=
  spanOK (base:=67108864) (k:=98585088) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok98585088p0 ok98585088p1
end Micic.Center
