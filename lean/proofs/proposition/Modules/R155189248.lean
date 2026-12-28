import FastRange
namespace Micic.Center
theorem ok155189248p0 : check 155189248 448 896 12288 21378 227 5 1841152 = true := by decide +kernel
theorem ok155189248p1 : check 155189249 448 896 12288 21379 227 8 1841152 = true := by decide +kernel
theorem win155189248 : region 155189248 158871552 :=
  spanOK (base:=155189248) (k:=155189248) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok155189248p0 ok155189248p1
end Micic.Center
