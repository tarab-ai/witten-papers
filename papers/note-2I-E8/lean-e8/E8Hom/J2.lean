import E8Hom.Core
namespace E8Hom
theorem j2a : upTo 248 (cJ (gens.getD 2 0)) = true := by decide +kernel
theorem j2b : upTo 248 (cJ (gens.getD 10 0)) = true := by decide +kernel
end E8Hom
