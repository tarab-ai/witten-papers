import E8Hom.J0
import E8Hom.J1
import E8Hom.J2
import E8Hom.J3
import E8Hom.J4
import E8Hom.J5
import E8Hom.J6
import E8Hom.J7
namespace E8Hom
theorem kJ : ∀ z ∈ gens, upTo 248 (cJ z) = true := by
  intro z hz
  simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact j0a
  · exact j1a
  · exact j2a
  · exact j3a
  · exact j4a
  · exact j5a
  · exact j6a
  · exact j7a
  · exact j0b
  · exact j1b
  · exact j2b
  · exact j3b
  · exact j4b
  · exact j5b
  · exact j6b
  · exact j7b
end E8Hom
