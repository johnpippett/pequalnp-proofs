import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64406

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195687 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64406

theorem PEqualNP.Outside.L_meta_64406 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195687 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64406.witness, PEqualNP.Outside.L_meta_64406.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64406.witness_represents⟩
