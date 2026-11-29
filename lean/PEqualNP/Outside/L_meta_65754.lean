import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65754

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [21, 24]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395171 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65754

theorem PEqualNP.Outside.L_meta_65754 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395171 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65754.witness, PEqualNP.Outside.L_meta_65754.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65754.witness_represents⟩
