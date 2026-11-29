import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64214

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 14]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129123 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64214

theorem PEqualNP.Outside.L_meta_64214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129123 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64214.witness, PEqualNP.Outside.L_meta_64214.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64214.witness_represents⟩
