import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62672

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673793 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62672

theorem PEqualNP.Outside.L_meta_62672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673793 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62672.witness, PEqualNP.Outside.L_meta_62672.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62672.witness_represents⟩
