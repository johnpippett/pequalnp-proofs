import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65822

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419649 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65822

theorem PEqualNP.Outside.L_meta_65822 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419649 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65822.witness, PEqualNP.Outside.L_meta_65822.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65822.witness_represents⟩
