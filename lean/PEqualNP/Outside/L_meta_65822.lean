import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65822

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [19, 6]⟩, ⟨GateOp.or, [2, 20]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.and, [21, 18]⟩], 23⟩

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
