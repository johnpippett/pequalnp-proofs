import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64718

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323650 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64718

theorem PEqualNP.Outside.L_meta_64718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323650 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64718.witness, PEqualNP.Outside.L_meta_64718.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64718.witness_represents⟩
